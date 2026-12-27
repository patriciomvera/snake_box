import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s41498 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211535) (lf 6936768495413189017636) (lf 90119)) (node (lf 2751782949) (lf 12482723868) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 13825114190) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 1022424880169648188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3178821) (lf 990895284463042616) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 136347495727132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893165199) (lf 963883575726997582) (lf 13893165199) (lf 13893165199)) (node (lf 8523751535) (lf 990879888347234316) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 9298086850338686091310) (lf 12416606375) (lf 12416606375)) (node (lf 118211661586583) (lf 1144050653250650212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 7674728318260832927758) (lf 2023603) (lf 2023603))) (node (node (lf 10478020867438799962124) (lf 139646903238708) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 174826577149998) (lf 1117012562409111604) (lf 174826577149998) (lf 174826577149998)) (node (lf 2089175) (lf 1022407286104293408) (lf 2089175) (lf 2089175)) (node (lf 2056379) (lf 8560136011600552755226) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3326231) (lf 1044956070835716132) (lf 1204363)) (node (lf 15637749925) (lf 16912449564) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 16643981396) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621465768) (lf 124809335259198) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112711552868493) (lf 3490125) (lf 1153030368875036732) (lf 112711552868493)) (node (lf 131403519221927) (lf 102266124582956) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901350691461298454544) (lf 9298276019115222040654) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 7969840193544191967244) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253527) (lf 3473785) (lf 1253527) (lf 1253527)) (node (lf 1107989973884518550) (lf 1116988373153382446) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048137830297449857048) (lf 1022425976460066828) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852433461) (lf 7969714098252183502870) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819030159) (lf 15435874311) (lf 12819030159) (lf 12819030159)) (node (lf 13624729795) (lf 112162668904506) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 1022418281489170468) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345000124) (lf 990882088712699936) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1368199) (lf 3211559) (lf 7969930279830390702118) (lf 1368199)) (node (lf 12550758563) (lf 1035941170838618140) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 139652607492186) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1044959922079203408) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3178841) (lf 990906280384790596) (lf 7600842263877932630150)) (node (lf 62125695672361) (lf 9298122878036193493036) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855378520966094717072) (lf 136347495727188) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347153) (lf 5903633721598635327502) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5973155865) (lf 3506559) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 15033172020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 1022435872199081998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2023655) (lf 8560136009401529499670) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 123154362794068) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 927843783457488954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (node (lf 141304358969569) (lf 7010609512704666730528) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1187973) (lf 3178809) (lf 7674728336952530599984) (lf 1187973)) (node (lf 97318390292621) (lf 1035945568885194780) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 138554572243056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 990869992742436876) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 3375461) (lf 140753059414120) (lf 10805715085)) (node (lf 1080961228892078224) (lf 11677761582) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623812) (lf 1144031961552814166) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958515) (lf 6493992582353198022670) (lf 958515) (lf 958515))) (node (node (lf 12550627467) (lf 136347495137287) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1135020364117164084) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 1044959918186889238) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 1153009475872096282) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 94569074278532) (lf 1080958476085461020) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023109831) (lf 981886980059775034) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 124809335144496) (lf 131407277777063) (lf 131407277777063)) (node (lf 3416479) (lf 990900780410650656) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 8560081973902582349860) (lf 155659)) (node (lf 3288670245) (lf 102261292744732) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 13825245262) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 1022431477239513148) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3293509) (lf 1153035866164822072) (lf 11476787339)) (node (lf 26941189349391) (lf 1117019159478976540) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 1144027563506171982) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1153011673955860492) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704491033) (lf 3457393) (lf 5704491033) (lf 5704491033)) (node (lf 16577454265) (lf 95664223191086) (lf 16577454265) (lf 16577454265)) (node (lf 9076770979996205891734) (lf 1022395190134030348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 1153030365788028942) (lf 1859763) (lf 1859763))) (node (node (lf 1319067) (lf 1089620) (lf 1319067) (lf 1319067)) (node (lf 12819325103) (lf 1035951066443415604) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 846764697520144416) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065756220) (lf 990899680496353306) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597587) (lf 3178785) (lf 6936768496512700645414) (lf 1597587)) (node (lf 1400875) (lf 981896874993221660) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 14362116182) (lf 13893198019) (lf 13893198019)) (node (lf 1117024664621220008) (lf 124809335308356) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 918828891447050372) (lf 3457359) (lf 990910677894496316) (lf 918828891447050372)) (node (lf 96218744414351) (lf 113261241024556) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 1035945568885194836) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 990896381021896716) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 3375485) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 9298194936729743179822) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 1044959917515800588) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147495) (lf 990882088041611286) (lf 8121147495) (lf 8121147495))) (node (node (lf 855771900466610318) (lf 16912449543) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 1022424878559035428) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544902529086) (lf 7674593220167616217120) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335879) (lf 3326247) (lf 990893084902883376) (lf 335879)) (node (lf 26941055131661) (lf 1144027563506122780) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 136354475212896) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 140751984681048) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3342681) (lf 1153049061109858372) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 102266258800686) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1144040757645852756) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 7674521152677973508110) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416458905) (lf 9060122652) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648939) (lf 16643981364) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 140754333843470) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164312) (lf 1153029266813255702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8338730055520019054755) (lf 1117015860944044039) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9150512904345811009594) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 124809335062566) (lf 1859779) (lf 1859779)) (node (lf 141304224686305) (lf 7969840204539308245024) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1253521) (lf 3309881) (lf 7674737344151785357360) (lf 1253521)) (node (lf 97318390243469) (lf 1144031961552699420) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 139654889193596) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693613) (lf 1153003977374351372) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788998) (lf 9298276023513268551766) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811091) (lf 7969741115451901263886) (lf 811091) (lf 811091))) (node (node (lf 120409073868939) (lf 927837189810274350) (lf 120409073868939) (lf 120409073868939)) (node (lf 33538661785629) (lf 123151745450036) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101255887) (lf 1022408385213284378) (lf 15101255887) (lf 15101255887)) (node (lf 136904835801273) (lf 6936768489915630878746) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811084653856798556166) (lf 1116988373152940060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 1144016568390025274) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 140754334122032) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178761) (lf 8560226086891635212320) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 8560118002699601379364) (lf 548883)) (node (lf 7046832169) (lf 688156) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 138552290541646) (lf 14564335817) (lf 14564335817)) (node (lf 108807751488355205353373736) (lf 124809335242812) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3227975) (lf 7231979464182001549372) (lf 1155085)) (node (lf 34637770743823) (lf 1135039055815114780) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434513) (lf 9150548944137946316878) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 7674638245168773726220) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243039680132481042) (lf 3424627) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 12013854871) (lf 8043744282121173909550) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348809) (lf 1022407284762116108) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131109) (lf 990910674807488526) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819112079) (lf 14362402902) (lf 12819112079) (lf 12819112079)) (node (lf 17114325167) (lf 139646433263668) (lf 17114325167) (lf 17114325167)) (node (lf 193520556703776) (lf 1022425977802244128) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304224719037) (lf 990910675612794906) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1351813) (lf 3326241) (lf 8560081975002093977638) (lf 1351813)) (node (lf 3959775243) (lf 1080976068271767580) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 138552827412566) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3342673) (lf 1153049060572987452) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 1008926169741606996) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992464) (lf 990900779068473356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 3473789) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 927843783054671924) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 1022407284896333838) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798679) (lf 7969786155846221561878) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297054836503805968) (lf 963882479503720524) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55531042054213) (lf 131953878499386) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474209) (lf 124809335046180) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067255) (lf 7305703374689027883040) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 335897) (lf 3457327) (lf 7231970450385677025328) (lf 335897)) (node (lf 33538124849165) (lf 6711574556) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 16643981412) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 17181728988) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3473755) (lf 1153049061244076102) (lf 5435957261)) (node (lf 132503030849709) (lf 9150422825756193669166) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1144050653250650196) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014896) (lf 990876589946519566) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 112159246352412) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 981896874993221684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 1022408384944848918) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956299961) (lf 1153040261929697302) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 55528894341157) (lf 131948912345095) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 981886979388637242) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 846773493613166640) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1157564759124410592) (lf 990896382364074016) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1646745) (lf 3506491) (lf 8560226095687728234544) (lf 1646745)) (node (lf 130304007577741) (lf 123152013983772) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1035940071327039564) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 6789095450437302304780) (lf 16980517101) (lf 16980517101))) (node (node (lf 188435) (lf 3228009) (lf 188435) (lf 188435)) (node (lf 31339638579237) (lf 9150503890549486485550) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 9150621008329054142554) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 990888684574605326) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477275) (lf 1116988373152940039) (lf 33537319477275) (lf 33537319477275)) (node (lf 11658900734476825231388) (lf 117654455762996) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 14698602703) (lf 1022420479841370138) (lf 14698602703) (lf 14698602703)) (node (lf 9187586568371679461560) (lf 1153018271965249562) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11745435815) (lf 5637570588) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 117661435084876) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293449) (lf 1044956070567280672) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 8560136017098110894116) (lf 1204357)) (node (lf 12416524455) (lf 819228) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 15033172052) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 140750105632828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797112474236461066) (lf 3375437) (lf 990899682778054716) (lf 9887797112474236461066)) (node (lf 105015240155307) (lf 11543150636) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192777) (lf 1008919572940324942) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 990893082486964236) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777027746147745798) (lf 3375481) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270054) (lf 981880382990008366) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769369) (lf 846753702403866636) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566549) (lf 1153006177068728342) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269911) (lf 15033171975) (lf 1269911) (lf 1269911)) (node (lf 4765294659) (lf 1117024657037197364) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 1044959918857977888) (lf 15101304993) (lf 15101304993)) (node (lf 139104664395965) (lf 1153049058291286042) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 319495) (lf 3260709) (lf 1153024869840420902) (lf 319495)) (node (lf 11611234443) (lf 113255335444508) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 126458467762266) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 1022435876628267088) (lf 811083) (lf 811083))) (node (node (lf 11745239183) (lf 3490133) (lf 140752253861950) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 136350985551916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 1080987063388209236) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 990910674673270796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 466969) (lf 3383707) (lf 466969) (lf 466969)) (node (lf 94905178124558541550665770) (lf 13825065012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064394) (lf 846754801915494414) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2040055) (lf 7305757412386998288406) (lf 2040055) (lf 2040055))) (node (node (lf 10625756950164750401552) (lf 1080977169327194190) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953940565910847266882) (lf 7600977394952135344186) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 141302345375905) (lf 1022418281623388198) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304359002361) (lf 6936804522011184791584) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1187975) (lf 3260721) (lf 990895283926171696) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 138546787287068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 136354877866086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 6051171644292049518604) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3375457) (lf 1153049061915164752) (lf 9731956877)) (node (lf 797232803100295312) (lf 11677630510) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 9371927891819419615318) (lf 14698569875) (lf 14698569875)) (node (lf 9445818463007429755056) (lf 7674566188674247294990) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10404224881745549475850) (lf 117656804573212) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227823600260169882) (lf 963883575726948404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 1022424877619511318) (lf 123160135155916) (lf 123160135155916)) (node (lf 141303956283609) (lf 6936696432321592819738) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10773348927599370633253) (lf 11543085084) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 127008023060679) (lf 8855401027962940342330) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1022425978875985968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162371) (lf 7969876233336327274528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3309885) (lf 1044956071641022512) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1135030259721961500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1035940071327170636) (lf 16040730831) (lf 16040730831)) (node (lf 16980484269) (lf 6493974566855176880140) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 3825639461) (lf 8265069182209072152622) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415303) (lf 9298194964217533874272) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 7674692289463813898254) (lf 2007219) (lf 2007219))) (node (node (lf 2214830093) (lf 5637570567) (lf 2214830093) (lf 2214830093)) (node (lf 138551150198956) (lf 1144031961552699444) (lf 138551150198956) (lf 138551150198956)) (node (lf 1794255) (lf 1022435873004388378) (lf 1794255) (lf 1794255)) (node (lf 1007675) (lf 7305757414586021543962) (lf 1007675) (lf 1007675))) (node (node (lf 15503515811) (lf 126450682724380) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 126457528238156) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1044959920468590648) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 7674638258362913259556) (lf 155655)) (node (lf 3288670247) (lf 927843783054671900) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 117661569302606) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 891816086956720188) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3195205) (lf 8560136028093227171896) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 138546787418140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 981897974504915022) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 8560009903114404757516) (lf 7584211023) (lf 7584211023))) (node (node (lf 945853788618670227) (lf 3375473) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416606359) (lf 9371873826633658515502) (lf 12416606359) (lf 12416606359)) (node (lf 16577650887) (lf 9298276032309361573990) (lf 16577650887) (lf 16577650887)) (node (lf 2056419) (lf 7969876223440722624526) (lf 2056419) (lf 2056419))) (node (node (lf 10805797015) (lf 12483338298) (lf 10805797015) (lf 10805797015)) (node (lf 12819325103) (lf 1135026961187029044) (lf 12819325103) (lf 12819325103)) (node (lf 2089167) (lf 1022408385615937568) (lf 2089167) (lf 2089167)) (node (lf 2072701) (lf 1153024869035114522) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3162395) (lf 140752253648932) (lf 1335435)) (node (lf 12416589993) (lf 17046683676) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 16912449620) (lf 13758980291) (lf 13758980291)) (node (lf 1080992019110232232) (lf 1022425980218163268) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 774698310208405636) (lf 3359055) (lf 990906279847919676) (lf 774698310208405636)) (node (lf 105015240155279) (lf 8043618180232095678508) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461164236816) (lf 981902372551442516) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 990895281510252556) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 3506553) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1144009971320258606) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 1022431474018287628) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980582645) (lf 990879889018322966) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237135) (lf 16107044871) (lf 1237135) (lf 1237135)) (node (lf 14161600707) (lf 113262180548666) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 846766896543399972) (lf 15101206689) (lf 15101206689)) (node (lf 9445872513899808129212) (lf 1153011675298037792) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1630343) (lf 3227943) (lf 1153035864956862502) (lf 1630343)) (node (lf 12550758539) (lf 1080977167783411740) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 15033204832) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941731) (lf 140752723771472) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3211609) (lf 8560226106682844512324) (lf 1187857)) (node (lf 62125695672337) (lf 1080958476085919788) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966672) (lf 1080990361923141716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419347121) (lf 6124994650483552600078) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780631) (lf 3539327) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 819252) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853203) (lf 124809334865934) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 1153024868766679062) (lf 2023639) (lf 2023639))) (node (node (lf 11476967587) (lf 1008923970718318599) (lf 11476967587) (lf 11476967587)) (node (lf 109964384813188) (lf 7896134307331279798330) (lf 109964384813188) (lf 109964384813188)) (node (lf 811075) (lf 1022425978204897318) (lf 811075) (lf 811075)) (node (lf 141304358904033) (lf 7231970441589584003104) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1253509) (lf 3211577) (lf 7969876242132420296752) (lf 1253509)) (node (lf 95119232770189) (lf 1080981565829988380) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 139654083887216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1152999579327774732) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 126455514972206) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 6936714440123032567822) (lf 974947) (lf 974947))) (node (node (lf 14698111115) (lf 136348502523932) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 1144027563506122804) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101288663) (lf 140752723296278) (lf 15101288663) (lf 15101288663)) (node (lf 141303956185305) (lf 6936714446720102334490) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 94569275629700) (lf 95661001654300) (lf 94569275629700) (lf 94569275629700)) (node (lf 7896134315035445444742) (lf 8855419042361449857082) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 1044959919931719728) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 1153030366995988512) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 1153018272636338212) (lf 286731)) (node (lf 3825541157) (lf 1080966172666970140) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 126457662455886) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 972880880249536572) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3342661) (lf 1044956072177893432) (lf 11476885643)) (node (lf 34637904994343) (lf 1135033558256893980) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 963883576666538062) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 6936768482219049484300) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704687645) (lf 3482023) (lf 5704687645) (lf 5704687645)) (node (lf 12416508055) (lf 1080959575597416494) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 1022399588180606988) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 7969930266636251168782) (lf 1728691) (lf 1728691))) (node (node (lf 10805764239) (lf 688135) (lf 10805764239) (lf 10805764239)) (node (lf 140200551866543) (lf 1080987063388209204) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556769360) (lf 1022420480244023328) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436586065690684) (lf 1153030366593335322) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597603) (lf 3211553) (lf 7231916401692590342182) (lf 1597603)) (node (lf 3154485291) (lf 1008918473160097820) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 126458199326806) (lf 14698537163) (lf 14698537163)) (node (lf 909421) (lf 1044959921273897028) (lf 909421) (lf 909421))) (node (node (lf 918828891648401540) (lf 3178833) (lf 1153040264479834172) (lf 918828891648401540)) (node (lf 105015105872015) (lf 11543412780) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573321) (lf 1080981565829988436) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 1153025967607234572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1761431) (lf 3391869) (lf 1761431) (lf 1761431)) (node (lf 1405189058262794264) (lf 9298239972726016966702) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117015867454570696) (lf 140752723214348) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 1153011674626949142) (lf 8121147479) (lf 8121147479))) (node (node (lf 1318945) (lf 17046741118) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 123157785346106) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961569) (lf 1022425978070679588) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884832141374) (lf 6789194540624220913696) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 204817) (lf 3375405) (lf 8560118009296671146032) (lf 204817)) (node (lf 33538393350181) (lf 117653516222492) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 139653010145376) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 140752723837016) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3359067) (lf 1153035867104346182) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 7600896323561772761134) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1117024657037197396) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 1153003977508569102) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942553) (lf 1089564) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 16912449588) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698569883) (lf 1022401787874983958) (lf 14698569883) (lf 14698569883)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 1144037459580928096) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9298086856935755857978) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (node (lf 141303956250849) (lf 990895282852429856) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1384593) (lf 3359035) (lf 1153030368069730352) (lf 1384593)) (node (lf 130304007577765) (lf 119853479051292) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758551566) (lf 927853680135880780) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501005) (lf 5903651734897633214476) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3424615) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 139649654702126) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788950) (lf 9372081014206750490710) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 811059) (lf 1153012773601722382) (lf 811059) (lf 811059))) (node (node (lf 981886983751221386) (lf 963865986829303854) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810925) (lf 6711574580) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843415) (lf 1022413882771505178) (lf 1843415) (lf 1843415)) (node (lf 9445854497302812360920) (lf 7674638252865355120666) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10847144904496058220550) (lf 426012) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 9298239979323086733370) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 846777891659677752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211529) (lf 1153035864554209312) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 7010609514903689986084) (lf 548899)) (node (lf 7046897705) (lf 14362001436) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 139651802185806) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 138003474776124) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3260743) (lf 990896384243122236) (lf 24740957921293)) (node (lf 34637770711055) (lf 1144050653250650140) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 9371909873022863589454) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 990888684440387596) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039680132513816) (lf 3506547) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 12819161239) (lf 8855401021365870575662) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769431) (lf 1022408384273760268) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131093) (lf 1153040261392826382) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319055) (lf 14630821978) (lf 1319055) (lf 1319055)) (node (lf 2089151) (lf 1117019159478976564) (lf 2089151) (lf 2089151)) (node (lf 15101305049) (lf 1022431475360464928) (lf 15101305049) (lf 15101305049)) (node (lf 141304224653533) (lf 1153040262198132762) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1613957) (lf 3178789) (lf 1153018272770555942) (lf 1613957)) (node (lf 11745468587) (lf 1117004865827602460) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 139652339056726) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 124809335324742) (lf 909411) (lf 909411))) (node (node (lf 9961593089371192508422) (lf 3375445) (lf 8560226103384309628990) (lf 9961593089371192508422)) (node (lf 8781442908838841073806) (lf 11543543852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 1117012562409111636) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992432) (lf 1153030365653811212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 3506557) (lf 3825410071) (lf 3825410071)) (node (lf 136351858360472) (lf 1080966172666970164) (lf 136351858360472) (lf 136351858360472)) (node (lf 9150593986187843141784) (lf 1022408384407977998) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114800375) (lf 990888685111476246) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756950164750401552) (lf 1144026464464650316) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 1044959919126413348) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249067247) (lf 7674638256163890004000) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 598041) (lf 3178801) (lf 7305757426680649449520) (lf 598041)) (node (lf 90671650296583557193433100) (lf 126450682986524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 16912449636) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 17181925596) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3490139) (lf 8560262142076933308496) (lf 3288604689)) (node (lf 132503030849681) (lf 9297996778346138517550) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134467) (lf 8855419057754612645974) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 1153006176531857422) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50029725442067) (lf 113258757996572) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029082) (lf 1008918473160097844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 1022418280549646358) (lf 139103053766861) (lf 139103053766861)) (node (lf 136905775456473) (lf 140752253534230) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773132750418941878306) (lf 131950455947364) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 98531217821735768226848774) (lf 1144016568389894202) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 1022420481317765168) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124345056) (lf 1153025968949411872) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1646761) (lf 3522875) (lf 1153035865627951152) (lf 1646761)) (node (lf 103915460010125) (lf 1035951066443415580) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1117004865827668044) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 6936669403027247153164) (lf 16175177933) (lf 16175177933))) (node (node (lf 221203) (lf 3309929) (lf 221203) (lf 221203)) (node (lf 3825639475) (lf 927837186387722286) (lf 3825639475) (lf 3825639475)) (node (lf 14564384967) (lf 1035951066443448416) (lf 14564384967) (lf 14564384967)) (node (lf 2056437) (lf 1153018271159943182) (lf 2056437) (lf 2056437))) (node (node (lf 1946378253) (lf 1089588) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021037) (lf 1080981565829988404) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114554583) (lf 1022421579353014298) (lf 17114554583) (lf 17114554583)) (node (lf 1024123) (lf 6936804518712649908250) (lf 1024123) (lf 1024123))) (node (node (lf 15503532199) (lf 119852807651356) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 119860458373196) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022431476971077688) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 140752253616160) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3227927) (lf 1153024869706203172) (lf 1138823)) (node (lf 15637749927) (lf 15435874332) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 819284) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 140752723607612) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887797121270329483274) (lf 3391821) (lf 1153029269363392572) (lf 9887797121270329483274)) (node (lf 97318524510351) (lf 963864884029063212) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 1117005965339426894) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 1153022669072302092) (lf 17114718439) (lf 17114718439))) (node (node (lf 1252047977019793414) (lf 3408249) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1107989974287270038) (lf 8855419035764380090414) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103971162662587912732344344) (lf 1022420478901846028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566517) (lf 6789122477532624715798) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819062927) (lf 1089636) (lf 12819062927) (lf 12819062927)) (node (lf 13356277955) (lf 1135039055815114804) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 140752723378208) (lf 15101272273) (lf 15101272273)) (node (lf 139104127525053) (lf 6493992592248802672672) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 581639) (lf 3309861) (lf 1153025969352065062) (lf 581639)) (node (lf 11745452195) (lf 963883575726948380) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 131956025983066) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 120960238510160) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 3424599) (lf 1153049060707205182) (lf 11745222795)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 1135030259721961556) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363537) (lf 1044956069225103372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 729113) (lf 3408255) (lf 729113) (lf 729113)) (node (lf 94905178124558541550665754) (lf 688180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064346) (lf 1022424877082640398) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114783975) (lf 7674692293861860409366) (lf 17114783975) (lf 17114783975))) (node (node (lf 123156108083344) (lf 1144027563976278094) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953940565911115726917) (lf 7896125300132025040954) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 9445746396616225063072) (lf 846767996055027750) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 141304359002353) (lf 7969822190140798730272) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1253511) (lf 3309873) (lf 8560136023695180660784) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 139646433132572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 138553901154406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 6493893502061884063756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3408225) (lf 1044956074325377112) (lf 10805715087)) (node (lf 1080961229026328744) (lf 117659421818926) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 981902380672499858) (lf 1008923970986836054) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974965) (lf 990879888481452046) (lf 974965) (lf 974965))) (node (node (lf 10404368996933625331722) (lf 9060515868) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548349) (lf 1008919572671742004) (lf 1548349) (lf 1548349)) (node (lf 138553499295962) (lf 1022425977131155478) (lf 138553499295962) (lf 138553499295962)) (node (lf 141303956283577) (lf 7674566195271317061658) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 774711505958748292) (lf 918828887084204060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118211393151171) (lf 9150548933142830039098) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 1022431476434206768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195139) (lf 990899680899006496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812045835) (lf 3309887) (lf 140752253747248) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 1144037459110920220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448463) (lf 1117004865827799116) (lf 14027448463) (lf 14027448463)) (node (lf 15906480301) (lf 6936696424625011425292) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 4094074917) (lf 8486430111093989425198) (lf 4094074917) (lf 4094074917)) (node (lf 119311441649815) (lf 1117019159478976612) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 990895281644470286) (lf 2056439) (lf 2056439))) (node (node (lf 4093911069) (lf 123151745187847) (lf 4093911069) (lf 4093911069)) (node (lf 16912982188) (lf 119853479051316) (lf 16912982188) (lf 16912982188)) (node (lf 2089179) (lf 124809334964250) (lf 2089179) (lf 2089179)) (node (lf 2072827) (lf 7674692296060883664922) (lf 2072827) (lf 2072827))) (node (node (lf 15503581351) (lf 131948911951900) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 131955086458956) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 140752723574840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260685) (lf 8560036937906308562980) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 7969786163542802956324) (lf 286727)) (node (lf 3825541159) (lf 102260219002908) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 119860592590926) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 1022425979681292348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3227973) (lf 1153024871048380472) (lf 13624254603)) (node (lf 1433647) (lf 139646433263644) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1080977167783460942) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1153009474932572172) (lf 7584210991) (lf 7584210991))) (node (node (lf 3557007379) (lf 3408241) (lf 3557007379) (lf 3557007379)) (node (lf 12819308711) (lf 963865983540953134) (lf 12819308711) (lf 12819308711)) (node (lf 14430036119) (lf 9372063008604333998182) (lf 14430036119) (lf 14430036119)) (node (lf 2056371) (lf 1153029266276384782) (lf 2056371) (lf 2056371))) (node (node (lf 10805797007) (lf 12483354682) (lf 10805797007) (lf 10805797007)) (node (lf 1564859) (lf 1144034160575987764) (lf 1564859) (lf 1564859)) (node (lf 1144037465285902542) (lf 1022413883174158368) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1711436586065756268) (lf 990896381961420826) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597579) (lf 3195163) (lf 1153049058962374692) (lf 1597579)) (node (lf 15637815465) (lf 927853678659469340) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 17046683732) (lf 14698520779) (lf 14698520779)) (node (lf 1117020816129196200) (lf 1022431477776384068) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918813498284261508) (lf 3408207) (lf 8560226102284798001212) (lf 918813498284261508)) (node (lf 131404458762415) (lf 8855274919476792344620) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085573325) (lf 1008923970718318676) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 8560136003903971360780) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237139) (lf 3187075) (lf 1237139) (lf 1237139)) (node (lf 66524279119897) (lf 8855473078959908634670) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 1022435872064864268) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 1153009475603660822) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 16644087928) (lf 1564823) (lf 1564823)) (node (lf 14161633475) (lf 12482936890) (lf 14161633475) (lf 14161633475)) (node (lf 17248821409) (lf 1022420480512458788) (lf 17248821409) (lf 17248821409)) (node (lf 9335178535360133824700) (lf 6494001599448057430048) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 139271) (lf 3260711) (lf 1153049059096592422) (lf 139271)) (node (lf 6862972516324592599178) (lf 1117005965339246620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 126458870415456) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 124809335472216) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3227993) (lf 1153035866970128452) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 11677368366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906933904) (lf 1117019159478976596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 6493929531958414721038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 8925904924) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 15435874356) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853147) (lf 1044959917650018318) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 117656804687958) (lf 12013838499) (lf 12013838499)) (node (lf 112163408068740) (lf 8043708259921224646714) (lf 112163408068740) (lf 112163408068740)) (node (lf 811043) (lf 1022431475763118118) (lf 811043) (lf 811043)) (node (lf 141304224751857) (lf 7305757417884556427296) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1384581) (lf 3227961) (lf 990899681972748336) (lf 1384581)) (node (lf 103915460059277) (lf 1117010363385823260) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 6936651388628737638412) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3424613) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 131953073193006) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 9298239994716249522262) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 1153011674090078222) (lf 974931) (lf 974931))) (node (node (lf 14698373275) (lf 1080958476085460999) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 117653516222516) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101288655) (lf 1022405086678351898) (lf 15101288655) (lf 15101288655)) (node (lf 141303956185273) (lf 7674593216869081333786) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1368103) (lf 11677319196) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9150566947541339553850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 140749300326448) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 7969930276531855818784) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 7674674287159932289060) (lf 548875)) (node (lf 7046766629) (lf 13690830876) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 131955220676686) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 1022435875286089788) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624369291) (lf 3162439) (lf 140752253812792) (lf 13624369291)) (node (lf 26941189316623) (lf 1144040757645852700) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 8486466157483194499150) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 7231916387398939181068) (lf 8523735119) (lf 8523735119))) (node (node (lf 1243022086335823890) (lf 3359091) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 16577405095) (lf 1116988373153251374) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348821) (lf 1022401787203895308) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056518695862450) (lf 990906276760911886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12819112087) (lf 1106004) (lf 12819112087) (lf 12819112087)) (node (lf 17114325179) (lf 1135030259721961524) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401054597152) (lf 1022421579755667488) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14020088513050675347516) (lf 990906277566218266) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7158066364012550996100) (lf 3244321) (lf 7674638259462424887334) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 112156897542172) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 131955757547606) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 140752723673156) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3244369) (lf 1044956072446328892) (lf 1171471)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595529) (lf 1117010363385823316) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 990899679556829196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 9298276001523035996206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 1022399588314824718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800679) (lf 7305658333195195957270) (lf 8523800679) (lf 8523800679))) (node (node (lf 53328528777241) (lf 17046683655) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 12483067962) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474257) (lf 1022431475628900388) (lf 141302345474257) (lf 141302345474257)) (node (lf 1720444884832075838) (lf 6936768493214165762080) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 335889) (lf 3440941) (lf 1153022671488221232) (lf 335889)) (node (lf 26941055082509) (lf 119852807913500) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 15435874404) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 140751984877656) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3391835) (lf 990910678565584966) (lf 2214731789)) (node (lf 97318524526761) (lf 7896044228741662457902) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1144046255204073556) (lf 6107603027) (lf 6107603027)) (node (lf 141303419117745) (lf 6936669404126758780942) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14564139161) (lf 229383) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 17046683700) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224362949183415074970) (lf 1022405086409916438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466033208) (lf 990906277297782806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894275619) (lf 126452763508836) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 9371873833230728282170) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 140752723427366) (lf 57731139018789) (lf 57731139018789)) (node (lf 9482770506747171700960) (lf 8560136014899087638560) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1646737) (lf 3391803) (lf 7969930285327948841008) (lf 1646737)) (node (lf 103915728511117) (lf 1080983764853276700) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758518798) (lf 1008918473160163404) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389500973) (lf 6051225687487578062860) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 3457383) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 7896125293534955274286) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 1035947767908565082) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 679987) (lf 6936768483318561112078) (lf 679987) (lf 679987))) (node (node (lf 2214830107) (lf 981880385338818606) (lf 2214830107) (lf 2214830107)) (node (lf 68723570810909) (lf 131948912214068) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843407) (lf 1022418280818081818) (lf 1843407) (lf 1843407)) (node (lf 9445854497302812360888) (lf 7969786158045244817434) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10847144907794660253702) (lf 112155286732828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 113263388508236) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1022420481854636088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227913) (lf 990910676015448096) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 9518817198302440800262) (lf 3326229) (lf 7674692301558441803812) (lf 9518817198302440800262)) (node (lf 11342766245) (lf 14630469660) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 14362001492) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 1044938474623098940) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 3293511) (lf 8560145037491505184828) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 1144052852273938460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 981897975176052814) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1153018271025725452) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 16577257623) (lf 9150548926545760272430) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348761) (lf 1022413881831981068) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121131061) (lf 140752253468686) (lf 8121131061) (lf 8121131061))) (node (node (lf 1564833) (lf 14630469639) (lf 1564833) (lf 1564833)) (node (lf 17114325167) (lf 1135033558256894004) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 1022435873407041568) (lf 15101305041) (lf 15101305041)) (node (lf 141304224653501) (lf 1044956070164627482) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 122887) (lf 3195173) (lf 8560118003799113007142) (lf 122887)) (node (lf 11611234467) (lf 1135019264605519900) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 1044959921408114758) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3424597) (lf 1153035866567475262) (lf 81605370723237347941498886)) (node (lf 8781505959783715651726) (lf 126455380754476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353741) (lf 1144034160575987796) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 990906276626694156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 3539325) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399019) (lf 1144016568389681204) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454455960) (lf 1022413881966198798) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130791) (lf 1153018271696814102) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089471455658008) (lf 963883579015348302) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 11953868503918762827842) (lf 138550948364346) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 123709622460577) (lf 140752723410980) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067199) (lf 990888685782564896) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 598057) (lf 3211569) (lf 7674692308155511570480) (lf 598057)) (node (lf 90673421238059478307651620) (lf 131948912214044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 17046683748) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 140753059471464) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3539291) (lf 1044956073788506192) (lf 5436088337)) (node (lf 132503030833321) (lf 112161863598126) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 9150566962934502342742) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 6493974567954688507918) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738724379) (lf 5637373959) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 1144026463994478644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218701) (lf 846759199962005526) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775325369) (lf 1153049058022850582) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10773348923201055662114) (lf 1080990363466727526) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 118210990497987) (lf 8043744288718243676218) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076771388835266596) (lf 1130506872374657072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1157564758855909600) (lf 7305793446681575456800) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 7379454317793767374980) (lf 3195197) (lf 990910677089189936) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 1080987063388209180) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 8486466156383682871372) (lf 14027448519) (lf 14027448519)) (node (lf 16175177901) (lf 990876589812301836) (lf 16175177901) (lf 16175177901))) (node (node (lf 679955) (lf 3342697) (lf 679955) (lf 679955)) (node (lf 33538930286629) (lf 7896134300734210031662) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577667287) (lf 1080987063388242016) (lf 16577667287) (lf 16577667287)) (node (lf 2007267) (lf 990893082621181966) (lf 2007267) (lf 2007267))) (node (node (lf 4093878299) (lf 425991) (lf 4093878299) (lf 4093878299)) (node (lf 12685099180) (lf 1117010363385823284) (lf 12685099180) (lf 12685099180)) (node (lf 1794263) (lf 1022424877887946778) (lf 1794263) (lf 1794263)) (node (lf 1040507) (lf 990893083426488346) (lf 1040507) (lf 1040507))) (node (node (lf 11745419427) (lf 123151745187868) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 123158993305676) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022435875017654328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178765) (lf 1153049058693939232) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 990906278237306916) (lf 1204359)) (node (lf 11879653541) (lf 16107044892) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 15435874388) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803241) (lf 140754334220348) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887797121271134814221) (lf 3440973) (lf 7674737350748855124028) (lf 9887797121271134814221)) (node (lf 105015240155303) (lf 1080958476085526572) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 9150621001731984375886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 7010609501709550452748) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 3424633) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675349635222) (lf 9150566940944269787182) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103972048106303450790821912) (lf 1022421578413490188) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564565) (lf 6936696430122569564182) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269903) (lf 819207) (lf 1269903) (lf 1269903)) (node (lf 13624713411) (lf 1144046255204073524) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 1022408385884373028) (lf 17248821465) (lf 17248821465)) (node (lf 9445872513900345131228) (lf 6789140497428692369440) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1171591) (lf 3326245) (lf 7674728331454972461094) (lf 1171591)) (node (lf 12550791339) (lf 1008919572671741980) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 136354072559706) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 124809335406672) (lf 614443) (lf 614443))) (node (node (lf 13892706443) (lf 3473751) (lf 7674737355146901635140) (lf 13892706443)) (node (lf 62125695688749) (lf 139649520484396) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906966728) (lf 126450683117652) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363505) (lf 140752253452300) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 3441023) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 14362001460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547386998810) (lf 1022425976594284558) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2089207) (lf 7969840199041750106134) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 117656804573268) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 8043699252721969889338) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 1022420480646676518) (lf 1859683) (lf 1859683)) (node (lf 141304359002337) (lf 990893083829141536) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1384583) (lf 3424565) (lf 1153024870511509552) (lf 1384583)) (node (lf 97318390292645) (lf 1008923970718318620) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 139653412798566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 6936615359831718608908) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 3490145) (lf 140752254074968) (lf 11879456911)) (node (lf 1080961229026328720) (lf 119858445107246) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369477) (lf 1035945568885309526) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 1153009475066789902) (lf 958563) (lf 958563))) (node (node (lf 12550627475) (lf 126452897726492) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1080977167783411764) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520908) (lf 1022431474689376278) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905641238745) (lf 990879889286758426) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 774711505958748292) (lf 94563637493788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127007486173379) (lf 9298122885732774887482) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 1022435874480783408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260675) (lf 1153029267484344352) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812062219) (lf 3350935) (lf 1153049059767681072) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 126450683117596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 1135019264605716556) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 7010483400919983849484) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3506539) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 8855364992568851546158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 1144040757645852772) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 1153024868229808142) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477261) (lf 123154362794036) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 1035947767908483124) (lf 1564735) (lf 1564735)) (node (lf 17114521807) (lf 1044959918455324698) (lf 17114521807) (lf 17114521807)) (node (lf 2089211) (lf 7969840201240773361690) (lf 2089211) (lf 2089211))) (node (node (lf 8486285992611741450374) (lf 136347495333916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 138552156323916) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 855787289937690684) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 1153012775078117412) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 990888686051000356) (lf 548871)) (node (lf 7046766631) (lf 981886979388424220) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 123159127523406) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 936852083230507068) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3260741) (lf 990906279579484216) (lf 10403045515)) (node (lf 34637904994347) (lf 1080990361923141660) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412365) (lf 1117005965339295822) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 6936714439023520940044) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704491027) (lf 3441009) (lf 5704491027) (lf 5704491027)) (node (lf 12819308695) (lf 981880382318870574) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 138001326563388) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 990900779202691086) (lf 1859795) (lf 1859795))) (node (node (lf 12819112091) (lf 13691297868) (lf 12819112091) (lf 12819112091)) (node (lf 17114325179) (lf 123152013983796) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1022418281220735008) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 1153025968546758682) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3522845) (lf 6789194543922755797030) (lf 1335443)) (node (lf 15637881001) (lf 112155823800348) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 119861129461846) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 1022435875822960708) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7527046280383705464964) (lf 3440975) (lf 1153035866433257532) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 112161729380396) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595533) (lf 117654455763028) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762097385646) (lf 1153024868095590412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 9150620984139798331438) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043033) (lf 124809334849548) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523817079) (lf 6125057705276382412822) (lf 8523817079) (lf 8523817079))) (node (node (lf 1564815) (lf 16644104312) (lf 1564815) (lf 1564815)) (node (lf 8338874188302428700867) (lf 117660227125306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 1022421580024102948) (lf 123709890961617) (lf 123709890961617)) (node (lf 1720444884832141422) (lf 6936723457217891975200) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 204807) (lf 3309863) (lf 6936804530807277813808) (lf 204807)) (node (lf 1417261) (lf 1135020364117164060) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 131956428636256) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3277145) (lf 8560262135479863541828) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 1144009971319865390) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609772716176) (lf 1135033558256894036) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419314385) (lf 7305586271203111387150) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563877015) (lf 3489890311) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 16107044916) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 140752723230734) (lf 121510733439131) (lf 121510733439131)) (node (lf 66527500640313) (lf 990899680227917846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476983971) (lf 1080981567373705302) (lf 11476983971) (lf 11476983971)) (node (lf 112163609419908) (lf 8855364999165921312826) (lf 112163609419908) (lf 112163609419908)) (node (lf 1892579) (lf 1022435873809694758) (lf 1892579) (lf 1892579)) (node (lf 141304224751841) (lf 7674692299359418548256) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1646725) (lf 3277113) (lf 1153029268558086192) (lf 1646725)) (node (lf 103915728511141) (lf 1135024762163740700) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 139654620758136) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 990874390789013516) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 136351119769646) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 9372026971011221946454) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7674593210272011567118) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 1144008872278605868) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860061) (lf 119852807913524) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843419) (lf 1022407285701640218) (lf 1843419) (lf 1843419)) (node (lf 141303956054201) (lf 1153012774407028762) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10846892702916925472774) (lf 95663149137948) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 9371927876426256826426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 140752723509296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 990906277968871456) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 990893084097576996) (lf 286739)) (node (lf 3825606697) (lf 13825064988) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 136353267253326) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 120958896332860) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 1153049060304551992) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1117024657037197340) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412305) (lf 8855401038958056620110) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 7305703363693911605260) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243039678521868306) (lf 3391859) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 12819259559) (lf 1144009971320127534) (lf 12819259559) (lf 12819259559)) (node (lf 66526426882133) (lf 1022405085738827788) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389599349) (lf 1153035863346249742) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319063) (lf 14362001415) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 136347495727156) (lf 1564847) (lf 1564847)) (node (lf 193520556769312) (lf 1022424878290599968) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304224719069) (lf 1153035864151556122) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155205) (lf 3277089) (lf 7969786164642314584102) (lf 1155205)) (node (lf 3959808043) (lf 1035940071326973980) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 136353804124246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893003) (lf 1022431477910601798) (lf 893003) (lf 893003))) (node (node (lf 43433863553039) (lf 3260753) (lf 140752253845564) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 119858310889516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353743) (lf 1144031961552699476) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 1153029266142167052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204823) (lf 3441021) (lf 204823) (lf 204823)) (node (lf 16711622825) (lf 12482723892) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570648) (lf 1022405085873045518) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800663) (lf 6936768487716607623190) (lf 8523800663) (lf 8523800663))) (node (node (lf 53328528777233) (lf 17046757502) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505183301) (lf 126456320278586) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 1022435873675477028) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902529086) (lf 7231916398394055458848) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3457325) (lf 7010609521500759752752) (lf 598033)) (node (lf 33538393350157) (lf 123151745450012) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 16107044964) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 127558584336488) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3440987) (lf 140752253927494) (lf 3288473613)) (node (lf 97318524526737) (lf 8855274920576303972398) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 1135043453861691476) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014928) (lf 7674539167076483022862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972878685320454294) (lf 1105948) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 102816351084699) (lf 927853678659469364) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977997) (lf 1022407285433204758) (lf 123709890977997) (lf 123709890977997)) (node (lf 141303956299993) (lf 1153035863883120662) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 55528894308389) (lf 126452897726564) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 963872580610719802) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 1022418282294476848) (lf 59930162274341) (lf 59930162274341)) (node (lf 1157564759124410608) (lf 1153024869437767712) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1384601) (lf 3473723) (lf 990906279042613296) (lf 1384601)) (node (lf 130304812916909) (lf 1144034160575987740) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920480632667160590) (lf 112156897607756) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 6493947545257412608012) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8043699246124900122670) (lf 12550824083) (lf 12550824083)) (node (lf 14564384979) (lf 1117012562409193562) (lf 14564384979) (lf 14564384979)) (node (lf 111830139851395718072385586) (lf 7674638246268285353998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236557) (lf 1008901983103090734) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570745373) (lf 139646433132596) (lf 68723570745373) (lf 68723570745373)) (node (lf 2089185) (lf 846761398985261082) (lf 2089185) (lf 2089185)) (node (lf 9445854497302812229816) (lf 990888685379911706) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10847144907794593103878) (lf 113254932578332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 13690896460) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260681) (lf 8560262115688654241824) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 990895283120865316) (lf 1138821)) (node (lf 11879653543) (lf 15033171996) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 14630469716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 1044959920737026108) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652997286160605194) (lf 3342663) (lf 1153025970828460092) (lf 9887652997286160605194)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 9150566958536455831630) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 6936804511016068513804) (lf 16175194319) (lf 16175194319))) (node (node (lf 1252013892092182534) (lf 3252619) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 855785096216887446) (lf 9298122879135705120814) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769429) (lf 1022418279878557708) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 1153049057485979662) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111055) (lf 14630838362) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 1144040757645852724) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 124809335013408) (lf 17248821469) (lf 17248821469)) (node (lf 141304224522429) (lf 140752253567002) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 188423) (lf 3227941) (lf 7231970444888118886438) (lf 188423)) (node (lf 12550774955) (lf 1144026463994478620) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 14630551642) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 140752723689542) (lf 909355) (lf 909355))) (node (node (lf 9961593105863934074886) (lf 3473749) (lf 1153040264614051902) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 131952938975276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 123152013983828) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363561) (lf 1153035863212032012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 270361) (lf 3359103) (lf 270361) (lf 270361)) (node (lf 34638710399003) (lf 13690830900) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1022418280012775438) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 7231970436092025864214) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297089471455625232) (lf 1080977169192976462) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953940561512800755778) (lf 139650460008506) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345441441) (lf 1022413883576811558) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099734106302) (lf 1153018272367902752) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205152083657228294) (lf 3244337) (lf 7969840213335401267248) (lf 9740205152083657228294)) (node (lf 90673421238059478307651596) (lf 136347495596060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 131956831289446) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 5903597691702104670220) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3318163) (lf 140752254009424) (lf 5436219409)) (node (lf 132503030833297) (lf 113261375242286) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 9298140915524447191126) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464106941382832) (lf 6936696425724523053070) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738707979) (lf 9060384796) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 113255335444532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232520908) (lf 1022420479572934678) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141303956283625) (lf 6493974574551758274586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348927599102173218) (lf 94561490010140) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 118211393167559) (lf 963872581550260282) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1022424879364341808) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281824) (lf 7674728328156437577760) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1138699) (lf 3244349) (lf 1153040263674527792) (lf 1138699)) (node (lf 130304812884109) (lf 1117015860944044060) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 1008918473428697164) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484301) (lf 1153006176397639692) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (node (lf 4094107701) (lf 8043708253324154880046) (lf 4094107701) (lf 4094107701)) (node (lf 14564384919) (lf 8855473106447699329120) (lf 14564384919) (lf 14564384919)) (node (lf 2007251) (lf 1153022669206519822) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 1105972) (lf 33537051025421) (lf 33537051025421)) (node (lf 16912982202) (lf 1135024762163740724) (lf 16912982202) (lf 16912982202)) (node (lf 17114554575) (lf 1022431474957811738) (lf 17114554575) (lf 17114554575)) (node (lf 1007707) (lf 1153022670011826202) (lf 1007707) (lf 1007707))) (node (node (lf 127005338427555) (lf 6711312412) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 13691027532) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 124809335210040) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195149) (lf 6494001601647080685604) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 1153035864822644772) (lf 1335431)) (node (lf 12416524453) (lf 16643981340) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 16107044948) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465800) (lf 1022424880303865918) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 112711552835723) (lf 3457357) (lf 7969885255928744820796) (lf 112711552835723)) (node (lf 97318524477583) (lf 1144008871808237612) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 9298239990318203011150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287171734) (lf 9298140893534214635566) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103972048137830297584074776) (lf 1022424876948422668) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564533) (lf 7305631311597431685142) (lf 7852564533) (lf 7852564533))) (node (node (lf 1564827) (lf 1106020) (lf 1564827) (lf 1564827)) (node (lf 14161584323) (lf 1144050653250650164) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 1022413883442593828) (lf 15101272225) (lf 15101272225)) (node (lf 9445872513900345131196) (lf 6936714450018637217824) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1237127) (lf 3162407) (lf 7969876236634862157862) (lf 1237127)) (node (lf 11745452171) (lf 113256409186332) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 138553095848026) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 138003474939984) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13892968591) (lf 3490135) (lf 7969930296323065118788) (lf 13892968591)) (node (lf 62125695688745) (lf 1144008871808499756) (lf 62125695688745) (lf 62125695688745)) (node (lf 8265082710607389065360) (lf 131948912345172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 1153049057351761932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 3473791) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 14630469684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 1022431474152505358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781975) (lf 990895282181341206) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 123151745449991) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 9371864826031473524794) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1022421580158320678) (lf 827491) (lf 827491)) (node (lf 141304358969585) (lf 1153022670414479392) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1646727) (lf 3473717) (lf 1153025970023153712) (lf 1646727)) (node (lf 103915728511147) (lf 117654455762972) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 136355548954736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 7674485122781442850828) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 3514795) (lf 1153049062452035672) (lf 14026940559)) (node (lf 1080961229026295952) (lf 123156980039726) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973385285) (lf 1117010363385938006) (lf 5973385285) (lf 5973385285)) (node (lf 958547) (lf 6125057700878335901710) (lf 958547) (lf 958547))) (node (node (lf 14698111123) (lf 131950455947292) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1117005965339246644) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944780) (lf 124809334931478) (lf 138553297944780) (lf 138553297944780)) (node (lf 136905641238713) (lf 8560009910810986151962) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 92370051022980) (lf 1035922479140667420) (lf 92370051022980) (lf 92370051022980)) (node (lf 127008023044291) (lf 9371909862027747311674) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 120958091026480) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326211) (lf 7674737335355692335136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 131948912345116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 9150621000632472748108) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 7674566187574735667212) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 3539307) (lf 12013756563) (lf 12013756563)) (node (lf 12819308723) (lf 9150512897748741242926) (lf 12819308723) (lf 12819308723)) (node (lf 14430134471) (lf 1135043453861691492) (lf 14430134471) (lf 14430134471)) (node (lf 2023635) (lf 1153025967741452302) (lf 2023635) (lf 2023635))) (node (node (lf 4093878285) (lf 6711312391) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705583) (lf 1080983764853276724) (lf 69823216705583) (lf 69823216705583)) (node (lf 1761487) (lf 140752723329050) (lf 1761487) (lf 1761487)) (node (lf 2056411) (lf 990895282449776666) (lf 2056411) (lf 2056411))) (node (node (lf 1384489) (lf 138546787024924) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 139651667968076) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 882808887701962812) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162383) (lf 6789194542823244169252) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fe16b8074a47b10dc5fb523b807a0ae241bc917106d48e606f807491a7053403a47af8e5e133c29d88d311be21c44a0833d0c6e1eba91bc2d1246b1a6415a44eb826605042755233a1de1c6431787848a830cf49168540a463485c2a6865b09b2135c11c8235005948be17782ed237947463be86a323a148b6439887f11a948ae3be873b0d361eda88fd11f119522ee48f88ba914b1a0c244863f114a11a2914c0eb00e944b63bc81552259489e43f887291db242c476522587c217aa49bc93710d61ea63ba87a90dce0ce2911c6b305760ac2910c4cf0a71487e03982e0a43b1e043cf86f906a1226e44d921b925a236a451c939114546262e09188a4331cb434387a6a42f194c383854ca3630f2c2ed48dd91ba46c290ac66f012a4472909c6212423088c199520f8a0a0c82906c17b1fa1482e2538482a413103c03a52078ce21f52411c9251045481641792038fde015a874c7810cb2090412190e891f320b4432c91710c9229647c892d114921a646b8868a403133c27551ff8bca18928fec6730d9d1f9e3f387a6a3f71a043d351f991f618fa215c675085610b23f0c7e1125547de24486b4a2ff0b9c8c747e78eee24dc49d87e70fc224a4466917f0c5e1e2a8fac15121e546663bb841d0cd646628f9c23d0cb547c68de865aa3df237449991c7236147ae3bb88dd23d646c28f6c237230547ae46587a70fce1b6c4948784a3d324e446551b18eee14f429d863523611eb63ba87aca3cf0f8487351e58d1a1eb246ec773126e24ec3f387e1125223348f247e58fca237287ec78121f945b602b916d0659479629e853b0c5e1b7c3c251d5848605848d6c3852359460e3c082e7230543ce3c082e7070a0d4a297c78121e514ae33691d50f4d0b7629580710a5d0b6e16e806b05b5478e3a1812b0641478633a837aa3bf1d0c190442d8d2e196a214c42d085200b28eec7750f0a46348edc7750e5a1a1c3d451d9844a18922efc5c10bbd475e210919ca3ab46343c551d38f761eda8e8c38b0f6d473e1c887b6a39b171c2e581fc91ef1f9c47b863ea39718fc494893911ed472633a8fdf04f60b440fe51c78fca234a8e2c77523821e148e1c9290fce232c49b910ea383107c34687750db61b7c3d384c30a7146fe49688cca37b109c211802ca3771e9c261c4c3119946e604683a5020200b28dbc3730cf209ea8dac29d05bd46ce2fa85dca317462c49e51b18dca1e9a8d7c5c90b9600b28d6c78105ce0d628d5c72f0f4d46a6498889f9216227a8d3c5550cee1e8a8d2c6630912106c04a843aa3471acc8d0c92b125a24128cfd0eb1205467633d914ca33710743ba919992761f8446689370fce24a43c286df0a71465e34091958eea1ea28c9c0bf232308f41c482b4a31f1d0c095831aa31b45c449b518b923e23aa878d0f10c7d46261e585de917b23b448588bca30f038c16f51858c7e234448588faa3070e141a85119a2321eba8c0c155223545fe3bb85390dbe1e228bec6310c7a1ad4144846aa2f7132c27447a78eea1e9a8bcc53922ef10ec4658939113145d60a68332a2e7232c8b8c939125121464858850a2df0cac02b916d90ce1fbe48087eea2d70bac38680fd063545a61cd83e4a2cf01042f082a103f9459601882150382077a8b1c0e70375028e017826d01454586406915f924e20aa8aec0cd0361456e038805b03fa0b4431150e78e82439a7f7c4ef09ea1c327f4cfe91fde0ffc7f24fe988020ff47f451598b8e179c32d41dd838207728abc043074210841f15155808208cc11a81fc878317241e04fdf842e085413d4fd59faa0fc41f78fd69fab3f7c1fb8fd488ff11fc1d083e2a2a7071c12250e5a1ca45441f483e708ea0e6c22c51518806101422c50e588fe43928a7c211041a3eac1348f9ca29b1e0411b865aa2971a74210865aa29300bc13a8451014d451e020821900e945161078326a28708cc33d84250cb5140e28184ff0e1945062028475098944fe36384c6a27b010c2048074a2773fd43578feaa27309b41705137a26a029433d827aa26b00bc051513390aa20d64938834a26300340008057079a1fa4446c92511191e363f389290f1944be3b9886b10e21f9c3f2892911a614ec29e86df0c5e1e32896c33f0dda14fa3f1c1d106d21f8a44ec41300e91f8e1d9871d012a16fc2ea88e50fc6213444e82590c7a10f2895c0690a5944a6450863f0fca23f2893c15f02c600b2892c93910d5448e0cb8320a24344242c5511f92722362261c7e1127512f625e806d09854476243841b087521b63ba886d10e21f843f2893b11a61e9c31a853c84b319bc12c511b8eea0dfc347822f0f5a4466881833ca1f716fc38f866921f5445e286858aa22b206c48b8802a02f074480b51138e861c32888c77f084a1532887c7750d1a107c3d386e50a7144363bd8677084a1e9437b854ca2170b9c3865109a1d62362883c71b0cda0dac3c351058f020b9c1a8510392764406496886c84b3025412c50ff85ca0ce287ec2e7047a0d4287dc1d10ba943e6243858aa1ef1dd446588cd0fce1f84494893b0f0a18ac3d350f58ffe249445550f385ce0d4a878c92d11f143be3bb84cd0a7143b61cd8403078543ae49c8936a1d3153426b84d90059439e2e3869f03f617c2872c3a107d5438e20d83cb08d11886034806f05c1187e30f80730c41) (q (ReplayFast.packedGroup 6 0xa76020829c9217088c92a49098eea45c2480c777244123c63be91d291c7038c89c433d8ef20cf22e8c5bf0ba1176e2e085da823300dc08c411b806e046a08bc037022d02c601a80b0816b00d405a40b3806a02ca05bc035016d07a601c81e883d700e40f541e78072079a0f7c03903dd07b601c81ec879f00ec1e743d180760f421e6c03b07990f4e01d83d28f571dd43d548df925a238a3f9c9390fe51f7648087dc910f240444348459202211241cc90110711fee48087fa90b3240442c480592022012449c9011125224648b88f0910b245c4424843922e210a40dc9171035203e48b880e90ff245c448482790fe209a45fc8df117d22e646f88b89143237c45048ff921647e247ac90b1211239648f891c90bb247c42e48b5923e22d2445c91f11c921f643e888a91e721f447a48c990fa2322458c87d1161225e43e889691af235c479487b91ae21ea43cc8d710f1216e46b885a908f235c423483b91ae20ea3edc9270fb5220e493888290eb249c43a4825924e20923ecc9250fb120fe492883e8ddf245437748fd92261bba3f9c90d0ddd18fe47f863e8fe323f431f40578fe6015a3f5c7f100ad1fa63f580568fbf1fa402b40158fbe00523eec7dd00291f6e3ed8014a2330dfc347877502aa08bc88c487390e621fc4a19194a36719fc2e091b2919b24b4466853ea3cb1dd48f243398ef20ce21a0c77906810cee3bc833a867f1de419f47858ee61e123c5c7730f1514f63bb853c8a731ddc29c453b8eee14ea29fc7770a7d174e2df85d28bab16fc2ea47e38cde1f8a258c67509614b162e492c4a5631df4958528d8efa4a32945c5c725154aee33992baa46f08cc91b5167842e459a051c0e3014545a60219168a36f08dc8db51938d4a464a8d3c77b234d4b8e34691aa88ff010c23f514981ca45220fec04103f90f9e02183e687d7010c1f543e580860f921f1c04307c50fa602183e88f6f1df43db43598f020d622a6c77f0a9944362a9910c8f431dec3d040a9805e02a2052c02f014907262e581c8874f17241d340c1807a03022f8c5c70be1029e01780a6815700bc05545ef8b8e17ba2f6c5c70bd917ae2e385ea83b700c40ed41e38062078a0efc03103bd078601881e0877f00cc1df43c580660f121e1c03307850f1e01983c686a31e041a843538f020d4a1aac78106a90d5e3c08356a20f1dcc88347a58ef61e923d1c77b0f451e7e3bd879e8f3b1dec3ce401f8062007a90bc77f242d473602091cc878300cc1e050ed806643b2744c24f04963a223ecc7d900294b8682286af20854b7e6308ae9057a2aea96ec3e70b920e8c38652db8e1a040c96952d98caa090c120870d25af134c26a802ca5ab3f3c853858921554b4e32a92d290d704ec43552d38ca6023c8d7525ba4b60c621d2c3a5085e008426d45dd8d0e1772968c6f50dfa1daa955c5c703f64aaa12ac66903a20952967c2e7070a478a912c7370d2e171c3099224a59b172c32a81df04f940ee20d848708d512c616b84b09dff3bfc146903aa57f0cc495f52cb9ee205bc74a4f7782da3dda594c68f0d0e2ca2964cea902f23f42963c14b03754b16203840d074d4b0e0b681791ce94b060a381450edd4afe1978074a57b1ce430e832f0ed9007e02e801f03bd3e260c485ba9d5b3e240b98eaca5771a5c25386d489631a5c25886d4a5731ce4198812106354a7e439887f253d1e363b9878ca43743ac470492ba43624aa84ac77321294ade09c916ea56b1c5c33287878ee61e1a959c5c725554ac6399928c90bf217c427c90b109d4abe80d82f921094ab620f90ee92e705cc6b24435886a25ca3c4c7730f1143fe11790fea557184c39a928aa553097c32d52a79d0a05cc7b052a585f23e8a951c697095e1b5293ac6130d261b428b8c4cf0a7542563c38937a2e224da848d091212922a648588a8a12317348484e7391f639ec0b98f5891f705b40bc8e7290d7137c93a478d8f1a21aa21ac94b02162622219c6670e3e16fc3bc822f05ca0ce4435886f1272242c47088fb0ba218fc21a84331a454a862d59162a53f250c8ed529d84aa2136472891f10994a6e1bb8280a53307446d252978b9a395294ac2011b9549c69388056a5270a6c1518358a523015c938809ca51f1a5c25786cea51b1a543db528b8d2617b2465c8cb127223642c552898e6e148c3b548eb91d6247c45348e79216239a943c6870bb522be0db88af120220ba3f6c9170fda015a250c4a12483490402b5285a2ca0c72941c8e5123e24ba940c14500e90a7614e81fc918b06dc462851ea4ff495c92a876ea4fb230440bc925102d49ee47688d0a4ab052492a490f925a243c37749b588ce139c4da5279a4f22a841b08a98a4f30d941b58b2ea4ef06cc92fd25f103549d6290810f24e7230c406c927101914861fc8520a4e349743f5526f905a06e28afc13d22dd1fde8af87f6a4db12ec03a526b98d20dfc5745269807e010419052678e3e244648f89110ddd49962848584a4c720a43ffc9250ffd49860d988c5918a497e48b882c917b1cc427488bd0bb5497649387f6a4b7069418e525982560c7292bc14b24ab039c03a5253807e010418e525188221daa927c0e900e949363fb89271031492e3bf855aa493015c0ea88350fd5491e2d781baa48b1e041bb52438a421fbe02b87ef118d49063f689171159) (ReplayFast.packedGroup 6 0x29ec3e28c58a81b0ff4720540b84024902a04c1bf03d50f5e25384210d2e0f5c9fac1a7090524367188dc70bb2391a1ebc4a70ce60f5c48687c50f964fd2a03c83b0fd54fd621085d709c645e422c8a7b8af2156a535c7eb11ae1842486d3f50ce6129c21085d707ae138c8bc845d08b21cc41e4869706fa1ed49ff87d10ef6154c3cb865b0b96067c0ca93e300e6102436993f7121a29ec8ed893d117629ac9fd8c490bee143c65b53fb8a1a144c6104a6b9c1a36546bc8e271b5e13a40b885cd099e29aa53dcc670bee3152486ce471b3224347208e171afa16240b88a7aa7eb19cc25384210bae0f5c271917908ba1a5ca0393f527f61d9414c86d2a80f01ac03480e306661d9436953fb8ce6129c21085d707ae138c8bc845d0d2e4fd43b286d304464fea9fac673094e10842eb83d709c645e422c86970f6a4ffca0286550fa233849fa84090da550163c7875b0fa14ff626784cb19690f5e2eb8673094e1a5c1eb93fd0da6089c2048624921b1cb48ed918b121933863bd830905fe140c67053fd8f6a4ff28bcc40322f14ff62eb867327fe4ff2a01d3212803239449e53ff8b2e15a449253fd87ae4fd29fdc26105b14fe60df81d2a7ef09a40ed53f585fe0c243e8877b0bae088c253867308420ccc0388ce107b64fa49f18502a7e70bec6d68daf1b0236a42c4817b10d54fc617d8db2a7df0d8c4f553eda7da0d741af89d8a7db2a841b48a00a7d31e3c8eec3c308b133863bd804325ba45e43c7845887af010c2eb84a70ce610849f286970f8a1efc3b286d319c2477495f83d7186147762108673094e01b4071845d0afe45e2670c57f06fa33843328c2899c3338438b93e90f0933866708b710e3647729f5c2a301ba0b629f4c92921d6486461953e786da27629f2c033005e11729f1c5c90afe0f9a9f0c3c909d94f7e11b93d927694f763c082e722254f6e11b8354a7b31be41ab53d7a31a1e2a9eac2e7278547e68fc82b4a7a7038405553d1901a20629e7c0d901554f363479194923b0b9c18d4899890e485448e88a311312dce5318cab02162dca9e5c20d24054f263878788a71b199c9c653c78ff620429e2c06905bd4f0e1c1823d06b14f0620e843ca777480c9dd53bfa4fa14729dec7270f554eee463851ca7731c8c3b553b7a5b20d429dac67906e61e7a9d9c72f0f554ec60fd8320a75f1b9431a8538a75b250449987ad0f5618ac9d5c6db0f094ea633c879ea693142c9a453a783a21c7c2e953a58f5618dc3738340a7470d8448953a18d1e1eb29cfd1e5178d4e7638c8788a7371cf448bc6a3122d4e6617481fca72f08cc13f539584660ad29c9c2330cb54e460e882fc958719943368ac2a71f133429d538d876617529c5c41f0d2211ba9c4c34b0e194e1e261853ca70b10a432d53838f0a46343d546398c7214e29c0c07f00594dfe3368784964b1a3c59247af82aa1eba999c71b26654df63478afca6f7143c27053798cd64c3287bc71b21ee23728bec69122f94dde1b6871b0f1121de43b880f02194dd690281b0a6e71fb4401537180e64dbe0378534a6db133c2668caa97d7038422e4b9ba6da2e6c1af8beaa6db0db41b38b32a6d701b41df536980d2131a996c4cb26594d9e40687e8a6cb01a429a536385ca0cfa9b0c6a50cb54d7e26584e0a6bb239448882f30e994d6e1ff82132483490424f53598e4e1c3c9a853578fc21e129aac6650e2e1e129a9c083226943fe26690fea6a343dc29c862f0c6a1e148c687a6a6971c8448850ff8e3243fc87b853912764d2a9a7c8db11b21f8487587850c561e9a9a6d0eb0a724d2e31a87a6a69317cc3b553478be60f242f55345a38e14ea9a1d18d0f0d4d060e281daa67f0e6c1f152eba5fa121c9758932916f199c286871d09960ecc2708439113e22da99ec711099e143c919533b8aaa4c1299cc69b0e76101c20a85ea8a5314a430c876aa66f223c44183b6a66b46fc29c533386da1e1a998c71925f94cbe1da887d00ad4cb628784e8a657101c204876a921f243c49d5233876648ca994c723252610543b753278fc2246a992c14d0a694c8e1138622a6431c442fb874aa63f089c313531d8fd6211c0f3531b89d222ec467531990b61faa98bc2070fd94c5611e8350a6271fac42d82c8a62317dc8e9c66723a548ce919915aa61f24ec8df915aa61b45cc3c350ffa37e1f8487f530b8fb62002984c119260f205c3ef53058cee1e72981c5d12603138497fc8b911d14bf63358784a5f719dc2a9879ca5f345cc3c452f7890e247297ac66b25d24bce8b98784a5e322a446852ef8cee1e7a976c5170b154bae3f2858aa5d3133c973c41d0a714b96107916ea5271c8c3b65287844a188a92ac41f0a7148ce27088b5119d48c638985170e9148863f5885b059547e606d8074a3a70ecc2e851cf8a261d228e4c22f068146c61128626a337132c453c8a7117613a28bec22b11fd45e61cd83e6a2e3143c3a4515b883a43ba8a7c77f246115063bc8540914b106c45251398d2245f289bc77722f122f62e088bc8a571dcc295512d883a44b23d7c7790f5d43fe3b99232a1cb01bc8ad50e3808247220eec03103b924e60179136925b1cc48d849278cbe466a492c04321c9247e109914e923b1a2487145dd8b82177248bc77d239d24563c0929291f705ec47d49138ef243fa486c5c1250d))) (q (ReplayFast.packedGroup 6 0x52c61d994b0a9bf089ca31c14928c5078e10f81e2a96f4acc93a94db042e52daa6ec7232769536e34986130d9d536648c874ca9af1ce418d53518e5e133c9a854d5a38e25049715379a6f24ba29a1d3430f4d1b6626794d28daf1b6432086d6a1d319cc25a86ce925b170449645438e16150c2a590e906b1534e3c2917324a953464659254a23f447c97654cf8e56144c3c293270e91514e1069452a99b1c8c3dc92faa99724c447a86b0a9931fb493754c78e7252f2a62c41b08d1530e3018748a98302041aa514b8b8e452aa5fc5750ab552f63c0910aa97743ac90c54b982ca43ca42ac0cf058a025c92e8854a96f03ac16c54b5a32a18dc19c54b391ce2342a58c5d1087223a645088e8a95f08840f154ad881e0f1aa55c7c9267552a61e592e3127e529e4548468a94b4954a51d1c712661e2aa50c6810cc21254358549f8be60aec359549d8e821c3246fc8df1209526e30185d0a933237c48d51eb82a247aaa4bc71b06c21e1aa4ad1090f4d467e8cf87a6a927467c35854918e321e12a47c0fb01fa1d4aa0ad415077d1d4e3ae87530e19523614981e6a917031c0d8548985f2074aa43c0fd01f61c32a42c4210d4a50e2404c8971011520e06580990ff221fc23383cca9031a7c158547fa8da1f7aa3ec4df01e20442231c6410c9e117222dc4630c8e116a22bc457088e196aa3dc10d064e51e64348812a8ef0fbc1cc810f286e0ed2a3ac3f905f251640e9883b90762222a39c2ad287151c62ec81e8a8df0354937546d902e045aa35c0d10fbd13e62f184f907cd51a6066803701e21fa44069464a8cf192432c845ea8cb05e408754638eca0ccaa30c0f302da043aa2fc1cf077151762d485a70da9516e44b8820a8b3137c1cc83b4a8af01a4052545585f2137c5b542c78fd6216c1635453807206fca1981e9107e20cc3ef860503a951461da887d0ff9513e0378532a41301e490480b0a89b03ac263544b889e131aa24c0e50989511e039806f0a594f1603793c4a88b045c00781e6a8874e6c16d5441829206eaa1fc40907d150f603681baa8771904327845ea87319ec9c9543790fa2052a1ac14b0a6550ce2ff85f5249150c640b811aa85f01cc03584c4a85b1da4313542b81ce0b7ca14c06f0375509e07092c69e17197c785542587ea1fb2a11c0eb098a01cc16f54218e821a7c0fd85eca83f191c32c827a88a31104228865a863f082c01b813324050c5e18f8701062d507609d80f12837139c08c541988ee0302a0bc0ff01020d2c0b554158a5a12941f1541381fe1c32a08c0f1021d503e0e281dea817009c0ef5405821a4ffe0048096a7eb138c29653e986221c32945c449077d492e0798173021d482681e809aa34711d4899c50507c543d604080a4a0db20ec4095063901620fc0f55061902e0462820c39b078540fe03c80b3013240f692e8800a05f04349e88118a05b0bac016502b809e01540ec913305953b9e7738802a00b13cc1f147a9a1d644943d450038e121bf418e4ff98ef23ea47fbc8ff10de24fc3d44fa98dc61bac7d2d1951ed7440c19c4f6581063cc607280a49e4f08740ef4f0ba3461e12781c21f03b53c0639c83189dc304c44f380f71006206c08c4ce18066482253dd20300ae207444b811900220f321f0cb4b15760d745da43db8e56144c27443d78dce0ce214cc1a7094e1a5c33983d70da629ec210848307b61f143e5875b0ea2338414c8421090615fc92589248533010c11184210cb60a641f082ff0a064b721edc4a70d2e19cc1eb86d314f60f6c670c309060a4a2a1edc2230f6a10849ff87d10ef6196c14c83db07c301b420182d904c211721edc4210f6a4ffc3e883db280a33821edc421124a11641ed83c287af108425386970eca089c0d384830812189425384210d2e069c24184090f6a19cc1f083dd0bc617940cf81950af215b41eb91dc9dbf03dc08b4ec58192031c7d949e780fa02ca418c0d501963b521ebc4210d2e19cc53d87650fa21dec32d84a7090610249f48227060e1b241eb93e508621194354879707861174041838505fe0e3c38684db004e03bc12282470142098c89e812d13ce3b1476f8ee91dc23e6c41890049dd30ff41fb90629dc33b8406a8831093e3cc44568ee79036045a770ced51f4a00d4a05483181aa162424f88ad1162206c4188117036605ec7974edfa0da3dac801906120aa3ecc0b682fb1d9f137c4f84ec59d8a3b3c820903d1dce3fe41fc8035019208249104ecf81ae3b3c01a8ff7093e490445682091036045c7934ecf81ae3ba47618edf07fa00dc10492409d8b00e4101828d1d8a035c92083fd07ee3c0a762cf0b1db23be47808ecf02e2137c50849e79d8a279c9fa8203107e211c429881f058e045c06480d71d91279e7709041207a3d944f38fa89dc3035c770849f1fef0ff41fb903e9dc322b4455881b0ffe045c05b8ec29d8b3b14815902f205a40a47d28ff709be162417d8b689d8b3b148368f6b20c23ecc4f3c16d09be279a762cec503da07bc02680550402002c24f8ee121ea02ca762c843108e200c40f81171d8a032c05b540b8196502a9fac20303d94f8e3a085f094f7108425386970b8e29ec3b282270c4a10249fa4a7b834e1a5c253867307ae1b4c2e382230842120c9f1807114f61d141994a7b894e108434b84830ce6171c9f1915127fe) (q (ReplayFast.packedGroup 6 0x27c8d78e2d0762366c2718975035e1fac901812710d22074196811b1aa5551624a83b31c4926764ce954392ee253c085898c933b089c3b48075133a5506a198a10a8af137c71654339c5a137c72552e19b1e267e26f8d94933b366c0bc816d1b1a34ac6bf844f0102515a4c9c679056617fc3cb95392a0653f437e864b0caa171c37a82470eda1dac4cf807300ba01940ff82190446087c4d295372a0e512c6cd8db51c5a39542e6899d189e313450c81ad035e50cc0df92e11b6d260e4c18019002e05ac4c981551aca05e4686553f899e14ea4cfc2b32a7217fc3cb86fd0dea172c0ef876b133e10346da8e2d1caa17345a1953d9432042c60d499f8dfa1bd43b695371b6a38b472a85cd133e266c95f55398bfe1e5c33c80611e2654e46cd553b85ae1b52a9cc5ff0f2e01b4a9b8e2d29fa17fc3cb85cb00d6077c33c95351b6a018478982b31b1a54e44f58a1905f217346fd87691ca954e62ff879702da05e46bf8d2b0a8a02842ac55378b920f0aa9ac06100d6039407592ccaa67494420a8d8caa5f54bc6c148d791ae1faaa98c5c70b9213cc1f3552f8bb23642a85c28d058d540e031950aa7d3497404b4945928a252403a42b38566287a345c68b086536367258e430b12366a6b9c64b0b921b3c3688e5504ce36d42e68e2d1a3b11244d3c40b077d0ace2ff87970b8e0acc30f8c5918a2317c2fa8e54856717fc3cb83730cf20aca4d2c2d5044e1b42159c35b0dfa192c5d989a705664fa463342b39692171c62c835b0e5a1a1c4d2837d232a24ec880891315ce0b442e38c590e5a192c32a86d10daa104c312806b0436088413e844f014a12fc03f8579056654ba4d2c5c70dfa192c38489a51a3a1b4436a84130c4a089c10d83189a3b09b41688ae706fe36346b9816f1a3926964d286fd0e1253dc78981bb02860c6a4d3d503134e319aa97cc3d22322b9aa81c6fd0c96067c3db49a79766171c62c872d134a269ca818c3d22322b9c0cf819d246d17fe37a86790f3a17fc3e2952daa5a287a929c6fd0e12494aa96cb492a57042c6105529837601bc0a195278dfa1c242e385cb06360c741c781fc8bff17fca8755259b660be46fc406380c2018c0dd55238b8e2a3e5408a8f0bea2a22a87c5c70c3e3164628950f18bd17fe2ff802f00c2018c0dd9515129517fe37a86790f3a1ee4a7e83730bfd4a7e2e3929f14a9548602b887d07754a7e52985f514a1268e2e389fb13f217d44fb49a1a9f227c2302c40b01ca112c26345ffaa2e171c2ff8b4d18aa288c62e8c630bea393ca8a876504e637dc17c8db08bff545c2e385ff143628743028a188bff545c2e385ff18ae268c62789a11c9e17e42fd82471b2e06b40d792211bc209b4a8949a19346545c12387632a2a09cc1368d971c8a36c46f081ad035e162410492211c7a0fb41fc80e5098e112c71445ffaa2e171c2ff8bad175e181632e85f51c9e1d8c3408d971c8a1624a4992188bff545c32586550bfe1d943b191ff0c0a5454139826d1b6237846cb8e451bee162471e80e50826131403a847b0436350c1598dc9051a0be456246058b8e017c02e86228bff393ca8a835b0b8e091c1368605133a2d0c62685ff0c02365c6f081ad035e1fb442b82c506fe4a7c48946058bea18143038d972a4205442e389a1035a06bc3f6885722360b146f055218ca61c1c2e3854d187205546bd5517a9ee1bf437a8f132a2e06ec8ff8770aa3f062c18d551d8b92546e20683c2aa3336842e68deeaa2f3c4c96355159b2e544e0bc8d26aa2329cc2fa8a74aa1f17d472754f7a9ee052403081baaa1b0394a2549c98fda272298cd3190589541e0a680750446541aa85c6fd0dea53dc963876eaa1304a418e5507843e09f2a82c0e5097d494637e86f508264942995c6fd0dea4caaa81c16302be46baa80c21f03bd53fe26f8b68a9fb285ca7dcb4102163062a7ccd8705f23602a7bcf13288153d616886d0a7d30e4c3db53bf810246ba8ffc5c7234701c403786229e2701ac07380e125993c2603581ba9e0b2354913833a9dcb107c29e4d4988261b2c4e1c0eb098925fe340872723290c5620483148fdf0ccc3a293bf0231011e01b80471d9517a63f7851a8a0f1fac43491448623051c27d84070a61011e01c8eeb06163bdc023803b1e12141c789814709f6101c29890ed0eba3c148b283111e2d141e01c8eeb06163bdc01d8f090bd2137c78284030a0d17a601c8eeb12f20be48b28ee48a0f00ec8208f08862b086c8ff43119dca0be42e6897e808f00e4775803b1e123524023814709f6101c298803f062a0c44185876d0bca4b72023c047031e3b72280c5010a0e1c32023c0391dd600ec7848d491a8e011c280850727d10126415880d0219011e78991a300723bac01d8f09008a011c02485e91386179478b830b1dee1d1c1958865139320b40db49c380723bac01d8f091a92351c18a83110e1a0e8c2b683ea8bd33c4c01c8eeb00763c244e189bf0a1e27242f4917909be3c122f4c5e50bd21daa8d1c0391dd600ec7848d491a8e1624787840508ea468c28283e9074617a49f454f381c644d21edc4cf07b553c6176824106a153be7b181731d0d53b633d8280a9371c44a4d54eb81c603ac22e4beb81d22faaa74c0e108bd539e28b94958e4e52542c754e58d8a1afc32d54e381ce4b1aa70c4cf0a7d) (ReplayFast.packedGroup 6 0x5174aad955508662e4c4c9950f0f2e544c139826d21ca36c46f085b305f238f43578b46aa1f10ccaad867900ca51745c989932aaa172437a933b078a05e47168d2b2aba09cc17c8db49727192c37a87c90d9e1e742d3899a88675554a2e80650dfa192c37a867917261f2436884330eda09b45cc8a80972751745c98064973305e46954b938dfa1bd45c9876d2a592e4e3cb87c72a1d2e3e5c98b8f0bea2e62ab1c0c52405548e4c99522aac317345c7555ba8ba556c72a555f941a28441d98a18aabb2cec5a183b3166d556ea2e87971c9d555e3ff80b0a8eb51b4414545d80ca171ca2e87c70f92187aa2ed47500ca192c2e385c90dea19e4123879d2a6e555c30f86250d5207fc11292a328ba366c1f2813d1c5a392c71b8de707f200ec81555578dfa1bd42c9876ea8eb019437e94750f8e4ca2a3ac40f0812104c20a80732a8e019432585c70b9619e4123861f0f921b5413682d103fa38b46da8d2b1c9638dc7218dcd041610dc0df9474aaab366c3cb8d969ae735cc6225553881654da6b9c5f7188533de2e38cf5844e189403883328d17172ca8044338dea19e46b9879c824f049c679860319ed049e2fb85fd19e901962198065024e171c6218c450bee554a219c065024e1d141b9835b0dfa192c32985c70cf217cc30f95550c4a104c20795570f2e1b5413682d108ba10cc3db837d18862d046228bab17ea1a2c56f55599be637bc21b8d168867171c6218b41188a2eac6258bf515be1a1c1bf8432aaaf194c22c8c4317ea30641d98e28aaab086c11386fd13131c2492d48b380420292032c1270e8a171c4598065082226249b78624aaa311dc1f2554d93f217dc4fb554b8b9a363a4c9c5c71326540e2fe8a1aa9ef45948014b09826204624cec887103926264598065082253dc09387450b9619e429a806f029a077c4c487971b363954325899d0da209b46fd8db51ae634ac17c817913ed26262e588b300ca104409387450a6a01bc0ef82dd09c605340a3812d29ee1bd433c879d1c9e37dc2e483c30ca6171c1238213161211841368d971312267425383e52a060feca9c902b1bc154e601d80371ab5540e1098e231bae00ec1fa902b81a64882710c5cd16852c26a9a8655098e12fc366846504fa0294040807f1b2e37846bd8d5f1a86034c77040659166049c3a2806500e201cc20983332a050196a7b88b3024e1d142e385c9048e0f0c03285171b2a389c584861f2a8e1894113821b044a1aa46d781ff1bea371c6ee813d0072034c91082f9076240aa584c5171c8e267458486cd1c952c2632586792a95019633c88b32a6a049ca9c954d0a265544aa98ca92a66554c3a3806f00ca17241e1864b0caa19e44ce82d50da21e5c6fb8e291bc2451c10f83071b9236c471082b10b9a0a2c58455539c9e1e5c72a5551a9ee19e44599535024e1d1432a85c70dea187c3639547044e08943ce827d14222cec22780a529f20204aa7c16d1afd5536093954d1c8e551c1138daf1bea0be459d554d8c9619e42f9899d05aa552e36887971c89552652985f714a154e62e483c30e8a171c2e581df0c4a54e47138daf1c8e173460d55398b8e1d1431285132a721e5c4cd8333028a54cc6548e54aa73144c2e387450c4a393c3a38df719520ccc0a295329953171c65485f7194d53de33c88b32a6a049c3a285c70b9653dc96381bb00e201bc0a181df0c4a266c3cb95331c8a144c28b8ca916ca329c2fb9524aa671bf438385c70b921424a84c47507c922ce09387450b8e19e445994f700c63c4c96381bb00e201bc3129503aa061e5c4cd55039c9e439672287471bed266e72a8e4b0e8e37ea459c1270e8a19e4459899b21ca1d142e3861f133a3952872c64b0b8e1b3c36a82d5082a18924cdc8b3024e1d1432585c70cf21e5c4c18e4f133a1b4c13695151336286a4cec9890b8e315c2fb8c4e933717dc50c49938b8e2a1c2fb8a7e9313171c2fe86031899261e37e87090b8e172c0fe83910635260e2e384150c4a01bc113821b0a66252e27b9002916736343cb85ff9b2e0ace71e85891c89049e33c94fd0bfe1e5c15995392a06264ca998679056617fc3cb95392a060dcca9b8127005e252c4cd89830aa6261c4c483b31c59049e0938a110cf219544c9954729fa17fc3cb82b32a721bd437e95032a6e26743b781271166089413e861d143a439410d806f1432253caa2852d141a027c8d78d6d8dfa1c24a8448b393d6286438f837314020b943bc894f0b8e286c28595370ca616f437a86790c4601d42938a1114261cc426589110fe6233c45984e10766283497d8a15255a283c25392bb04da1172093c67929fa17fc3cb95390566540c4c99537133a049c6cd8d6d1675551e2e593038442077a6b6c5c702f205b46b693030c460884a25cdb505f237ea981c64b0b96187436a81df04da36d417c8d169adb172c872861d0d96077c966844f014a02046b682f91acd439632a85c70c464a1ca25822104f9049e37a85ff0f2e0acc37e867929fa54e4a8189932a6e26743b7850b0be6042c5a1871d024e4b042938b3d0996439459b866707664c0a872c5c7168a1cc48ff8373165e1bf438485cb0dea4bec59f81550a76233c45d84e907962ce418e90e52575049e0858b4312ee042437a86fd0ede195403a852d03fe18741108225168e09f4a259545166e)))) (q (q (ReplayFast.packedGroup 6 0xfb403985c90cf21bd403287a52a361e7c2d480f50ca6172c218845d03be50f46c78d9129f236041cc8d99048e247c2e681d910760edaa1ec071287955ce06b80c91a7d55c608c8d5c971f17245c783c50b9219e437a80650f4a2e3c1e180730caa172c22992e183be0a02639c5c70c3e0bdc70b8e010e8e137c6394cf59bea0bdc7064b8f81ea19e437a80650f3e1e9467a92e12ae236546c78b8f2ae2361c17b8d8aaae3192c32a85b11e2650ac0dd87d5059a0e540a189872853064c15c4b8f971e16c4ab88f13285155c65c785b10faa19542e581df0502038c0dd8143130e55c25c7c5c70c3e361c5c78d98aae3171c30f9573171e36642d89570971f171c3a38b8eaae737e426f951916d54b8667a80f50cf21bd4032879f0b8e172c3e486c905aa0b5c16881fd25c255c60dd81432005558617b82f91b4951a617b8dbca5c3172c6c38d951b1e36643a381df1b16361c6c082f52ac1438e07081ba99eb19e432a806504f603d437a879f0f4a172c0ef806b00de165c0dd8d871b164b8417b8b3a8a3316b4a8640f58b8e33d407a44979c12162470640f58cf2195403286f50f4a1e7cab9864b0b8e172ca34958501ea438c7ef93f72ae21b4c06f807f0533113c05240f58cf2195403286f50f4a1e7cab9829928d2360cac486790caa019437a87a50f3e55cc14c8d99040e00e4ac2802f28d21f24354864b048e1b4c6c9822304d20b5c1ff8d812b2206fc6c785cd03aa20cc41e8835107220fc479887d102207ac30885d91b22125c87a8431077603d497044978086363c6c58d652b0e01d42038d951886146428b87e9092e0eeaac3c12d029a4b840ba82fb02250a66ac286790dea01943cf86550f4a55cca34864b0b8e172cac3958d0da6088c13482d721c60a64abe554d8b8e55344fe55918b9255d2ac7c20d040e3672a03d40703b149961ff83fb1c490a663dd87c90dfa1c1c38485c70b92562c5b9833321ea05340a2855306420a641f29264ab1b1954ac4558b82f605b46b855878cf2195403286f50f4a1e7cab994692b0e5626366868b04f5561e0328e170cf21bd43cf86550f4a55cca3487c90c961b4c111817b142e45d4aaa55858cf2019432a868b0501560e21b9290ab0317241e2557baaf61fa2abfc0cd01aa348aa02c80d280955f650c8a1f0b8e17dc50d557b901a044aabcc5c71b1636646878d931b1e05fc21b8a332aef28bc2fb8a2caae705242d881bb01ce038413f54698cf21bd403287a50caa51a4345827b0502088cab9557588a60f12ab9c5c916e60ccc0a6814514ee3b3e22983be94ef29dc38386fd0a123b3c70b8e051aae380470684e709be32a66548cac9d9f05eca918e2b1c8e4fc47674a778e0e1bf42848d8b1b2236046a692e11b2a139c17d8b6494bb548c16e9457149e297453b850f1c8d21e60bd81791a351ef68bb88c30fba00e406a81370f7a548c1ff817b1ba61abc91047bd826e035471a87bd07e221e43f555718c96171c2e581fd060a4e52ab7c01b00b20292aaace410b12391aa34c6790dea01943cf87a50b8e1724a3483eb0b2e553e2c087d48fbb36f43ee8dcaaa6300e401a8d32aa1701fc06054698cf21bd4032879f0f4a165c2c187d4a8af230c2c48e0d0fba391a9ffcfe911860ffc1fe8e46a51f1abca855177a2ee378c1018dcaa2ef08441038db68f7b1ef470b4b99880e54c2461ce091c821f760bd95228f7b05ec1b840f5829a101c29a406580ca03d42ce80f500ca1bd433c85930f3910ce6c7816d1ae903d6aaa843300ca161c1b986fd0dea19e43de879d2676154494787450ed603d46cd41cd8d964c8a07ace4b026e17241e2868b048e03d40e68da91a22137c29080cd118605e492e93ff10d5173e0b683ab81e621aa0e6cb9901eb073434585c9078a43d471684df01ea305c5d28a1102aa359a0e6c64b0b8e01b4a9a953b264503d609b83f909be1484aae80f517de262c60d88c7039e073408283ab24061f740618077014903d626f8a5112aa27c45138a4d0b9e073c07a4b998b920f14a2b85c9078a2e64528895513e2289c52681cf0cce38b407ac41d026e0fe4290886b118e03cc07a92030a7e033406a9176a51f1ef4aaa8d9b08662dcc67b867900ca1ef42e486f526760f14345864b0b8e172caa7928f134a1b441f2833304da0b44096814503fa51a45cc85c72ade515c6d78e27121a173453e556f8b8e294c52885f714ad51a67238db31ac238ac6948dcb07f2137c1009468aa9f10ccab38cf700ca1ef437a933b2a9e55b6a918e54aa9f05e4aa790f51a55559e035806906651ef621980650b8e17243e387bd16e60f9ca01c56907c92dce038807306651ef621995550f2e01943e387c90f7a1bf438385a116e6142408a95671b2d2dce6cb8e450646171cab38e3309ce2dcc5328a6114be29a4394940324312dce67b8e452ace139ca89826d1c9e2dccab5ce3d2ad31abc6f0556799ee559ca918e4eaacf5594a89802f0102357c01f80f9235d55960b68d7a9393034c4e4555b8bfa3132aaac0650b4a19e437a955b00c910ce21980650dea19e4aaa955b8b321e72789c0611e25555621985a500c9543e0c38183063551762fa8c5e98e7171c6658c71998217d46624c6f98e631c42fb8c6e9327046493e851a886710cc4c98dfa972717d462c49938f2e37da219c0650cf2) (q (ReplayFast.packedGroup 6 0xdc61fc920281eb01f405840658cf201944a2802101ea19542e587dd014a01ac071958481eb2514077849b0cf21bd4032879f01ea1f143e387450f4a1e0c28c83710eca1d9c34588769adb139c6b048778caa0a04229844f10ee55840d585c72b2a54449f9849690ef06ac6e395952afa4fcc0858da5092e173465b437181f2008432a95870dfa1c242e385cb048e1f74229844f29ee09ec6f68d6d06e21d8c43b8dc782f63804706849729fd21de6f694f913e90dc66f6824706e205ec4d188771bf135b67ef829d0635146601086fd0caa172c37a851904f6459434581df2a8e01cc03787711ada14b228cd58b0fba114c28c89ea928b19e403286f50f4a1e7c07a87c50936371c2a989450caa561c3ee801f013e46ba4a2c6552b0e192c13d828101c6114c04f91af00be0174020805b2a2e0b7c4a2838902d52516071958b0a3225126e3c5c9078a126c33c86f500ca1e7c07a87c50f8e1954ac386fd2a8a371cac7868b0fba1dc49df958b173256346f882f71c09563e32a958705024efcac5958d2b2a4a7cabe8a1907662832abece0105f636a2aa2c6552b0e171c3b295470fba09ec6f693bf250e562c20989ed13f627d44f8954513ed371e37e85cb0dea371c34581df22ca1dc4039806f129614b2a3ac087235d371e32a85c70b96091c13d828101c6029487a807f1b8e3f7c14e957d035637b418581a89b8f038c052807f21ea192c32a958f2b1637b43b3822305be0ae418395951b8e12f4a3a4dc78b8e11946e385d9143556569f88e16ab1f038c87a957cab1b268c4f689f113ee0ecc715557dab1627aaab0c9a32aaa27d2a88d51114e1371e6b48d511a66371c27380c71dc155366bc85891aed4efeab793bea9a31334a685517807a016415c82dea9f3125c43b88759be616246fa451984d21954ac387070e1237b43b2851900820c2c43a4dedaac2368417d8dec8a3309a432a9587048e1c2438394750a32017c8d78125020551d6ab081ab0e8a0dc417d8d671b4203cc3b393f28f7b031c69f449b8cf21bd4032879f01ea1f143e3849b0caa561ca8b449b8cf21bd403286550f4a17243de8281093655d46c7449b8f7a360403286790dea1e7c32a958701ea1f1c3e2827b0502038c24d8d990b9a362c17d8b42a8af0bd45a1449b9b02362c3a285c70eca4a1c3b191ff044a44f46c383ed082636546c882f50416364c0a0803b065a2d1c5a088670936480a3dec7bd280f551c6cc47bd8f7a09a46c280651b1619e437a879f01ea1f143d285cb0d16361c0ef807305ee14645a393ff8d5e364a9b7c0ef022d1ef603286790caa1ef2970c4df253d4b4e09d8d94997b17f465e529585ee04e40865265825e4926078811699eb04949694c7f8dfa1c240c8818b064129762e38c512ab6313a461c5f518fd21deab0887701de25dc8d74875820646ba41dd2651c560fdc7204833ab1e4a546d9457d85f64fe21b8ce171b4a38046de8e092b1e499409b85cd007206fc06a924883b31b2430f4107a406204408740f580ca091c3c180f5020e07642be88c314ba20cc09e883b2afa378c06982f706e221d4639c82b036129dea3a81b094bb0194ac548c380ca15f4083958b00ca03d4461826903b220cca7c82d52a464dbc70b48c38cf201943eec65505021ef6abc827e8afb019432a867925c215f4140821d04fd15f633c865500ca4b847ef81ff00de01ac02e85c90dea1e94a0383c303b2041c0d580f52b0e1e7c37e864b0e0e171c1238783010243d48d784310aaa113c07c85350afa087436988c30fba4ffca2b80d5007204dc3f688ad093a11941f285090f7a297467a817b18e637b22bec6550b8e172413d82d50faa29dc1f3857d07c94b8633c86f500ca1e9432a870925c2006c00e80592b1a43d42a9816b033e0d42970c67900ca19542e5891f2a9a038c970554d8cf2019407a891f0b921bd43d294070786076408381ab0caa561c3c18075025a563404090f5235e155407c814f05ba138caa690f5089e05ec6f68e171c02355c704821307f600dc06a9593a8621f7aac6c67900ca19542e592e0ab1305f46948d251a1210041099588ab0f00c40178280a80f076408380f50cf21bd403287a50caa172c3c1805f00ce01b403983ed2b0e247ca0392e12a9b091c1348081235e03bcac688771bf2368417d954c90ef04dcab0887706e1563670b8ded2ac25532a03c91f048e05ec70b8ded042604f443c8269010243d46d291af08a6113cab080f91c0238246ab85cd01aa00dca0355898e8e00d4063916c923f195448f558780ca041cac5807303b203d441994f980ca0764abe85cb1c2e077c9b7cdb305ea27aa8ecc0cd171f01ec04b491f8b96561241dd57d1c2d20ceabe8df883b319e437a80650f3e19542e3861f0d92551c13d41078b8e20ec9b791d901ea19e437a80650f3e2e3c3d285a926de195441d95790502038c9638d87027253e46c085c92a36363c1238d99123e1734aa681d916d60b7429a8833020e138c0a3881702323532abcc5cb1e4d4dbe33c86f500ca1e945c7879f0b5220ec32a85cb04f64dbc0ef483b8b9219e437a80650f4a2e3ca8d80f50f3e19542e58073107655e4ac2c1df04f555e6208841500e601b42d485cb287a3664ac293f72af156166c58d870caa0a046c090f505ea35940ba954c90772e3c2088407082a) (ReplayFast.packedGroup 6 0x375404c807b00f23da477680f9020203fc797870d0bc6415c27c905307e2415406f8075029a411c9dfc2f9277d178e0778055020e0fb408780291506586482a905308ee178c1f254658052519482b84df2c0d523e01b948f1e5d5196049940b28ca400227ec4fd0a61519620a8dd31baa55f4797814728c955f602a80ef025e55f43a296218ed2411c17c810d102621a4194557d825e03bcabe810d05f2583c823557dac42202a084c5ab029614d2049d40b1ba6375404981092c523a2c0b98f6920b203e408080ff1e5e55f4b1690570b56052c3a98534ac5b55f401484df2c570f0c82856298042007407080a52b8a415c26f90512bcf114c82c55c5882a5842084c10900aa03bc01080291ba637547d6816d02f23da4745905901f2040407f8ee91e5e00dcabe828320ae1d4c76790511e6241541fb9203105e207458484e305ba3d962c381b69e6303942278f6512710a0e26f95db08a64142049d40b20020084af396171e5e024c7d6816d02f23da47459059020203fc14190571dd257141fe83f920aa41442248f30ab8b04bca3ec03728c70154b115155903a045a774c0c301aa43d422790548507374c6ea8753025e03bc141936f029a2064823880d05f20442141c12f2b7614d406185872b89024eaf396171e5e502c8008dd31baa3ba47b4810101fe416404995bb0506415c3a99628850703a482a80c3025e00dc02a80ef07fa480c408811105f2411ca31905c8127502caf396171e5e45547459059025e00dc800805501de052c0a49057208e0be40888811102620e4434809327f240a4b0c9053062a1d14194409380aa00a4049920306e20ff4828928b20a909e613c864905054556097900100aa03bc010801d2b0e038489a814b029224e41239057208e0be4088880b1022205c41c93f9205245542f2941d20a53ba6b0b8f2f025e0154010801d02e63a2c82c958701c244d4052844f2bfe052c0a48247086241548289057208e3ba417c947d102220e444381d300260ed2b0bc01d01f23da40b681731f5a3a2c0a19586abcf01b41f6840908261054207905320aa415c828813b2afa3cbc07c962b2bce3da2abec41520ae04ec204905307da03bcb0b957cac57015401080f91ed205cc745818b014a3bb421880cb2b5558a62d58534ac4f13f4afa548f805200ec01c9053205204a420485e507cd047608e8074a8cb523c27b8530875b01e40bc804f24ba203404c83ad28c958960a580e92b75588e3ef9621902e4dbab0fc4e302315876034958701d23a2c21b9054ac37034482a561981de202cb0bc817283558562279058abe3516c1e8557d825e00dc02a80210826103c82a905128d655f4745405580aa411c10595f120013b9e77380f4933b137c1cc941d133a0ee2b09c3d1112e208408c56118296561aa4ec02703fa0baca4e55ef84c6115c052545f8bc207f434c86268ebf1d9482e4049809206ca186c5450ab501566ea8dd32be240041009029061a0bac010802700320074014820d20b601542f2960525ae1c343af831480ab57c4800820d20b657bc797805500a207fc077905328be0cc43b4905709ce1fbc26f960d20a1517eaf89001041a416ca2f960f829a56faa2fd05320ae03bcaf78f2f00a2139c08c881911062034af89001041a416cb06905107320154028947d09be517ab06c0292b3d582e2298e8b2c1305ccae85607ab3e4142b02c40907cd580e2a2855eac0314c43b3905cabff05ccafd8e8aabfb3a2c82c95fb81c257e622980a4abef57ac74555f5829a1da420a8530abe751b440555f183fe502aaf7c1ff2bde411c18590290402502c80055ef840a082c8149165200157b600e80190816493aaf5c4312bd3038405255e782da3eb2af2c761290d458608691610361578e0709134abc340a41859046abbf10c421b95dd814a3a2aaedc4df2bb30efc82855d78736100c1df55d5889612faae9c0d1086e0262ae8c07b0131573e1f883cca4ef04c493b8118ab9b089c03a55cb8266084cae4c11706564926434881e928b04bc4a29248ab8f01e406280b291f306c447c832aa5631efc95855c59f5a06dc41488172491570e03f80d901490c2618482ff0e195706110913cab7f089c19955bd810224e2a12c03b284956ee00c801d00e9005e00b801b00e9501692e9404822751e408955b980d201b429a55b7806e4dd2adac037025e1f7c40b93f5023156ce20880e9097d56c61ce83bea00b104423a9004ab5f002404c55ad8e6e1cd41f355ab80760e64997513f882616b489f55a9844e1892ad3c69d0bd9518609b9460ab4b020c042865aab4710440a395a189ee14b2acfc40f0785567614980b083bb08540ee559b88ce02caaccc28d01612a0e09d83fd020d282650489f706c22a0aacbc3990bb20f3aacac079086e026aa9dc6752a75563e06c9134ab0f00bc0708074ab0b11cc23e865a854f10442d984c685370a6c153865aaafb0fb4036888128b210c4052425b81e60be4086425384a618c412d55618fd655164348326aa2f00e41fa85d90fd6544642381eaa9ff01b403583c30056077aa7cc135006e10049e553f3826203dc93b8116a77f082c193512b89020f8a7efc06d2255371e10081bf03ad25169e8810e913b131425f867308c121de044829b01811e0e2018481267d1466075889c89370a7c0fe80230181))) (q (ReplayFast.packedGroup 6 0x22ce82c8401251600dc02a80ef0052414c20195d70506112474588b320a94a2e01b805501de00a427184e720a6100c1f1912b08ca11d43f6810720aa22b428695db08621272939c0212bfa4dbc829840310423cbc01b809320b62a0c82b840100a60154077802924e6411c0a495bb0186036c3f481071dda49749455273a0a6100c200805501de00a43a3851d2bb649cc82a941d88924162939c0371165147608792730a394dbe4108f2f006e024c82d8a8320ae1004029805501de0084014936f283a206440b880d021e4164afc8e8b28d6415420584492bb551f60109060a81715142ac536f88020154077802900da030c07080db284a041c7458eed0ff24a2eaed80791dd310c404c48219e5e00dc049905b1506415c200805300aa03bc410905309ce4a2c8288ee901864c22945ca8320ae024c82d8401281640042e6899c9dd300a4774905508164a2c82c506188960292774c0211dd2401674595f920b13ba6049905b1506415c01b840100a6015407788b3a0c251aa410cf2f0042208403684050806415482895df1166178e06a85e31f5922ce541905709be00dc049905b0802014c02a802707771fa444188b30775178e06585e290433cbc01b809320b62a0c82b840100a640142718ee910423eb2774c055004200a40b681792afa3da4745905920aa3ba414185890bd1208680284e31e5e00dc049905b1506415c200805300aa03bc010801d0032046440e88212406232406180750292411c3a3851d09be414482c95ff2b8940167979005005200dc049905b1506415c200805300aa2074901912b87c611d4895905501963bb2802cf2f00a64dba541c09320b6401482a83ff291e3eb406a8a8320a6101c0298055005213cc1f1846528fa3cbc07c8f6909023bb401a9487a6e6279aa3ec0d528f9518e01b947ea00b2a0c8029052a2930efc218844b207e3a2a802c02920092a0e029809320b6015454190550822452479781472b76030ca12882d2b6a568a8a4c021291e3eb454190552afa1044029809320b60154077801d0032009c6e98dd528c6030c06680c700ea3a2c08b8eed029a207c40c9047108e203408682f9200245240ed82632b0a542c14295e5055a521aaf2c41108a2130425f85b30da1518e049905b07ea00ec0299462aafb05e474590590533039414c5487a05217640f64f65a0ba1d643a794869507523c7d68a83028e55f47974a838076024c82d83f500aa014ca478fad01aa1fa44418021004e3d94add840d20a20e64aef8a82aafb00ec02a809320b60fd402980d52c453d9602a809320b6014ca478fad01aa5094416806d1eca55f2aecc16d036556d62c3948f1f5a014cb0b81b8aafb55f479781290a5955f6049905b07ea523c7d680d500aa03bcada548f80a6024c82d80552afa4154a32948f20a557160c48f68a91f06240c98f691dda032c03e8467284a200c0595465880e052c279859f0a5913e607c8f6900aa13e40c58eed01961d5ea12880313cd014e049905b004e04b40298137025e04ec09c8fad1e5e415c82380f91ed21d5c745817300f6523c82884fd20a60e64a3290552afb1044b1244fd9ba6375420384fb09fa5794298548f9ba63754206875589fa521c3b081290a6113f63aa84fca8cb10dcae987f9110a2a0a3abc12f1e5e04e4823813b20ae04dc7d68053025a024c82d8021003a009cac38407081a1044829905120aa0e6427c95eb0eae223c4418a83876e22ce2e681df20011d5eacb830b205113e623381a31dd9024e00e84f9012604dc09d8fad2b8a415a049c4f9291e024ca05900100aa007400c87571166415c20a95c51f5a2a0c03a85310186036407284e31dda4154a2c811b1e5e03e427d8f6920a601f41f893732b35516640b88290366161c29a4a83828e0534797904705f203bcaf9810c91671d5c27c809300aa03bc0149483021e202c408883f110e22cc21895e720a20fe4a2c83b520a6004c20483150c4a40a42eb81ea9167024ca4784f90052520c459805501de030c0728a8320a91d5e27c809328164004014875728ca415ca41c4df20a241642078ecea8cb1d1402a80ef2c411d7e17c832c8eaf502c049875f2002411c17c89f089f313e4a32875720b95196049948f1d16519427c948320ae04ecb0380ef021e204402a80292bb255f40838a8306e20fcc82a905120a60f8c31484a7077d581e02a80ef07da104cb0d8106abb3138c7459465012603bc27c948320ae04ec087880b102e5764add811f02323cbaaecc0ef0276043c408948f00aa00a40618a8306e241548288629096e0efaa41c0ef005210543ae83c320a2520c797812f021e202c40b812f26dd520e20a948f00aa03bc00e8019028e01d40619483020e0fbc1889052a90703e47b4807b0032105400e814700ea014c09b81391f5a411cb12961d01b657d482a8eed09c613ec8298399290513e66e98dd509f204bc09d81391e5e415c8239627290d13e674584f92afb03340628fad0bc7064c77644f99d16519404980ef291e502c80080550052041c1f685e3086213e41fc95d889f3502c80080931d1651942f18431291e03bc02a810707da043c40588170052415caec83ed0052374c6ea83ef20a613e4a43936f1e5d204e21883ed075e57622f1d48f01de015408383ed021e204c43488110ff6007400c80291ba6) (q (ReplayFast.packedGroup 6 0x1fec41c93f91b8e091c409960907f23a2c82880fd8896029a07dc1b51e5e03ec07e8dd31baa1d4c18844f9803201cc01484f907de58aa27cc5b9036a3cbc07c8f69003200843aa9029042a086c82d8e2102da05cc7d690591d163cc427c90549c4306d47978055007616e400c8755205208548008219208e03e47b4825b1022523c9014a83836a3cbc07c8f6902e62a0c74547558eaa3bb40da81a31e5d1d560da8f2f286206d479780f91ed201f401d85b900aa1fb4401959d034a413a2dcc1b51e5e006403780731ba6375409d813920ae1d5482341b5825e06d400c807309c601bc2dc90570a6238843a7905c9c433b3c82381b509c60064039806f0b72415c298874500aa03bc710822120020be4a09c32928da2182945c8d70c19388682d8ecf00324a2c10a9001208e0064039802905f20f0c7109050a5173b3c08a928b01fe0c72945c11525161bdc37c8102a51706d476784e3003201cc03785b920ae14c43b6859d0a593c2617581029d9f06d4271801900e601bc2dc960120ad178e1f195a707cd040608094128b7306d42718037003201cc02a80ef0052139c82983e30bc611d482a83fd28fd0dc603c8ece836b0dc40da8fad1e1216e482e5149803201cc01484df2bb650748284f0980323ba60378f089d9f031404c4371a0aa04bc1b8426384c6196a009c01303a920861cc95ce86e300dc02a802906e220840658eed036a064c7d64a83803201ac0108dd31baa44d4af7905886e320740778118836b00dc02a80ef005204c40da905501aa014c98441b5836a3da407f8101026200dc00c807301de0084014957d1612206440e925d101a043c1b88a8320a20efc218844b1d16033404c8079033a3bb2541c01900de01ac039805509be415c82c85a7285e12fc29a844f0c3a3a2c82d80cd0c2f0fec901437182620084abe881d006e0064037807300aa00a46e98dd508ca11ec77680c72292480c82883f907f6415c82d875328b106d6098803701de2c2440e881710520dc47768a831d9e415430b847b019a3a2c0988ee9036949be0df81e6a26711440524ee98b0e006403580732c2a12fa30bcecf20aa00dc09880ef1612207454183711dda206492e801900e6015401492770b0e3ba4828920307de0fec829905b08ee0f9430b942e9dd3161c00c806b00e611ec25f8431089657447454ecf806e04c40778b09103a2a0c40c925d003201cc02a802901aa416477090511d9e3a2c77483be9dc30fdc9014a83803201ac02a8021005205bc7459059014a113c82a80d510410dc60778b09103a04c401b801900d601540108029018e0dc40b78e8b20b2029422790551043014c9014371818e3b8423280ef16122074402881924ba04c401b801900d601cc02a802924ee161c410905307c613cc82b858906e241548289059089212fa410c58700fa01ac039811d20aa12fc21880992c2a3a2a1ddc46507c5047e2038074823b01f4acd405387da014a049c0d50262518a029c3f72c55006602a80ef0042007400c809320b6014c54190570802208407c8f692b6a04740a1811f20aa03a4af6807520a2101426f9053007656ac083843102e6577208fc821023a050c5419057023e137c82883bb007600d48298eed0806036cadd43bb8042208407c8f69023a2a0c82b811f09be414482c95ff2b6a024c82d840100a6015401487e924ba0eec03680e12bb63a2c774c4312ba10eee010882101f23da408e8a8320ae047c26f905120b2014c049905b08020154ada87df0ffe050c00e801900ea57e42018e8b20a601ecacd928a823f0474ada882101f23da4049905b1506415c200805300aa0084013811f2c2e05cc0368e8b20b257a40c595f908623bb482880350775047e410811d028656d4049905b1506415c200805300aa03bc010801d0032041c087803b006a0004003881120a63bb43fd888701b601d420190512ba657dc1da411dab6a208407c8f690126416c54190570802014c02a80ef1f5a05b408e90550b12047c82884df10d6041c3a380392bc1047e07c8f6902da100402a80ef023e041c01d803520a63bb42828782823f162407c8f6902da015408f840320a65094937411fa0b2162407c8f6902da100402a80292bb60a0c2188e8b00f602643fc87fd284a22c4829849d08ca44ca08ec82101f23da47d6816d2b6a024c82d8a8320ae1004029805501de00a408e8e8b00f651f4205811f0fd2041c92e8ee92bb5047e00e8019005200ec01a90531dda11dc06f83e3023e01d2a3ed5b50126416c54190570802014c02a80ef20a2137c4aa8106823b208407c8f691f5a05b4ada809320b62a0c82b840100a60154077801d00320394a3e905109be041c01d9053080a0472a3ec0e528f956d6410948f83463bb4a18c0c726df063c7d6528b83163bb2939c4df20a2416420195d705061124b0d8e8aa257101423b83e2916714142f148218126416c54190570802014c02a80ef00523cbc01b88211166414426f810726de138c27390530bc744ac20285e320a922ce4108f2f0126416c54190570802014c077928b24e63eb4459936f821e50c440548b38802523c945803726de22caa47d28b006e0154077840b20aa0354984536fa0b2100402a80292bb60a0c21884491d164154066858928d65094901888d0ff222b446380990946147c00685fd07a1) (ReplayFast.packedGroup 6 0x1cbc656463f883a18fc47f922711a244b299ad1ab099e4cd449d55eba38e14f2af3c0810151579633a86d4a93f1a7c158949f0bd9578611d81f50391577e33287170ba557760fc81c8abb71c4438b8cceabb3089c31455cf84560952ae2c6670b7e0744115836911ee212c12c52238d3e50840fd85f3244556ee34c823305a219d4158916504f5441611b9104a98308cc33a865aa4db10241f14f278cf653b4793827e810702a404194c0a43b19e411b921c897312e49364cbd8c0632f2adbc1312b6d29ee01b8a7aa76f1e049db43ad826e0eb228ec13b0a3956ae1f795aaa82704cca095517840e545a48fc643123d51ee09c947aa5b31e0496c52dd80864b72452c661114944de20e91369e77100479d535f8e324d7a93bc0f724ed52768e6949c933b0fcc4ce45e38e4e178a049c0f70125566603e9598ab6b04c4aec548b827a522aa54c68d29513ea63198fa8a4671c7491952cd8c864b326e3c03f1b8d096e09c825a823b032c08e559b8196566aacbc3fb2b2d517e10d945ea83704d4a0d5595819656522bec2010af9126e06e849a934b19d44d2503f818a40faa38c20728e152261059488a85b089ca165041881e41029f7c35d27dd4f9e1b593e68a531cd429453218e524c82a0ec0e32839418620490608b73109c2dc55a38b36568aad9c40f077d563e2da95b29e27190c78955358c8654d2a4dc65d29351f7632187dca3b305bc8ec492d8d1224b29efc37327bd3b1610e93f69587032c762483181ae20c2478c65f1585177639685dc91c704bc08d429d842e0a7234ac69511e1214e11188e285930324164955710a52d963e38b64aa1701fcac7487781ba21da023c035008d4cfe06c950a8807100c99f5169880645a2ad6c6a5017e0ae2ad3c387220955f61689396a91f489c49a8788a907055429e547d870e4ac2a36c7c529b9518e916833ea8b3130c8ca5431882a14d2907d0e703f6483a469c22311a5507610e826905c150561fe80d70fbd504607280aaa7f3101423a83e88bdf1cfc2f7536f80e601b416f5365806e04d43f6527380e601b416c869905c1493e10385cd03ab06fc0ea51a188ce032c3fc87f510fe1ffc1e6800d016941862f283e49e7b1a942414f3b84263ce60a087ec9e6f19d43694885910a1fb400383b49e63038c4074f2f9e5e3cdc1fc8f3d07ee3cec8308f311e5e3cdc1fc8f3d07de3ce427982dca29303a40dd500581ca113c87a4f319e5e3cdc1fd8f4107f23cc479e4f2f9e5e3ce41f88f3b07e63cf48309004a0c71904328827aa0c316cc7a1505790b220ba802cf2f1e720fd47a083f11e760fcc79e83ed200a3cfc7a1913f0ec64d9282ac0e9258d40167978f3907e2401479d505381be030207ec0e501f914661128518a0a30234045865aa08f10c4aeb502981d2131a802c4491e7d3d9607290609e631d8c7a14f2f87da4102776c39b1a393b3e23d8e2181be12fa6eac697084219cc32d4dc78286493a653c41b08712dc68d086b496cb1c8c99d42b7880a0f92157c2b70ca20aba4a2c9430f5913e627c8458917b24c447385d491671be418d481386be0cea407c08122691ff632f94968bc71c3c9a145b9813e13f611c808e89f319ec89a845a87771a4c2f54283831215320f9d0eb25c506d61e585f7117903ee078894480ab04bca084053a406231c28f40199ba6375400c807300de06d479780fb09c6014c82b8f650a61014e07d84e30b7206d479780f91ed2006403980550052014c0f991492bb6143482a843120b20a0c74580d12c121fe43fe87ed116200ec24e83bb20a5014e1f9805320a507ce2dc81b51e5e015407781f320a600ec27c948f020d13e60da8f2f01f23da40b6936e83e703ec01484f9003201cc27183e703e60064039802901f6138c1f387410bc513e6014801900e603ec27183e70bae16e402a80ef0436088411390292002411c0df82f920c6044207dc5b9036a3cbc00c805501de00a427c905300a613f482d821b0442089c8149001208e00e417c80fb022222cc40840fb803213f482d821b205200e427c905301f6415c02985b9036a3cbc07c8f6900e6015401492732906576c3f48e8b08624974b0444fd89f2414c02985b9036a3cbc07c8f69003201cc02a80ef005213f482b881320a22d94407821f042a411c81487470072147493995db0fd210c482c925d2c15203e409905116ca13f482b84f920a6014c2dc81b51e5e03e47b4801900e60154014900116e249ccaed843120b2114c74596090ff2203c3f6825b0072411c10c902896e3204c8288b6509fa415c27c905300a616e40da8f2f003201540778029021e14744088747208e08648148039116722cc9014b65836a3cbc07c8f69003201ac01081732009204e0da8f2f025213f482b84df0032204c6568747208e087c80085cd194d2a0e3a382f916e9204e014801900e613e482983e307ce1a7427e90570be6014c2dc80ef0e8a56b428e85ed150608648008b650eab0be482344fd8be613e482981b51e5e00640378073005213f427d90470a620f8c1f395ad0d3a17b4876821520a240042e682f916e1014e0da8f2f003201bc039802900a641543aa905b08020fec82b905109f650523aac029036a3cbc0299055009e16e407c8f69003201ac02a80ef0042086c11082272052400482382f901f6415c8a481111022))))) (q (q (q (ReplayFast.packedGroup 6 0x48c62fb9311293248c2b9ac5f72e6944a620d9128994f121c653573b91b6162ab9cc683091a1ac2b9bd227067d5cd69939230ae672d1c56282bd153140be078902eae6308bc19c51f78cc247daa14c195285153d633a869929e95cbe24686b4ae5b125433086b4ae571a04358563f8d1a58fab94c77f0b8e1a7c8a154c5890e5312b93d05703614e1634b9384932704d44c94491892211a2409c15510255c962df86672e471de4347822f11fd5c863bc822d0cc623faa61c711298531ae246849518d52d3e24a8b4eae1f1decb87530fa61e46527d4cfa92e25581e1199606953b5c8454e835f13c15c861ae836313f55c7e5108155187d5c76289858a856308cc34c82d105615c6e9b38110ae3317f44965717902e2c22b8ac48d0b152d763468b5cae271a348ca57118d1e5c42135c25d04d6196ab88c68d160122e62df83b311715c3e3529392ae1b1e041ab87091ba9237e30188deae171a4c9a35709ac4617c2b82c6412e095c1e32f8784ae0b50ec230840b09895c0e01f803d035118e64978929122247a431c5701a31a4b8a0fbc23b03ed4d5e9ab891aadff104c25f56fd8ef208b4b1fc41b2c7d4c463899310adf71c9c8fd56f992125bde26191aaadeb1a048d556f3a0a205aab60c7770f4e24f4b60893aade3285c0858b40ac8f0d8c11686632c8d440e881897eaddf171c30f8e54909b197415e93a7109a0952b46c7412d1957a604095e8addb4b5c28456c38cee5b0ab75c6930e824d1a7d2c37f0d1e08bc7d247bb8f764a32268c4d127b9137634787a685e3180c32e87270e2624fc49e84dd11ce23942e982f10e955ba6488935f919e14e226ec6030b7e1c9c3ba8713127e24f447388e509ba244297fc3b323a64bfc9af56e78d22106c47b56e591a259ee20f967aadc7497c08d56e18ca209fa235c48508d55b7e34687a6adbb17dc9d345df8d0e177ab6dc637067d5b661bf93ccadaf43f4a7881fcadab24cc9bb56d3845e0cfa679c60319e55b461b38788a68f1cac28784cb11762394274934722e1523e1b0948ead9f45cc9c74b5b8cba23fa24dc21709352d4e5ad8b52a05b0ba48164b5b971612245ad56cd94560ecc53856cb8152579c12191aca40f1e8490387a4acc346ec8ad521b92fe486cb3056c9871e56eab63c0e128815b160b293c2ad87154c3d256c1922246fc31c55fd8d2e129c36946ef8eea1bba033c677070a0b9c212968302ca154c12182410a9a15e437f84d709b2019cafe56bfa96a0dd257cc68f15f129e653c935514e152d63bf869922853ea626192548ddf3ea43778911244e24f4a5a4fa98c763ea2b5ec0410f0219cc34c93d5047a07d40ae969723e12be63468af8a91f523c48951f38d3247cab5dd0ab09be426ab5cc079018a026aa60c69929815ade206853482d3085c16c416782d2059c8d756b58efa1a8c8a156b39fe605e475e56b1a5e64ab22a0c1550a814a3639e83932519527e880949ead1f5a3c1ac489d869a196a033c067006600bc030889d27c95abe20583c6ad5b0dcc88256ab8f6a06a2b54d0512ca939ae0bf8e6aaca756e4963511f891a447c9565315a8621054b29438b87164c52b53c69b0bd54e4e33c806527255a9620683c6a25344a465356a3890e232c8ad5233899a48ca992cb7326495a8602c802cad3f070413e569d913e10e2b4dc5c10d12107c47f56998252135408156978dfa0b9c1c291ad02c249a40ae91aead2b1d0c96c5693828a4842b48d5a501515a3e11b837aac8f591c19f568d8d3a17aab26c7190ee6132cb26549f8c761bac19c41f783ee527a1aac37b06a95a2e2e683b6ad130ffc3f6568782e63a02b42c3b3194d5a0e0b291acad0308f41c48354acff1cd42f547018df21c043b8567d90b22072b3dc69111fd59e60aa963a89bb1d2426e949aacef010402185f0aceb196413e484583ce211440e567380e607f2b38c15127a959be0e081fcacdb498c0d9566b846e569ab26c5c12c99578617495e0acd312246535667871e4ec2b32c8ed125923f647493c09173138445c88fcacc748b419e51718e2645c2b13c7132c4d4dee265937aacc30ecca4d565f803205b40bc8f691d165976040816aacb70f0c22d563782aa58dab2cc74103f60c72b2bc5a108b145c63959170acab04040b5565380de18a2b28c6830c0619741d9848911bf526c46f86b0ac9f518cb1b4f7582da3dd2b26c73112210d062668685045e1de433096372c861b8c3758779119e235448892270c760d02b25c40d077d590e20e9642ac93191c32c828098fb198432e8c7cac8f1bac47f5645812a19bc12b5643a30a58dab20cea302f23f2ab1fc66f11fd58f611182d8885f05fc7e5439d873a10bab1dc4cd2c73107c29f51f78d0647da22ac44508aa196ab1bc4cd2c6b107429f5633ab4a0292b18c7ff282958be1b991ecac5b038c055562b8c82193c22c50fd870643f2b14c05711621272b13c72b0a1e1d32b12cfb502da3dba945c3ff2515588e02183df0059588610c81fcac3b039440755f383ba0ac415c821d2be5586e0fd9480ac33089417053b18e824ec267ec5fd19f9585e34f81f7039252bc2f65615811a020422f560b899a14fab03c27f2b864e52b00c0eb05c157fe385834b0a9957f6934802cabef116c22f8033237957ce06e82e0abdf41d426f9064abdb0b448c9512d8e4e) (q (ReplayFast.packedGroup 6 0x5a548d684d302c2135401681f902a246ec8d98a1b183a042c5a251b3a3664862bfccadd057a2aba8d9c72d127e24ec47691bf2366306c9c78c36a3770e1417385750e8649a496784352d2e5fc4bfa87232d2a4f748d6815109a6058426a802d03f2315c343872d237630ec9c78c1eadcb08ac33496e4afef15fc6064af98e465d7c3388677031213bc3a1876b0c46104c2bf97f30eea2be450b8c3516822ac46038adf17ea310c20f95c4afeb0decb6b57f39fe643742c490d6adaf10d43a182e7070a49a48bf812b21e6460c9db96d70dee1d8428457f18b025fb461257ef82162d32bf6c5812fd72d340858a22ad1f4f0cbd781fc86a75a3c1a957e9805607e41f256d782ba058421a92cf070a45fc10c834d0482588cb6b57e78ec23fbabf2c37b21f94c1e1fd9306afc715d42b5855aa9b31c9c389978d269a5362889d02d22255f862679358ae77186c30e8074a5fb5cec8df87e125ce1b7c97e57df80be016c296520b8d2e010c01e842124155f7620d94a8afb73adc0b98f8eafb31a34bb353058e464c12bebc41f266949b634f81fb24da4e4abeac6132cfd5f4e1b697b488d719d416892370daa02b423555c180625702918c729246126e639194c6936f26e44db802cafa34c2c05957cf8e860ba438657cd814a02ac33a95a4823f010c08f57cb8cf21e92754d09302fe3aa245cc71d11715f263ea92fa90270b9440957c7aace510293dd27b2311426684c84df21513dae3478f6aa7b319e41b9823727b21e92be2c7e126ed4bc620f975325e211babe1c1791d395f0638d92f4a32b18dc8ca5635925247a4b1a5639899e58e2bdfc40507cd5ef615d82aea3131cc48c446ef89961cbc37757bb83f24f8a9a5c4cd26954d8e0aa9362af730af48fb4b5b8b7e2d6a8e5c5bf0cca472c95a478d8f1a0cfa89fc0e5227d42562e386249ed74254bdc86e11ed55ee68ca86db21295ede91581fcaf6b197c3c357b386ca19b41168871126605543c386e1067d49b62f885ed074249b2bd8c22103b55ebe176824106b15eb6ad280a2a3131a248c457ab8e5a4d0abd4c72f26855e9e3359332af4b020401648738dda1b941bf887323915e8e21284daaf4313a490083cf28b6045a0dac68903695e7e30185f718ad001600281d2af3b15ec60b579b8bee24b2b24d64908b9473e39591ceaf3310241f2517d8b7e45f2474c66711d2474aabec6752af95cd63949734af2f159c6205283a506474abcac6cf0da203ac25f57938cb21162bc8d0670b9a402a996c72b265905a606e829f02d15e3e1e496a6a6630d6c95a48fd812a23f2941d28326615516aa2881e915f22bc251534da3d24d32b6fd2ad09865b7abc6c5172de145f6334917c95971a343478acaae4b106cb9254c38cf61162585c6810d1e2c2aa00c7272df65004a61578ba8422c5a46ec15511b9329e3978a6491d323a46535789846e09fa1ebc7ad0f5618dc1eb5129876644a2bc3c22f2cf55e1698692acaf03132cbc057838cea418c36a5091a122404abc0c50d09c13fde3ba868d08363fdabbac41d0cce0ecc3ba85bf2eea456c91988d111ce227c47f91d3087a10e4343820d07fe034409d860ea35319741d991a92661524639790fea22f1a043d64855891a52444959116898303ac26046078c0e21528d4d1a92cd15b3eb679490aeff474c9418786aefb143483b577b872648aa8b0c13722c15de632f9490ada311742b054bba97624a249bc68f045e0dfc1b389372da15dde33991f2a8b313dc16e4ccba8b22422661c41f2edd2c0e3418685160532fe61e8603186d32f665f8ccb0bee330a638ccbd18e133fe60f8c1b0c06308246bc5fd0bea33fa45bc487083622da307c8d70c1d0bc617896faaeeb456ca59938caee7101c1f354938d02524c8fd474ba626083c108874aa5e719ac37286db25e64b9abb8d199275a1eac8e386e525cd573620995ccaedf1a3499a576d8d024cd289bc66f012a44dabb5c7390ee15da6246865f0b1624ac3c257678e4e1e9abb2c023004e05aaa22c81b10865112bb1c07901615d861368f308a8f1c34080854702d55d7e391879caebb1034019803d01ba234a278c76109e21c32adac0c72b6a498c07a575ba0ee137c833571b827603ccb8d575981c60b8247ed1d3076623f2babc421094e1162491c50f1236248c8df87e5271e05b42c740a98152579c1218356aeab019482852eb8a264baa8fec4a70d2e47f29b0c23d26c15d4e2679254abbf577c9419354aea305547725271a4e24762b9fc6732e7d5d3e0788106ae9b107447f574b86c22d32b6ec6692db947ce3c091f2ada31c64b6840678ace019ab45c3fb2d15450e3bf9142885f05e421751a187e24682accc0c92b31522e0b8948aae931cbcb89538d8e3a4e322efc72d0bbd4e4e3bd9392ad2f1954b4b51d38e3a474a63ec65f18f9576e38e95daabbb0ba4aee53a78cd24e9a90ec37324395d1e2db94e2a85b1054a1641c5838a5402a3fc03928fd1fbe09a87eeab1304f4ac4535d8e2a4d72ba2c41d08755d0e33986d0a933445405850ef8cd217dc9d39499264118e61af8b4c8c5b133431c87870c5a18bc48888cf21dd5a9e39d96a6ae8312d422f845b2876108cacf90e8ae7f12d436a573d919e235448892270c760cfa480d1bf12015cd6b9a93549137226c2c54ca78766329a988c069097d) (ReplayFast.packedGroup 6 0xddc7068e0509ca24a499945bd93565a5a272cc550e3e171c62e89ab0b7a15acb4b8c33176e1cc427282e50fe555a65a6868b302e31542e38abd03a236cc30f87651b691ac62838c630d621f4c3ea80650d161d9462a9817157a23c64788b4ca5ff137c6eb4de7aad2393a478c1d11b651ac62838c63302e395462585c70c3e4c8c3b49283082651046c645078dfa1c242e386f50a0e187c8ff86b10ede5b5c20a831d11e2568267ecdb51bce093469548f18b8e187c37e86f50ede190c47885932ebd23c62e385c90c3e1bf437a876f0a46567c2f988f10b26142c329864308b2241e62a8c69184a30cc5ff871725fd23c62e3861f0dfa1bd42cd876e8d6323c42cb86b09117086c8e646b18b8e141c30f876319fa1d142f98c630b961f4c03297b118aa31744d68abd169a197433f81d1274e36846cf8daf11160504161820f120e45bc1fe86b0aa3f1bf438387090e061bd40c6818725b54a0e2e38d0580da01ac31148f18a0e23c42e3861f0f8e17cc63186530c86315462e8c4b0cba19fc68292831116241c3588485092a11645ff528380ca2af462a93a716993416998850691e3141c2f987d31a0a31a44788c55157a1c5c94183a90ba2222c497910716994a0e62a86530c864a0a998c5c92b3d34166348c630a0e33f43e985f30ca6190c32f8c551a0a4a0e61292832cae2ffa682c7170be6195432185c70752103c2e8862311160884497933104f534062e385c92f3133f62e385070c3e318c37e864b0ca6190c37a8225250e602403684130812103c20a82e109061dbc03287d30b2e604a283cc630dfa1bd4283876d3015141e63198112ffa33f42e3951f0faa31546808db31a0a393c6fc820b0b921e5c2aa85b11c2e0f1417a85069a0b171c631951f2ffa604467e87d5303231546808df90b920b6c682981b0f2e15542d890fd1c2e0f14b168d9927da5624ac6581b8b8e318ca8f8c551a02393ac0cd51f0b3a1f52a8fcc630e8a547cc0bc5c718aa17d462e551faffa318ca8f8d45302e3664c0c8de33036607657582bd1579606e3258655071e0ad2c0cc6fd0e120b6c07382e1071e07c418c5817806a37e4c088db30416031c09e980fb01e3152a8fcdf9302236cc10597fd1a0a378ca8f8d99027a034c62a89ad301f30948b783ed076254dc715551f8dfa1c240c8951e9a0b601c16d4d018c0617d46824cfd8b8e603c3e78e551b6a605c71685cd19fa3402c0bd537081601b40398e4305c260563578de6b027116462a8c6918262ffc8d48c24affb1bf437a80652ffa0194c068c62b023318c2e581e100ca6034c07c6fd0dea5ff6bfe876cb01b1f3cc05c5c718aa31742fa96eeb013037416f98078dfa1c24151829f06316006c0091cc8a0f171c62a8c5d135a30942fa8df91bc63664715813d01a60ec428358058b96099cc01c21d03b560063258655071e549c0c582b4afff1bf4384885eaad755ac72753ff9b324ffc6c257fd8fa616743b857f783a236d242fc319031a0c7217ec2e50e3e08b40e8825510be0bf2bfacdb10b9a38a2bf8c6530c86172420597ed88be0f12938cd8f1a3e35d4066813724e15f9e0328376addb17e48b756e58ede1054943547581f251d28fcc64b0caa47e48e656d78dfa171c37a861f04361dbcb47c4150c4554f6adc92cf88221312235c69908d52136115884ca4d3104c84a4b91973e2e442fb8b96a2ff192432886d0a0eb033409b817903612be657c92cf070a45fc10c953d20ea0cca83cd075259e2be41c2917f04320cca83ac4350e860b9c1c2926922fe4b3c095814d20f205840ae9074aa7b2be4967838522fe08640f2874305ce15d4095968f02a20ccc0a685810afe15aca9e97ed0eea5b5c2e0872d243247bc49e893b099246fc29d8c3d167e5e349ae56d798b230e460596958e4e5b7aa9ecc251842307460b8c010e4e1a1c3d391ef083e24ec26488cca7bb107420f8beca4731c6461051ef8a120f242ef51bb81ce58f28d9c4112471178e32f85e2a2e7197c8e245dfa432462c2ef5079870a45fc0a68435259e08643a182e724d204ac1ac968f2d32090c83ac74303f2588cb764af9870a15d4bf88af92d5a08dc8d6815120ea5b5c1ad9079142a2884266853b22e64e7283cc3850aea5fc457c96ad046e46b40a8907520f2042c59f507985ce0e142ba812b22fe10d4b4b97f115f25ab411b91ad02a241d40ae81610f021d0cb6b835b24d24b3c266853b238e24cc4a08743273a486462d81f92c465f9cb7650759422308c60b8b3b23de4dda57cd2cf0e860b9c1c29269086a5a5cbfa872327ba134cb4a91ad02c2135401681f903ea04ac95c917f04320774b6b97f10aea2be43cb87670eca1f143ba90750afe5b9283ac2db2ff6138c83c91b320ea315c61d91bb183d46ce5558ab523762aba83cc4e32fee41d42bf8aa8a0eb0af48038f3320ea41e40e880f108021fbc0858a1895f34b3c3a182e7070a49a421a96972fea1c8c9ee84d32d2a46b40b084d5005a07e40fa84c90f0245fc10c856b2fe21dd42ba8af90ab246cc6ea96e52ff65ff4a9e8c010216283abfecc1702162852a9ec775083e495446891c72a7a25048be921915695b9659c8b4516762d0c54c8ac5167e4ab42e096e4aff727940858ad8a3771cb4b6f51b3afea0e1417385750e8649a496781e5086a5a5cbf8872327ba))) (q (ReplayFast.packedGroup 6 0x1f1495e952685a71394031861b0be6315417e8065157a19a44d589af0dea1f14321879f06b61bf45a682d32e764afc42f45d5882a0daa2e9c17912e512b6113926886d7089484a43258b96600a18ed4412a51050e6d68d11086e36a2031c2fd00ca172c63385c718aa44940a1831d2f6231743948711157a26b427286a90c96190c1b586d50f92312c2568cf7169a07449d390ef1b5a367c6d788e7064a035c2c483fd12421d2c6c082851116018a25dc21b24b512b617e84e50c96190c0a186d50f92319c2e38c55224a260c18e436b85fa01942e58c670b8e31548928143063a5ec455e84e50d8e5fdc5a6431d8b8e31743948c550e220bf40328abd0cd2139432586431bc61b4418e850b0e92248447385d3049612ea18ec2fd09ca1f241b58e468287171c62a912505fa13943258643063a050c07380eb1b321b3c3e485d52aaa312a0a1c31d0b8e315489282fd00ca2af432186f5028612b42eac2fd14465d1c6cc817b0977393c3cb8e1682870c742e38c55224a0bf427284bb0f921b3462595551b3206eca2081432ad112ee18e85c718aa449417e8065157a190c37a84ad8f3e6014478436baf1a309218ecc5505fa019455e86690b8e449427286430dea0894312926903b201c420a879d063a52ac2a88bff1882309447e8a22863b312c8b18d8c85fb171c18e832318aa31a462e86650e2e0dac1ad82fd18ce2a543c342fd86d60d6c6348c550cca26ac4d7911d063a0bf4272864b0c860cc4b9d87690eca2d3416986d5097654d4256910715790b4e15d82d705a62af457581d1274e08ac94e436b935631a44d78c55223a0c7427291f90d160cc4b9d8b4d0baa0b5c1b545d5863a47e45a6911d0ed21a2c6348c550caa190c13d8abd0baa441a8fccc6918aa1c5c33285c718ba0c741918c6726ae4c8288ecc6913565a5c5db82fd2e960ddc70b4dd998d25d2c5db4db98c96190c36987650da936de68d8e01086e38226b5c4352b112a5699393209397343c6c2824d1b0101862e585c900c25a824ddc1830641259e1468d828c1f086c0fe45d19ace35ac1268d0c863b26ac307831d0ba25a5c1bb45d198aa26ec634431d8c1e0c746f68b4c863b183c17e84e506b60dec1368b4d0ca6190c2e495250d960c7454a85d1146e567c22e45d1950a199438d977f14b50c76329864318aa31a43328717266624c447385d1075211745ff977f18490c4e20a909480c71bf4384831d0286018c0dd806d00d60c4a483c06d00d6425230ec20b041e367a307c2fd09ca183cabc95470c96190c36886d30fa216b4727460f8dfa1bd430795470ee10c4e92997ff062647e2307c60f24a60bf4272864b0ca6190c2e5850b0c3a1b4cab48ec5028e259ca8e852508ba241a30ec03124a61bf432586430b961bd430d861d2f621d8ca9d86d500ea217e96095688c1f13944d9885f0c1d26ce37e86f50ee21b1c3b7460f89ca0bf4a0387450dfa1bd4aa38df90eda04f43668de3135a083c069980e8bf3083c06982ca85fb1bf437a85f305fa525c3b88c550c1e26cc2fc89ca90bf00c420892530dfa1c24074814b00ea085442f49cb8b8e317420886fd0e12459418c831d25320634a9745f98dfa17cc37a8771082213943b686cd0d521c242e385cb03be07848b281ff048e0c7494c8c5d135a17e44e5813d205637642ec8db6939736e42ec8df093771954321827b169a0dae1b58abc936726cc37e85f305fa1bd4a4b877109ca1db430787cb20a926ce27286fd0dea17cc17e94970eda183c3668c550ee21d142e3951d2a32552c109813d1366034c62e89ad2dd926ce6cf85cd1bad260622583be8c1f3154a4b84e50dfa1bd42f982fd0eda1f2c3b8874524a6192c32186d32ad2051c88e929912ce547430749678b9600c410e923f03b5183e32586430be6139436992530d52194c2e385cb0c1e085c0fe82d105a6601c03a8f3d13024f944e58967137607444d984871b59183ea8c85f3107655a437e87090632063430752998b8e172427d83e6a23b1bf42f982fd0dea525c3b8864b0c861394369956918aa1d1463486a90b8e172c03983ed0a4a1034203911d053a0634abc95190c1f084caa5813d1b3a00e494c8dad1b5603542ec860ea53317340df8e251c460354a8b4d9d9b3a17346e0511d8c96190c2f984e50da61bf432987090b8e172c18c81e503fa601c79e85c726aa24c44768c5d1866462460942fd8b8e315417e912486d70dac94c42fd98aa17cc32184e50c960bf436886d318d2195434587cb0ece2d3425692b5220e0d6c13d8abc895b13944d789ab18962d3434586650caa190c498889f0baa2af4a9a827d257e024425684b3182644745ff45d59262239c38b866503a236bc2ea84df1849525e62a85c7224b31742fb8c6685fb26ac62a822309ca31a417e82d1239a19945a68aeb2d2e2edcba594970b8e31744949125125e1c24172891306fa478c619964d18490bf615d832318aa2d3455e836b05fa5a5c5db55898c96190c367925101d64afaab4c6fd0e12171c2e5831b053a400aaa5d54b1b011fce24b8d8a8d631954321827d05a20b548e645bd85f251ea283c2f91b5d139663198170d62141cab48065301a13943b285971c9d139663198171caa318c283956900ca603462a865d0d62171c9918769081216f40328c69169a2edc1b087731446) (q (ReplayFast.packedGroup 6 0x36a470082fb1292363c09b810d01de03c48d7803f1ab125260e681492422268c4a48d6a935f06844d780cd018a363c0c28d3a935f0684a97925d135e025c03c8d01833a34ea4d7c187048e34020d0c1872a5e49746ba81a11a3e05cc9388dd71c3e07344d78e2a9c3f54bc6ba81a11a3e05cc0798187101a043409d812f1c4e568c6ac49afaa5e49746ba81a11a3e05cc9388dd71c3e363c0c38655135e012c09d812f2c122e3c7138d590862091cac7830b060e56b48dd5271819e4f945c749af9c3e363c3458da90be626bc0c380e9029235d40d08d1f02e654d4a97925d0caa190c11192110e8a49c40628d3b007a4c4c0328d6b05be4f5494d4d6b8d9a35aa989c16918fd49c61068b8f048e074447886a914d526be0c38e1f1b1e03a46ba81a11a3e05cca97925d009e2e3c12393e51bae088c4d74e1f9aea068468f81872a5e49748ec824727ca375c680c22301d626be17086cd1c590686a9a81871a021a2c6d489af034208241068dd7039a38aa4d7c187135e593471595272a1126be072802f1c4e26bc9ab83f31c5605147118227227934060c380e5137751042bec5af1c5106860c380e51aea03cca97880d1b1e10cc09b810d0d1636a417d8e010342375c111826d05b24f541ba41a19b1e04dc6ba80d30fda200c0d08d3b01ea0a341478dc1060a387a0d0c02f0e0e1c242e585c9007a01fc01681a30205061ea9788350e0e1c242e585c91c4a56346808dc1007251742be8dd70406061c6c78137263a387c4dd828d1a7600f49899271005e01fc0d0802ca4e34c4c0c38d011b8215f46eb82030072563468f93e524e14c4e2be8dd71a02370401c952f106a517410181871b1e04dc712958d263a387c4dd828d033634ea4ddce2513765634989531d840600e41459313137756247164187a63a15f46eb8d011b82061ca97883528ba497437e870901c2036c68f8d3b27ca01e404b8173137635d20c3cd011b8215f46eb82032a5e20d4a2e80392b1a061c6ba818d0322356469d812f26e656629f2c5cb048e09347818da88afb15f46c780e7263b0524ad081ba8afb4c7469d857d1a3e01e4a9788351a023704a2e80392b1a389492e813727ca05e46d4837104021fb441688032bbf02cc24381b28afb4c7469d82232a5e20d46808dc128ba00e4ac6864b0caa172c37a8ec501c636a4100857d04da214cbb082d91aea0a1415c807d2bbe363c09b87ed100602c2aefc14903764f4c1c494ab06f115f62e58ec51b524c746808dc12a5e20d4406864b0caa380417d857d048e53cc0408d7501e605d40868137025e363c6ac91bb060e0ae298ed52f101a00f43458da92bbe363c09b931d005e01fc8d780ef281a380417d817b02194c766808dc12a5e20d4a2e868b1b520804ac680392bbe363c09b86530c86117498e824700ca49c4b018e28a63b36a410080dd04460b64142931cabbf340463f545d9c4a172c06b80cb01a2375c69d8d1f281a3b14a2e8e011b52091c2be4d01ab1a389410c91cd1a02035c0658dd7053e34eaac6c3ed2bbd3406680830b1ab204bca9a9203103a4992680c219239a0a142e5958d103a2014b0c8dd7053e34ecbb180b71a3e11942338ec51c4636a4680820d1c5558661049618aa5f2064ac6952eaa13171c2e483ed2bbe4d5cb268e2b07ea5424711564d844e1da4934535787da1bf438487030b8e1bd471383f32a664d5aaefc5c71c4a0ff441d8e270ed256a2ac4c5c70d521abc71587650c3d54be6e09589060e387c420952f2bbd58663458da8abbf1a2c6d481bf291a068c69d552f8406081c6eb952f1c55562640c9588ab431694716558d861656269328d58aa9700e410387e8aa6b00e401b8dc106163562a97c5c71c5a1d940ec531d807236a40df931caa5317dc715552787da26bc1fa9299a532388aa8cc7450b8e0764716551784da0b6aa4bc2732a15517603f94f2a81b01fc0515407844a1b2431153e5b00a0c94700824702fa025a9abd2dd1c454cce61b81d1155d4c9ebf38374a643034cb9382c4a5ff031c0698d34a583086c93452bd8bee517294ec16d26e93c2e364929c8cff19fc78552a18ca6190ca75845d002e028a91dc6fd0b8e1bd4b72876c92e725cc020864b0caa0e2491d89738e1225ca0d0c1a102054a769419618a4ff052c9505253905206c291fcd511ac217646ad51f98bea577a892c71725e94476c0e8c629b8b37147174a95952a3642877c7670fa137766ee840107fe38e26eed40d1c8d34762e48d1c9b8b39042ec8dc49b9b05248b14a959b0617646cc49839306395245ec6650e2e22f49aa49af87f6100471349ad8b9a137c6d749ab9a3e137c69249839b9a176471b49738e524f0a490c79706f523f62e78d7c91e3088cb00485f9caa38b42e68db48e97552c6cc472982ba05848d744e5a5fe37721d7c5cf1afd0bf60cf8356839b171c20981cc85a71d9411386fd0b8e1bd4991927f1b71018e17e84e50dfa192c32180630f8a26bc4d582d30da2562494942d385fa019455e89ab135e172c03184e50dea1f1495e81db0c96190c30d82d30daa0ebc95f80e519f90ebe325864309ca0bf403187c505a61b5430d953700ca2af44d689ab135e31542e586f5257a076c3a286fd0ede1ca40a38dc7169a5cec0e880c3096e36a46d08d8117fe0ebc30e915e8e53139417e86f500c6) (ReplayFast.packedGroup 6 0x40a455c64b0c86171c30f836b0da91286367956c8507000c32585c70b9222ac141846522d21284a9b83c52b3e54742058e231b82169487492d12a45237e32e88de9c4739042338e34936b04bc81742c980f20b22250c5c708ca45a46c884671c450a0e4558003050612848768d908943000caa985c90006567c056864b0ca643b42418e350942038432586430b8e389c5208a3f0bea17dc5218a45136a1b3a250c0ad21da38d4329864b09063ce406580350b9240f41df840d1c6204ec1ff85c7148228fc2fa85fb287a161c250503d9a423ce41ff86530c9602b424180cb006a171c21883712a3a290451f87f91c6217ec09d87ec9e7343b47174283915602b400180330dfa192c32986430b8e1bd41e482831c464cc4aa984831c8254745208a3f12a617d42fb8a43148a1b3c3b887cb0da650f44854e2d8b920f1471e843108a60dc46914e2b825e5d3a403c847100d1b2e2e386ca9c530fcc79c4e23aaa6364a365c6cb250d0a0e1e488ab015a192c329848509060a0c001951d07921724714959f1c4538a66ca83c90dfa1c1c6a6850909ce28ea711c5c7148228fc37e86f51b322a542fb8a4506161dc2141c6530792192c0568485090622ac0018e2301c238a471582831c4e15bc0dd42839476194c3838283031e16142cf8cf49c571bf4383818f2a3a1422714c5c908a60efc2cc943c9c4722ac0c480030792194c32580ad090a120c37e80ad0e0e1bd44a9870900661c0c0c792da99eb39142738d5e936b1f2c0dd48ab800626d44558cf52b22365a67ac5d31a1d22ae4da88ab19e937be72a98151c8533d600180ad1bde194c32a808f00661bf438387090e061bd42cc8cf502064b6c0308e1f80b606ea67ac0ad006600fc67a48ab8006171c45591690afe45e2455c0031c3e26d400180e11156167c9634d79a22a238a455ce2301c256042188e2901960fc40c78e270376161c24e88ad1156206c3ff811d2b3635e46a580092835389e03895369c4738042e48e231c520efc0388e269c5338042298e3c9c4f438c712c5a51c85388e2e3846522d2119c70fd58108a638ca700c5c91303102c4c04defafe254da6ebc5b520a937060018c8d8b9250f41e14c8b8b920204229936b2bf103e601f80f9171d26d60019553031226d253dc5a51ca126d6001951d015a000c3258653136a43b424149b59b2636541fe813b136a032c00186fd0e0e171c8b48d9108ce37045c780f90a1235342738c8b191a4cc46cc85fb14f53706687817f1b16365c2a28d9b0b2e36a63cb855a9b1f165c3cb855c936b364c6ca80ad0c96194c01f80431ad6353424189b51b2135d62e483c50005025e81e80969ad71bf4383803f008614226acc03d27010ca610283289a771b34a264d1f84fa0dea680c28f059126be2278560824f171c09349498b8e55da433c6fd0e0e161442cc1a30a1115f6363861e8867113ca0841d38b8e1724bdf4187889e156200fc51b2f1a147a001c1d3003e000c0c384331b1e38a40bd8e010a8a35ac2ad41d39c52165c7164187ab42061c68f80e10639061e0c3801f000605cc6ba81791b1e1bf4384950e803f061c6f7820f0416375cabc8da88007007c71281871bde04e40018d5901e215f468f8859021a074c06b95691bad21660c38def0b960be417b8da91c0209cc0f0457d80063564078801f1c4a061c6f7813901a2074c08682f929ee36a20e9c0f1006e38940c38def0272171c2e4880b1022205c90183ed07e2388cb0f83e68007007c71281871bde04e42e3803f0afa25244338811135e000c69d80350fd220d442c8da905f2096c0868d7501de003c0e981d7171e347c1268dd713f20ca4a8c9528971f172c2e4802f2f49216600f8e25135e15f40018d3b030e55e46eb80351bde04e42e591652a8e07846e08e2b048e4a3a001c01f1c4a26bc4a488110afa00fc0c38def0272172c5c78dd7000636a401894751aea03cc08682f722ca551c0f08e011b8238ac12382732a96347c92e8858800725244088b8f1bae007c71289af0afa00fc0c38def02720be412d810d1aea000c00794750fd200bc41a8d1f049a074a5c7c1871bde55e46d4825b032e35d24d7c0cb01aa34ec0c58d8e9293007c71288391292035c065945d1bae34ec6e0829f842e0a7c8e64949803e38942be81871bde04e490180391b82061c6f791651b520be44a3457d87da0ff41f892991c4d007e0c3857d1aea03cc6f7801f129251ea42cc07b019e025a00fc57d1aea061c6f7894902721bf438387090e06171c2e585c90dea0be417b8da91c0200c4abc81df2a8e007c0f0916504e6375c0398e2b048e370468f80cf00722e3c3fc87ed284a549c711955125b515f642c8d8f01d215f418e485990b2031c68049498b8e07fc109820f1c56375c36584130c4521660c38def027206c40c38def105a20bc42c81cd1b52061c6f795791bae083c09c85c70b961724aa381e122ca077c71582471b8201cca1282c51c460a341f284771a7507364168865034304e49df41879c5207346eb89af1b1e034c4a481370342061ca9786550c86401468f93e5280a1a2c6d4827d05f638041bd8d6b8f2e38b24ddc079012d26be0c380e9137507360c380eb039a25244dd8d8e929306840c381791a3e401471441cd830e073471581a12a5e20342e589af1a3e00bc0408ec52ec2)))) (q (q (ReplayFast.packedGroup 6 0x6fc1cc9471175e15340ab8840856f171c2e482b68d97125c03f80c308f60304142803d005e46bc077829f0afa172c762804b009a372c6be8db302da395436686cb021a202c41f926e8d97172c7628db305f654944298e1682af000c2e381bf0b9a1f6c0ab8cec8afb104c36542a380fe030c151847b0181127624e811887030e641e642a38b96125c762807f007a00bc8d7829f009a0a141c0881f0546211c6b4926f1acd0e0607783378096045a151c49705460a1403f80a3053e172c762804d103e21ec4238381066e369c9378dbe870336f49378da4866f0cdc1c04507908a045a24ec81d11260f3224bc0d301aa4bfc94d8ddb00fe0a646f043c58b8e15f2159c6c709890a0e0669461278e37c2019c3f52405000e001951d00061724acf800305661724aba80328373172c8bb8ec5106500ce0198507050600cc0dc820d0a0e07fc1088497009a0c2c1e244978d16367a1e2c5c70b9607f4142829f0d1634446a78d312ec6445493242838d1620ca0dcc0330a0e000c1598d1d05065554345804d0506000c419903d1b660a14104830b1bc6358414f92651a8a2074ada88051afa5d8c6458d28806700cc93b8e31092e0a0c00182b31a3a38e406a8e470b9204dca12882d078a114c0dc8d24892f000c87680032a6e000c1598d1d1bba00cc46b8d250a0e37146ba8431050606ac6c68e3901aa172c03981370fd205e492e809d048e076c6d782511242125a019c003056634741418cf1050600cc2838003056634746ee92771b8a33bc09f85c90fd249741e28003056634741418589027e10c42298d2302f23ce41b8819d1a7d049e3f4925d1be100ce00185c924e2000c1598d1d050633c415980031a3a37742838cef24ee00cc6e28283027e172402b87ed11622324479882d037255d4141813f000634742e38d231a42128c23386a90d5e34246958d150b2e037411182e1053e0b7c00f8127048e019468982850796514c30688bd19f106e61418179037100ce6e28283027e000c68e80330b9254dc1e2805f08a655fc3f4805724ba22c424e8e2f1a4637c46bb817901320dc48988d3f09ce51d46ae4df182de57426e2cdc3061654e24b0c16d12c133c606187bd2afe01fcafc4cef800643b414180030566347472080d52aaa04fc6ee8e350076235c6948cf12991235e00195910565141e00182b30b9233bc28388d72aea34a24b0c0f3020d235e00182b319de141c37e86f50ee20a0c9478d1d1bba17241e290ed0862114c6908d251a46345c01d87470b12035462485550a9e25840bd88d699df33bc1088213041a373cabc8da099df37e4107820b1bc655e46d945079b8a0a0c9478003056634746ee850719e20a0c066800321da33bc71a4cf182f20a0a283c28302f2000c1598d1d0a0e371414180cd251e37748768df119df00eca6448d78b8e015c92188b111e6128c24e86ad11ae18346788d032bb65ac246bc8d70bea1c64bc28cee92c31d1c4b082828a0f371414180cd0dfa1bd43b8928f00060acc68e8ddd02f243b4283874712c32584a6445078a0e38c26e2c283251e000c1598d1d1bba55546e28df50a0e43b4718450784260a0c0bc80cd000600eca1287f90fd220342e585c92a6e0f14039843101324a440048247021a076c2834dc58506000c1598d1d2aaa05e406686fd0dea1dc49478ddd00661c1c2e385891be61d1c1098f3924ee38bc01d94250fd21fe440693130a1a38b4a9b8d3f00be01cca3a82ab0a123714671531380aa06646ae5277a1da000a79cc28302f2000c1598d1d019a553479c807b0b9250943fc927101310ace00195530565264e2e38993212938063fb809c9bcf089c67049939366188a159c0030b92190c15986532fd90ace14180031c020acc06a8e3c8567264c1598e4e99eb292c52983cb14710ace6f380030e0e43b414181371c02264c6ee82b30dfa3914719803b24ee35ec07c850919ea4c4a93bc00321da38cc01d8e451c0238f46f38283026e0acc93b946f284a3cec1038df706163722989c5c714c24c4c52f52779abe33d493b4de7800643b44c98e010506559438386fd01f2142494c8de6a62717ec2fb80529bcf38f4325864302f63844bb086d31bce30b282bd05705894a6e06980cd1a29370e01d80391b854a6667a8e32a51f04fc8ddc13d1be940f60ff91cd10651ef606a87bca05f5bc45b442ab8dfa1c242e385cb03fa0aac18d4d6d9c8e35b471a4e238d9a1f5a646c7090dfa0c6a1dfc7970fad0a0e0018e23050632341df8e27205d32362d88c8ca05f16940dd43bf8b9201b41df4993a662000a4b2c0f713250a0e711828300061724697959f12c9272e2e3940692cb554c6cc8d9307fe40f468780d112ca272c09c813b1b0e5d746ca49cba05e360414f8d830072366410680330b921fa492e89cb1aca49c4b0449cb853e360c01e85cb0b92021ca3a802d1a9a03bca3f49659b2640f468780d11b320ffc8178d81041a00f4019864b0caa190c9ff86d3139609f44b291bb28ea3534947817f1b2e24846c5528f825e1724948927188620f128ddcd0f0ba62782871c29f0dfa1c24190503dab86114c6cb502f9b321a2c6c395530dfa1bd4a8e8d950ee21d1cabc864b0c864ffc3698c5e9c470a0c6cd81931a8d0efe1df86530c8603a4a744dc18b96172401e807f005a1c1c384818b030a) (q (ReplayFast.packedGroup 6 0x34c638f939090970be417d90828c7f1ddc31f46698cd2212a2a0c37f045e1502696c1731ee1349617d82f91d2d348e17b8ffe9a430b947d24d1d8ce21c8c68e45498a9205aa238c6930c2649d439a92b32faa536c12f876b22b2169c238843f2f2934763e2879e9a130d841bf822f1ed533ee1bf93a299f34634b834cf182560c5a677c93f11ea5caa676c6810d6522563388894870708f41c1961a99bf16a43e94cdd806e38aa66dc7350c261daa64dc6810cbe4d0a645c41d266931fe01b930898eb43e488497d8952b1b948fd48ef91de1182541c5bf24cd29de26794a494bf197c3c549cd9f3a0bec7dc499d9e0a14ea42ac65f10a92486b438f5c922b1ee49cd48f78cf609f2477c421098916be2d7881c91af0f2c8bd48c98e1e533a04bc079018a025cbb1484b8b7e23dc4258254912b1f14baf488fa84207ec3b4831690f71f1cbaf46ff808200fc38586ff064120f6020803d0cb2193c15c4837819e0934927883d106e21f43fc968b001a026a422c39900ae225c9fa83cc80271734009968a8f7b415c0db46cb82ba0bbc9e145af806a558a2b4d48920da096a28dc13114ed12ae92f81b0892f1dec922419bade2293a022c26126a500bebd6973e802b199ca58400f808a00c400a8d4d001e030c00183a90ca6190c0cd8d5d019634b4ae1950b08b200bc0dd419b808a00c400a8d4d001e066c22793d303d301942b0419b802a357a022c031002a353400780030752194c32185a31aba032c69695c308b216c46b14015802a01142d180c3063a00520afc5af288101366f080c91a85011600a800f02be0134061804482bf000c1d486530c861164ae18e3d0196350a0abc5ab037502be136837a809b55a4026402f80b61c24017870700ca027c2ad91af02be040a026c015001e1c1c384804d009e542c08180650b320c32026d5731a6a032c6ed40458b32510200ac00f00621c1c384819b02ae00c40cd8d6501ee003c24b80311aca003c01780c30b96013c69780c900fa3614762857d1b02011400a804303a6101436582a2808b172c02785c7053a06a200ac003006236441cc8d99008a01346c18a95037e00543ed88971082565c05781e8833700c40cd8d930956003a0cdc0310196035c6978d850336438a255d0051b2d125e01082991b2d055e6c980cb1a5e040c027c02f0b9617246ac400f82ae003c06780c51a6a00c40c98d84801f55a424b8157018a00c4061800f053e5104697400faad215a42be84ab0546074c0ab80c50062012c027804d0186000c28d87bd1b2a360c54a8d910732139c1e89613112a003ca8847bd8f7a31fc6a347bd8446192c32a86cd28520b7a28dc157018a00c437e87091a9a146c69642a38dfa1c1c15185088ad3055c06780c501a200c46c98d3f1bb60a7c37e87090a37064419044ab82ae03442558e4301a200c46c980cf2e8e376a255c49701864b1c208849702ae033c0628031018634bc6c2847b098a1b346cd449782ae125c2cd80d10062364c2db8e42892f055c06880310dfa1c1c24b85090ad20adc255449782ae00c424b87bd108a21ec28d85a31a9921ee2d18d94908b000c1d486530c8611842d785ad1b35146e2c380cf018a00c4025804f0006171c2d18d2f1b0a36442be829f0732139c54a83d118ea337444683b31182146a3dec15701a200c4255ce251b25125e0ab80c501a2171c2e481d307d6120469f415782ae34840188d0f1732064c68480cb1a46074c151c4052a65055e0188d0f02ae064c68441579a1600c468780c3019603246918d150b46055c0dd857d1a521bf437a80710292052ca9995791a2e1dc46928a831a21055e0658d23019234540188d0f0b46139ca718d248063055c06684ab1a16013cabf80c71a12125c14f8d130afa34a41518d210bb200c40018399007a030c1c884e71a4a10443654391abe2238a018c0030b8e00c41c889cc8957055c06680c7034634221c8c5cd1a21055e0ab87bd0346055c24b87bd053e1bf438481a70641055e2e584971d8a031c00186fd0dea15f40ab8d451a6217344198d3d095621146a08391111e0c2c3b88d3710f61d1c64d83cb0256337a447cd411a7a000c4ce8d2c8723031c0ab8845106634f400184970afa35142e58ec51a621734027804d01861bf42e386f51a66176443d839119f618343b588ef0d9a20d44788247249d0e46111864b0caa1d146a386cd11e20b7c03282b907221f3a43dcd411a8a1bf42e386f50ee234dc3a38cfa908b031c0ab88331a7a000c24b857d1a8a172c7628d310b9a00bc06185c70822568c4228d330bb2273c36544ab818e055c41984970b963b14698802f0956568c01781570b96125c76280c71a6220cc25584651a7a000c2be8d450b9a013c6a0887b1a660c2ca2a8d3690f7000c1cc85cd111e565a255c465018e34f400184970afa35142e686fd0e0e34b443d84110956350428484e719b606bc52f487b818e34b40018399092e15f46a285cd009e21ec6a084e7079a223e4478883117b137c1dc487b818e000c24b804d0186211469995970bb222544239408908b0104365449d8096013c24e483388ea0ada365c8d32ad10a8e23b82b682af067401e802f00fe46bc24b829f0afa172c762804501861c24151847b01820a1448a86cb056e049407780030ca61c1c2e38d4b1a9e35446ad923f0532) (ReplayFast.packedGroup 6 0x161c29b8c570b8e59dc56787810ab226dc2ad84210f36090432d4acf95e22b3a238c93306b64e744a0911710e211c456883d7273d2b468ed911718ae26dc885447192660d6c9ce834502a225049de91db10e214dc1eb91e50f5a1a3c5688ad308e24f5457d44718a6e161c2ac8797277a26dc2388afe95a72ebc5e492ab15952b462c3855a868b161c29b855b12822b4c499835b273a14dc9d28ad1164e161c2ac87810f321e5c3cd8ce920f2452c1a2834d1f0d41e64a08ad312660d6c9ce93a515a22c9c88b9079221747949be87aca0f32b4c29b93a515a2161c2ac894112660d6c9ce8b270f321e5c3cd8ce9277a11c48f28c0e99d3250488b91db18ae47946058bc786e61e0434b8421094e47f495d822505b201b406e94eb22f2120ca9b8dd50692140a593c5370b0e15643c0911723b608f44db8c57164e25cc6ea4b27936e476c8f28c0a936f2c9c9558b27222e161c29b869f0e6a59dc2e3823d0f0247943d5872f0ab61e643cd83730cb61564213922f0846452c386929d136e13546474b27a22e4ef462f93bd0b0e14dc34f85c7047a0a143c091e50f561c943979677165a1e641b994630ab2109c91784231baa1c3494e802d09aa3242568c941277a476c5d7911723ca1eac3d6872f0c2a2bc49558bc6959b479c5ed46158d1e2b2c5668ad1244a2b3a238c61508e12b4e9d28941277a2c9c9de911723ca1eac3d687250e5e18ac34796cf12e232845ee8ad323ce2f2a650cca115a234745674ca195e234745e3cbdb23ce2f22578cbc723ce2f624b8c67d0d1e18dc2c385370ab643f44b88afd1a3a2bfa4b8c7812cee171c4b886772296090468e8af91629090612082430f02317c589872325ae442a4b8c97120f22c4a4b8cd1d12e22bc4bba8b20965b33a459691e719412c9e4a091db274a161c29b8b270f5a1a0462b8d1d0ab52c9e4a093a123b62ebc87e8b26a74b250443893a512821eb28cac99d067a1b9c8ca5475acc658eaa37c2152cdd11c6338877b0e461f1468e84711129518e3bd86930ce2196a88ad1152b8d5176ad280a688e311c4a5b54558826131aa29d2e902aa518a8bcc42129d603748bc8482a89b1ddcba643a788460e9a9ebc65f27ae5bd28c5c92d23164b8aa0cc6ed067d501e4278252a4931cbc7d451458266127c9249144a80b034c28d433781ee1ffc40b833701e946ce39883cb0d12107c26788a708d110d621a91b292e710d44b94729886a1ca29fbc4352a3d0b4e21a82d29b8310d46e053f5886a5cea08fc435023d444e21a9112a70b10d49c253e7886a5c22816c4352059449e21a9126a7cb10d4b5e53c7886a5a5a9dfc4352c4512e621a84b89b8f10d46e348d3886a234a28cc4350a314ede21a95068a8710d42a153a3886a4eda96bc43525ad4b6621a92d8a59b10d496652db886a4b6a8dcc43523714afe21a92bea4af10d492b490b886a242a917c435245d453e21a914e885310d421451bd886a46f28d7c435235d451e21a9146a27b10d489e402d886a00b203ac43500e94e663478cca9cb3093c1258e58a7233a9c126901aa5f34be429d5381a7365eda914c1c127ed22b621a84112451127e0998116816b01e406287f9100622b404d80b5057a127a9bdc58729b113c639b84f08c5b1dcc316537382f6597a6edc13d1bb5146e07b851a802708340094e29807638a24d6c9ad000549b63a0926ca3971dcc8e546678cce5a12665c72f19954dae3bb9786a6c31c64b5852e1a5c2000a871c03b21c538ae2448e2aa6bf1e049b049938826264a9abc5cb2f9d4d2e38d97d290e71a3c43953318e264dea922c0f324890e061f78380a63b031c07a4b038d022c0a989c0c52ec54c361759698a6131de4b2352ff8ce65d02959c64f2e094a7611d9616a5371ddcb2144918d06124294ac7752c7d4a3e38d948ea5031ddcb3d520f8e82483a6adc6612cd1272621a8415044a495a442c20f1391003621b88850ff20264000800d1ab549de1348f30a4e310dc6f8506da0da0dbc1b68a988c7718f431d8777099a4d2c9af4167886a059c90b526f8e461e92933c3b321811bde37886f70a11498609f813d0e99474e8ad94b323a5497ebbc918d2de9493e168950a8ad306fc2b4524582ea4a5291fc16d04b54826069929c803f498400f51f1886a40b48f1517b886a45ac8f85131886a5732884c2df05c20a141239208a1c70fd49e5506da7ce27aa1e6c805112602cc00683cca0af0e641f783b8a08b087c98186292b521a4cbdd4fa587ee035409e87e89ed703143ef4f39a822029413895a49e0b1d0c095850891d701b403586268bb7176c47584689c5f0c5c9cc831a9c5b1c3c91c47518ea21d6c0804d3b882234ea6f8c0cd1be138ae20d868308d13896102832b2492046a6eec1791d4d00a6012802902d5376e0b7915c9b7f037ca0c4dbd87f20ed26d3c67b0472027c13e4d9182f64a52024c13b01aa16240bd80489b0704d408c4d778cf235d613c827f0386077a6b4c43500ea234c112876c9acf10d4075851911a61db26b0c435007e4a0205bc0cb08ce02da6aec719261a582a30ac6730d2612cc30a86ce9ab710dc1fb932e9ab3190432882809aa315bc3eb4d4f9e2e42ec149904485231984147829123ee5b9c4814d4b8cb211726a3c2bd2b9d34de82e8e9504a2402a69ac79d0cf20dd2699c2e70641))) (q (ReplayFast.packedGroup 6 0x2aca249c49309322fd29e8c1370361436e86a858921b54ef61268ab29d8f00d47634c9d849a32729d9c0c9019e395a570c2bd15c13c8609d812f1e41494e05987ff24a54ebe0648edc81fb005c07e4033807600ca558cab1057a2b7a9d6c07727d14eae4068fa4a28b03dc8a253a58ce65d5a003c13728c225844088007110e0ed29d0c0370fbe4e7e40b852d09c6238a9c8c8e327a201529c6c40709f614ce0a385328e0b1c1437d831aa70f205c932537f8efa1934322877b0fa21f4c3b186d2a6fb35946c38d8b05ee05d44f5537b8f6a1f4281ac6430ca61172404c467023a20241c0503181a21f7c3f687ff0ff2571c2438098a04f40c48138211040640d2813d031204e081c8255031840a084c1079030a4c706c493180b0a0af50dc82b5369828e047a9adc2132d111d7e105875e87a7139ca0d945b07a512761cc849ca69304bcaa29264a68b13349bd46db899a1b6a712c73f0a1127a69c39766851b4fb44f5400b851a002a435c1331c4900467ef92c6801321ac26f8009002227a298dcef308ce41aa984c1c925ad3a268398eb71e1e42d4bed8b2a801b0fdc0064d379a6e3a249c85301a32a4be62ba85589a5b34b474a48cb8a26232cba9477394264ba450a46338c665b0236fc66d04561dcc20f869125f223fc468893124aa1b7c9bf52f98dd21b74a69529d941e287450b8a1314222154510527d8816131a930d2ab296d48ce267931b2ea548be39d8694936f25cc9af47358e6a26da916d1bd233944c60a480e92261472e20f868323952b4e34f9392886b00f421a496581ee0ff44b2978d15a54896329864b090547f6233811d10120f3a8f3c45321e94796072840b2ba90ace20982b2a2cf07048b38041081e077413591bd2b61476e27380f10a3946560a5852ca2f319442f55133a9521abc8c551218c6a163a885c489226d18ee39782e50c763f0283cc50d22425bd27e8c68116513f060aa833f245a24227c3c5f32cc93e167e8816d1f093b8e321879c9cfb08bca294e5d81ba01d25aec68116b9396611694529a0700fc02083168d570254331822d083a58dc0aa88d111aa227c427922708765914355930899d3010410d807499cb2c9c49d921899c7426cb5790a6910b04f44424cc7927e445a19dc15506be57ac19d4ad1913e46fc3f28ad0998b448488b4cada5de1562655ccab1cfa05fc7e04cab82f65f0a51ec495090e290a515ca751456122451e4ca184a232762e68ab2990f3dc47c786af1f31321672c8ee3049a3972596cf0f26263ada595c28f012d2ca60aa96f894d717341fd8a6a964f44048df8155290614ec31e9418964b0d7c69048cd9276133c20f88cc95a31074330849515a214f258bd1cf0d5e5c7219ec22f06fe0cf258ac59112561e2a589c3cb294e2342450c7230f724bba21cc8a108712c361d99301271918fe31f86eb2c9d1bbe39082e50ddd2c2e0389368960319aca5192e895ff33e4b7a4a8385ca2a0a57ec513239e17f431a423b83f608ea57dc6870d022c922dec0f30b792bc6ad2913295a704d428f927d1b052b462c8816f2e8922962e083cb11492b3e87596fa959b5fec562474d883a5db231ac0d50e9a1d24930935a8c6718d431996e893d3574c21b945092e303dc0ad47ad95f21cbc3968c2a8db74d14120469d8db61b9497c461584821eac3d691c7275d141e8e9934924650f7646888d5244e4c22005c203288a200c05880090016141a1a2c0c52cda4c4a11dc69d27c60f7405f838f057208fc11d902d005a0494b33424192821eac4a087ad0c2a1a343978941277a445c9d6834518be476c62b824112e2323ca1081fb02560e3c18b8765217125c630a894123b6445c9d6834518ae1cbc8f38c2c8c2b250488b93ad068a1a34347872f162615fc57e4471880a11dc710434592e218542388941068925c6238894123b6316a438c4f30b090d163d587ad0e5e0d123c2c8a908d518562388941277a24cc30a4471848225049de91db112a316444a87ad0d1e1eac39791e515ce30bc8f38c0e8677055419d424188e21e144b887970f3621c412087350d2626da120c2411282476c60e49b78e46184c93a94db2cee4a4c3b58411029a359a438c941048221c24b8c78508e209044a08d1d10e3476c88b8c5723ca1eac3d68c850e5e2c2c8f38caa86772504438833b0dda46523c2c9b7048225049de91db195a33148f287ad190e1a3c8f38b0c8c2b1eac397861488e325049d98941277a11c44998615a3b647943d587ad0db618ac34787850c2911c64a09117126611c44db91e50f561eb436d862b0d1e1e144b88345193e479c67249b792824eca4b8cb2b1602489458b447192821eb44a089330c5611c49d587aa88e325048ed8cc70483161c29b82410ab50d1634786132f1648949559710848325043d587ad0d1e1cbc39291e508e209041a29117277a34744b893bd23b632742bf8ce292e325c46508155148a29948f389e88c2b2cb4681447192821eac4a0872f222e476c62b91e50f5a1a3c6068c2d23ce2b92120c47112660d6c9ce834502a2250488b93bd23b621c41eb87ab0f5a1c943978241136e2ebc30a92ab159926de9de85870a6e4f542ac8673136e2ca43cc8797178d26de2ac920b0ce61e04347867d0b8e156c8a591d70f321e5c1a494b725b22c52120c68f0cfa119488b93bd23b6) (q (ReplayFast.packedGroup 6 0x4a7420694cb0f8252cc1aa891c9b3f02142ce8fdf0d52511c17082dd0f721d8c0558561258e1aa4967850b291215ec2b092fd258639ca691c28f216532366468ea302de3dfa646c1711ce90efe2d483be98fb05e475d4987930e3ed251ecea51d05261e0bc8e92923f190c3298458923b40842fa8baf156a302c62d891d18711f76321865308c11f06b1286af29951b6650d8a15141e46cc5094483942e1234507431993b20af44f242a783ba4d0418c4085854e120c04241038e121c1c08144838f821ee43548fb285eb05d47ae4085991a1ed435487dd010a1d9c3a787590f82511cbef87b30906028496387b90ec61df494e838705ea5a9c83893692872533cb554483833206742418655130e247c15c9186890719ec3be8a3d020253c491642f581424b1c35492cf2fbe511c285904b05e90e1eac5937c85eb1aa494e867b0efa0bd4a0e8261230e57848bd958b1b2d0bd673986a9253a4294629877d2b160bd42bd86d885eb077ca0782630056009cbd1870c810b0214153c59d05b909c61c382fb1a4502163e08fdf288e1d8c3ee92c721ea570c04296a726d25aaa042c7dd0f823f7c05280252ee60214ae186a9054e1ee43d98483253a1f743e08fdf014a0214ae186a9054e0094bb987b309061ee43b18c7d004643d42b092c7288e1d9c646877d0a16077c17a95a504e215ec85286d88fbb32343ee859d05ba1d9c3b194471fbe1ed43be86a91b3e0a9c8a092cf2b465a9ca4294b09b3f167416e87b91b3e412e2bd855a9b3f16747ef86a9209619ec6cf91cb081a449621183c2a097167416e8c8d0f723f7c963842f0d52412c2bb929ca0973f7c963842f224940460bc8a2a991b1ed48088065191a06648254c8da022167416e87670f6a3232825c7092a1140462ce901098a300dc6284f1f807600dc78f406980da01a4298501185ba529c3b381990f721d3c13a4d9f9b3e116a7ffc26f255139fe73f90111ffe083482554a785ba1ee43da95090e16529a838d33920e1529e3ac94c69ce7529c7f34e6ba29a5aa247dc8fb1ce605d47354e7182f239c2752c17b02f23a928fcca21143247e450d544f80e6513a2e9c5d31a1e05e40b68d0c9cbb089472e4e7582fa39d2a90ce8102ee3d72a8fc1791ccd3806700915caa332e649125125943228545098a21224a283297eca15142e288497e8a0caa230d7c1b68bb4aa1f5a9c7174b4f82f23ac236ccb8320422d3c59c8b3d167e1c5c36c44f9813e028427c50a5a14a42b2a63c7b9298e0ddaa44ca2b2c4a1abca44516d827a45b2a84c35306ed541e321865505014a16a0792849e030874a0791651e0109d613a837699330984138865a98ef31ac64c8c6b091231daa81c6430caa09faa7bc4f9014953a60b68f7aa15b3fc40bd90aca9b31904b70442f885e05ecb20442f885e3a02741cfcd02fe3a0a63cc6030bfa31e2547c6a9151d532e7f8816d1f2928f63be81010af65bca515c6a9145628f42468a24a9134b0c74181731ebd2a3ea818a8ea85f101c1f451cb8cf6117a85ec1791cc142963579624a0030ba48bd4ae795ce2ae248ec22d06ca472a3aad27906ba2aea1c3c755200109d61c3891c84c709d4131509d8c8e59d283fcb39091a2d02629c65f0cba314a77cce9f214a41fc84e8ef9018a0fd495b5021989a30a460491b3186d405609b93749e8b0fec1fa90bc85130924144809697072e0c7a282f920292e5617c908697070bdc7a24b618cbe532c8064b4f96c22e545c191b316ed258609b896085eb171c6f68b4f1b5a38246f982f51c81403638d97b491f304f447c4f45a01a0bec83f4ec783be503ca444e5f86021c3432a90209ba7397c6e94c5180763b1a5a9c3f107ee3d125a7c6a916a612345a74b939726556c6285009a85e580273fd0112011397e0698e5e9ba7397c06b80cf1cfd367e20888ee9a2b000c13c8d151ba6378c6508d9ea39b123424a8beca0430ad48e6500fa01e082c1099020a99f160c99f54b38c925e4aa58c73d1c5d46be03e92528207040c8d74b938c062e4aa53cfb50d5e3fc2761c0371d853cb601b8f2c9063034c41853e3a7c620c2a52c13129475b8c0d84f9d8412083c7ce53e381ae4f8a808c2110412083ca419010a7d301e48ae926310560af49f4548f8186131c72f5009a9064022a44c5cb0e19520e8b29026a013082c1099008a117092c559411384160be408942f585ea2d0c2fa8b448b9b17341fd95209e5b00ec01c8f2c9d8700e401a8ec2a01f403c106908a9d8300dc76049cd939a0bdc17c8f9ea8ff06642844ec1806a3b02679ccf318913b2608d8ec89e3704e409b812f1e3551ee06a907293773adc4dd8f0e9cbb00f472e52719ee23a549389066a8b7010403a54538ec61f5a838c47f2d4d3ece2c187d29db33b6486c83f521953b661ff83f121a13a46779903f1d29397e72f80cd01aa3a4272fce7901a23eca72dce5b1daa031473c4e579cbe3b6406880cb1cad3b6673f80c51db1397e06680d5018e397a834cf191e9e3b2c08e8f4a9ddf41c40199068958700f406c807490632b0c4188eee99e717f467940fd881603f272dc0cd018e396a07ec0e501f923be47784c6a8a3191432b845e95cf0af45735445841e044aa1bc69f2ced3c865538aaf16022ab2196c1371e41044e09c8113065950662448c06a7c7032476c4ae195c2) (ReplayFast.packedGroup 6 0x124e2bf849296574454471449383322cac2938745002e138c74081bb284e030c2494eaba39a435a249c4931ea63c5483d8ebd0862454a740cb2b002e067c07696b3106239cc7f94e7fa0e64c6c7484e73a27641ea71fc1b11c7e20ac92e809d1cc60a3c7554e3f83624c84414820f0ffe3a6c9898ef69657005c35484bd260a4b3c07485252892067c1bd96b31d7a3c5483d90b9048e2caa691c0df259d005e0ce80168d471dec1b986a281ff03fc8c74017831215d40cf80168d471a8c0b54759a90639fa00bc4f50afe005c1e0c6f9231d005e00b86a92a9d005e09587630a4a13cc3ac88311e3631442778f33002e3a0477a80412ade0f0441d93ff2a2645dc9ba40178eb214943b18f330a4e13cc27180292c96005c076d417231d005e6288f1b106203b493c8a2b1ce606c441488171d9238fc00b816b01de55c40804017836220bc03b801724c607fc9ba8eef1e8a348a799c4ef0f623bd4799941726fe3fba799c27528a2595277ac78127111d662bf8758969f1e041a587290e191d6635484e3259e54f402c87592b4613cc0cf8e810d5254f425e8431259e030c2089449169e261c7994e818f020d2c3948fee969f10c47408f1b0ec61d1477a92c918fa42f45a78211051e0dd412382c5284a215a77ad1251de93a067408edb22a63c8a799ce931e663bc41b8924d11c5454e4718819103a497440296b9057a4c4a862d0c9218a419a7cec4831f3925c603e89709deb3bd49f48e98a24b083c47c4fab8ef60404040880f06e605aa7ceca17198a288a7cdc6d922693e5620691252d49124e02390d7211a41ec107849298f33e747cd820b1f550aa61549152918731e44614f8d9f2a3e3275dc2cf059a01d22dbc5b72e8e4b1c6eb94270186548475d8e60aa433e5473a4ebb806a279c4018e7502e63a640b9813926b63aea17ad52102f60bd2a90cfcb02da3dfa7cacf6f0d5e3e5297ecaa7155a4ba455751cda39a4bf2a8ec7910eb21f3275aceb51fcd49e64c38c7d0d5e39cc75ac1791d69467e36c961c8f831f047d94ed1a33e1ad232ec65d0cc62aca4efc9df1565398673081731da131ee01181c712710f8693c83e09187230c63d51b1882a46c2a87c7230f3d54267418fb6a99f032c06b8ef298fb31f47f854c7819e03448394ddd9bba3f3a811d0231b3d34d669a8376a96305e473453b38cbe198451a4ffd841608147fe4e5ba766396a89dd13b1ea5529e2448a0e9ce305b473852939f2e05cc75e517b86c60d9c55d4011802245ea811c179255100462b78010a023551c3aacded13d5155e0a6852c80231aa40088fdf2045021693c8755169500463998557002202140cf8769033248ac48b944729611df60bc8e9485db0584176802c8d4701940804557810a00440cf8733122e15ec2ab80810e6602143db864b0efa3f7c35191350e464ed4b2a46a38d52511c8c3929c8aaf155c0088085033e1ccc3db89170af61aa4231840d0a5a05349e292932539155e00885570e6602140cf87b70c82245c2bd86a9288e461ca6345578e660214008819f0f6e193c32085830af6529c35494471fbe531c35185572021531e2ac975f25393ade7f581791d6d40467f98ebd2022435aa53c1890021431635790c4802315bc008512588b619dc892845e80231aa47ef80112047160c96741cd839a408a99cc6af1e2d4ca60b6817b1f0540760ba8f608db319ec132865a8bb3176483e4011810a0044a2386a905ba1ccc48b8fdf05be15ec2c1850b203a57d40a6852d2672321c36c529d8ab642ca80ec2dd0e66021448b901d253a0044a67857b07260b7439987b70352051c296840d2652156cb15462d8e3218b294ed01d07260b743998085288e48ac3db8463081a4a7429651cb88b6472c211959f2165522637a87090e0e4b6a4b3c9671a5d39b60bc82f91cd94ece06993b2a54f4e6c953541982e605d475353e38cf609fa9cdc16d02f239da94ec147029a4a7285dcf551e6a1abc7a745d9a066176483550438d5e42ea418c83127c51b6624186d890c304cc195c32b270e21826a5d073208642247a78d4b1e1d4df617c93489a9703246a553698e464ea297ed41917e94b0e184876ca56f01746b4501d8ade40723d0c7230f4140762bd80850b0640742cf8010991b3234a908fcaa5533a5475f86af1d6d4a769cd94b0a2f715bc16e513b82623af49f48f14a1c3083c9ba50b3a1ae41ec35790e0a14b09b4b165071af2241f2825c411098d1a8e17082df0d464e4a80ec5590d5212f47528a2b21ad2e565ca901ca04303746b44921a58624827d9cf8d02da3f9a7aecfeb02da3e3a249c493256d3a967f9816d1f2d321e643816d1b3d0d561aa83789d0705b47b84e759d6a05cc7c64d9fa2763eda042c5830109247648e8fad02fe39e24efc5f513bd352e099800a923b05e40bd8e8a814f020405347b38c92352a3d8d51d123d09d622d80250785021613a891d0b3a0b743dc87670ec61ecc3d887b5010a0c347ef880f033a0664354944705c24b3c22d946708060ad4a8742758b3a0b743dc891d010a1d9c3d88fdf03324b1c40782750ac21aa4217929c93332664a64408f884e023a48ec59d05ba1ee43b187b5010a367c48e950b20963f7c96386a9259e519c1aa837911f64a7248ed04b1fbe4b1c354944705c24b3c285857b0352051c9b4852d2d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a424e960886e320a4415881724ba16dc1b890431d9516de4718e68892705b478c8ed300163d9a1e6ce851ec23e3479240b59f6e3a1479291531db9000600080b50d52124a05ac4f7016a000400b84e309ea0f342ba90bb006e56e494e87991f5604bc471881d102e509c6cf8c8710521fdc06981b0879b02d400095b9258e138c85d88e3102e20a495490751b3d02d600080170d520efa000c0011bae005c97c84f700023dac05a9427255102d67b5800109e63b6485d886109c6531c05a9073263641ac77982c191c60f3440e40b59ed6531c00084f31db242ec097803710c210c427185b70c2e43648688467016a1fb415f82c123425ae230bcf6b298e04bc27186af0422432c019881d11c516de99c8f0e800313dc000449da4ba0e0641590748003005c7b585250d52138c0008d9f1e4a54342db8449006e3a147fa8fb71fba04bc4718211019e4c1a000c381002e1aa47b585b708921494a86852709c6000424e8131006e3a5483e906711c603341fd881d27964e84805820722ca40ca24ec5250a4e138c069813108621aa4a86849d1d7e05e4837449d81a61aa4a86844904221274098803711c605e440e86171d5d1276354950d08920844069813111c64e8440b83fb105245747574001826e39a479a80cd0d523d54a588211000220bc8ae4001900a00cc7a58001097a11c423295c71d9500063fd8431089202647a480010c2d0e067b590bb026200dc27188e3103a205c24e83810fef41cc83e80d507fe1f7c9e58207201640cc13981dc870312747b590bb09c6238c40b882902620e046e99023036641cc2468495033a3a4224ecf6b2176138c00b88e3102e20a440e81310702034c24e90bb006e1fdc86c940b08a64324770820f0412423c812827303c51fde10886af0066480c86583fb218a114caeb449d82624aa4811915c8703005c7b585270a4a138c24e8f250d52367ca8687f71cf23d5c4718819103a4974402889318e6030c72d948f259e112423284771f5e0e047d84c73ac1210c482584bd01be11944f38ed48fef3d8474280cf1d0a3fd4471812f0422206440e93a1006649741fd8fe32c12411c7ee449d9ed61aa429280171f3a543427187f7018603340698e5b259e131c7348e6f08ca11dc22480f71d1e127474647f7802e1aa42928f9d2a1a4e6c2718c7308621fda639cf9b18e604c4837c1b1208720a4415881724ba56bc08c4f9d990e3e74069947a9f3b42ec27194a498e73c6409b8c728b6f16dc2ac4f9b9cd23e5473b4c739be249746394f95826203dc25581189f1b238c92696089ed7005c7a9c7970ab61aa42b987d288b73e5422d4f45a05a0c6a006c0d1001906460c893f685db05741764f17842e46d2771c7772d351d7e09c875e8a9302342a447358ce21cd2758c0351ed50aa61009408811302241544e818ed2583a739c5c728c5075610081d49a7716cc69d4ddb8dda5e826b3c0c72bbd353e2088d668bb71a242ed4127819a049a47bc73f27cd1d4e40b88e28e9f410c85a40979e2e3afc6a780968db356947cd45b78ae212f200bc017264a005c3a985b70e9e005c0a686a91a4611cc06f847d209610d4982821f06f60ddc36c823711ed1d4e00b86a90ece553a2dbc0170b6e1d4cadc94408ea7005c2db8dd70e9d16de2db8017029a1aa43a994312a9e42ca3a9c5b7002e1d3e3b38769216516de35484111bb6005c0a684110a6a1d9c2db81991cb63fccb598e728b6f053420885350ece3bbc7298e510ec213bc18441cdaa160994ac240179d021d3c2ba81cd1d621d4c758874f039a005c2718ea51fe63e5c8598ee3026e03cca1881b1028e20a4b8b8f52839b16dca1385810e9e16dc00b8f451f1a14942938ac31d4a3fcc859908d1dc604dc11081cd03613e3628580170e9e3a942bf8eef1e9b0df47ce46d9aa16394c72886d89e8b1aa42928ddb0b6d3c1e01d80351e0d3a062c0874f1e8a15fc7404f458b6e509c00b874f0b6e4c14ae18eef06fa15fc752850b1f393cce2c087d29dc7034c06a906e8e9f3ac42db9427002e1aa42c087d50ec61f043a284f70afe3e34241874e9d631aa42db84111bb715fca244b958dea3b8a3fbc57f097916de2bf8b950b6e005c7588b9528ce376c3fb85b7002e472c0d383548fef2e542db80171d62376c2db8b95002e10c43fb9467239606541aa4ddb8b6e2e546ed4eb1a1ae4a4c5154ddb9f2a116c7554b958b6e005c2bf86a92112348c25e84310fef396c7cb8ff3211a3af4b0487f71bb516de2bf85b6936b2e544da45b79e6616dc430c0db258d1d3e7a690d5210e03dcae545b782563ccc96395b90e9e1d1403590b90d5242240a58f45002e13cc43085b72a4239d4730846702e63ac2430d115145641bc7a690d5210e08444305115a8ce50ec15a85eb1c5d42e60ca8f32a113104480fc0e909890d261a4865a9e8b1d8ca1849b5936a3d32799cf33002e15d42c0857f034e1aa4691951d09ea142c3e9937f0f2a407c3d88f451fdd407e4908a0d1422285c50a96a3141d3d1601e946728764002799c0171dde0df4490850b0b0215fc7ce4ef786860dd2777c4f70351005e0ce80169d93407c844937d1e9d005e2ba8016892715fca9e40178afe124c00b8e818d5254f498a90b28ea7052ca18929c82c31e040b0834d06961ca4984875296573af478a8b2b1ea5) (q (ReplayFast.packedGroup 6 0x305c88c8ad90d32097a0b4d4fd0aea05a2221c10b2ab905a61668377112a1f141e68559257605a4507810b167105a644a87c50e6e1c8c33885270a4a0dd42218483132e05a436b917f0eda113c25b93b682d31f1433893f5096e02840b4953a89071a34956841f11a2471c454824106fa0dfc23589e508b7042c5624443965e042c50043cdafd630921b8d1c123861e221a1d0eb221d0b3657c81618aea00041ad8c1f176230ec50e8c4718c605846728c5702560df444782c997620dfc572425fae861b5425b93f483670a3c164416988c61944a7f827c813b083c8af409b85ca18b2000c6a9000202742e39805013646c42c0800307521aa43ea96ef10be297204dc001013a151c2928527013606cc85286a900ca0b6c2e3928729c660140b487670f2e097cc03951884bf000c1d48e3d18ee28aca89874a8367000c1d486fd0ca6190c37a845929d64a843cb92b681371aa404e80010b8e1494943854700060ea4c0281b3013642942b08e4f1c7a349cbfa923c8137000c1d486530c86026c22c41b38a8e027400183a90002601435487d3036648ec42990348367171c35487d31c8605a40d996ee82d3390c00183a90dfa171c37a86a90a4a149c13a92872a32217c63b40c19a2e343468885691a2502d64c189ce813b15fc2c0809d0182151c00086a9016a09b4133845b1d561f543b394e309ee138c1b88a2b136902d606086a9000202d4271854709ee13d404e877b0c42149416d828504be1c8c7f7876709de3bdc0b48ef506e905a6a7181a902d20c5a12fc72329c609d498290a52d6628ac254409d8aea03043bd84f50f323fbc3cd800124fe151c35485590686097c1368373013a0b34992838f088611742318482813b00041a180c106e609b42ac87970f361e6493f84f50ef6151c292852704ea027477796a90052546c231409d800249fc1a1826d0a8e149c27a852501821e5c3cc82751cae099c123855908621dec7f784f309ee13bc271819f013a4b0c3a287690862138c18783cd1ce252c40b680f11cda3ff4a09434381821dec3cc8fef09de13dc27a800124fe1aa431080b50a4a1e5c13a83751dea0d0c0d445e1aa1606a2221c40d08860f0c14d80291ddd120e41e900086e3473475a42cf8d3e5aa2166d3c526de14d2162c61708bd09d601e9020818315fc06041b399e6125446140b58c4256e490f8534813b395c1e68137058a0dc43fa81b3013a02d2060c54700021aa406090a50ac216043e994e304e903062a380010d520b3406e92c7018202ec2c080a30aea156c3e98275a1ae5acc24140c181ba4dbc99f80c1297e09d2166c6a91e66151c00084e3297e0b3416784f309ee1782167d761284e3bba166c0010a8e52fc21886a90c8a0e241bc826d059a0b3c9638ebd1e2a395c88446458002151ca5f84310d5250aca8b90d71d7a3c54b59903f08ce13cc86746178846596a04ec9bb013a0fc42468e690582398a2f0cf15219e435c2338b2a8ba71dec39b85270e4604046b4801b02d5151e3548001082215fc4e140178cbe2dc452f4001802e3d4c000409b8ae6156a000c0010dfa171c2e586f5002e1aa404d8def082254342a380651bae39546958d9b02f22a3c4ef876d1e0633f22a3c0170002026c6f784110d5254346eb84f7061a003c27185d31afe366c7ca8d62813700043548415250647fc2e3942d19d2252a000c0170d52000404d879728a50d2617c900a85173bfc145828f1dd5026e04d8189069112a65968d791e9d124e82693491e690d261a480010d52026c0a58d0503750d26000809b002e10549808017013600040a59431092606ec06d8059284e375c3cd877b0ed2175c39b875d09c610c409586170afe13cc7f785472a36110c1cb83492fb634b42548ed31e32454c73b43498ef639fc1a4824709063a221a4c5e106920dd22f0c69f0bc2283c558848d1a95185e0ca809a8b6f0fc41c845478f66118c80044a982e63acc731849987e247f2249d4bf002d11f6322865708b91136b788c6c8137000404d86a926290b163ff881711c641a204dc12b013505860aa86da816b3e2cb048eb2813700043ae8737002e124c04d84ef0aea3bd4040855b282e1dec2a3409b802e4be424c80010ed2005c249875d0ec61cdc35484e3086211340b084ef0b0215d42bf819f061a3bd43bd81012d5205ac03b80b51cb63c6c271809b0efa16da04dce5b1e36138c35483170bc21a9c1ba8285048e38fca58811b103e206442d925d058a026c1078e9a82c3348c20a8527095233a4226875d0e6e00f4a5f843508fa1dec2ba822102c25aa22dbc3710361126600b849925f112760bc8e9a8933005c24980010eba1cdc2778575061a3bd4014877b0f365aa4acf84628927005c97c86a90002105400b85b72a1a12743ae87690ec6149c27185750ab61dec279857f1fde185c2298f1b1eba124c7db8f251e3e3f5463c80d72b25124e78d8e8301a612640d4830f092512660698ac32a164cfc0ff821b048e0a1479682c50f7a215c24c87ec8b6f000424e8763254d127600b92f9002e00043b487630a4e127422785810afe16da3fbcfdd10123f8a30bc22104e64d022dbc7690ec6105428585b71e9a06a22dbcac303fe08842418ec8893b10c478d84e3093a3edc74280cf0799127624e8f351d2a3dc40668f94893b034ca5180d31e32) (ReplayFast.packedGroup 6 0x2ed2591c4cf0e5e3ea41e584cf17b24b9a58fc09b29fa159c6348b1f18621cbc6088eff238e2504b6c8ae8963f335c58f872f16d65b62588d18905264e2a49bc72b1f362d32274c4e91879026ea7e8567013624dc565cbe717be2f34ba991c71266376495a8be8926f026c5d3809b1596159c64d409b8ace026c6198c1306ce31040aa8eff225e471c49992b516460554b69849185ca2d3204dc3670ace026c2488371162224dc6514719984e2b6c60a841f099a1502248c49115e9026e39783670d5a2b74562809b15b11ab65929119167d18065f9911915a913b63978c0522322b5a274d7d9231a4f22248c93719010fa68a883e8891753f42b7871888df1c3ca5d97b481630f2c34487310b82133c20f8eff11a2233c45488ed117611bc2348491125a13a427686ad091618049b2936b1dc6200c11880b0991f5bdc77f44c389865bea5ecc8d125e223b4149918896d724ec8df8b6a8e3353f438c856717b22f7c66c81551926107c675836719ce197c6ae8cae97b330c467c8cd317b2323c1b3837099f3197c67c8bd5238a2f0a67cc36718060dc46134719a9fa1c646348dd918c6304c32f856714ee310238cd4fd0e322ed43978c610d021e9c49d91bf0ace2dae6088eff187d1c665b587191761326e8d58f95127646fc64d471997462e94971871919f1326eba98ba896d753f42b383670e5e3e3461d8b6b19353e7638c871b16ad3e6e26781551e1e3bfa7cacbc129222f127c6c72f02aa2ca487b8b5c84bf16fc12f4f8b86da0d9c5984f67899e3d9c92a478da67e06740c992a68ddb1e1c49491e902aa14f429d863d0dda1e327b5c2e706a53d9e8e396d49ebf156444a4f55883e4614ba94f538d1e47d4b7c4f4d8ce21c8c3e28d1d296e2f1a7a5c373230520f64b986cb07125ddca78883d23793d2649d91bf0a7e05448d64115822a4f827a0c421136d180e30193a69e6705942a981952c493cb638d93509e3f08dcb4140158e3a005205cc0b911293c661e585da9e2b17cc8c540b98ce21a641c782d1246e581c05c80bf0f2e5794b7f94f49e23133c78689088c6f05547e086372df13c3e17287151e1b1de4b9e4eff82aa58e269acd350f413bde0f2918899735bc465c488f86fe440c19e47fbaf9a19d413686d90ff6223a77ac699267d3bae0ba817b1ebd3b66ab28d969dab0ddc17a4ed3ab16362a765c69905a25792764d3291f9d3afe490879711f53af69658fb69d670dcc9ed4ab19562311a758c3732f953abe8e68c4697eb2fd40014aa5954a42ba56fcbab18960dfc56f4eab879648ca74ece69209d212e7c0908320b63d0480c884b22893a5e74b81731ee53a6e85890851e864abc10993488e9f1d3c82f4e91a6ce4912747d1cd181a121c5fd4e8d80060ea481a45438a861532744cfbd05f23e82743cb93189e5e7c62f4e6f9cde30b2741c1dd064207749a0821f062d39be7378c609cff2ff461f92e9186139e6681831b1e8a1c2c1d3464f9ce212343274d259a4a3a1a478d60111e239de11287709ce3307c2868c2c9cdf2fec5a397c1187539b66188ba706c22cf2735c6f50dfa1dc2734d09120264ef474e464f9802143460146478c8e193c3694e63847e023a309c6130c1d395e33887a29c7f0ba4a6b49a7894e269a71ac9bb0fa53806a6c8f369b57192432886d29af31b343e94c9981c63264a2e4d698a1a29926a5cd4b14ad345e0758d169a97144c5254d1381ca344ca084a0b94163c4268bcf391932344e9a984509a0b035428d4b33a9b239aa505cf0d0b123b6a4f0c4e705811bee0668e008de71bcc37d877085ef0bdc26f944486cb282c548836513c12a960bd8ff291671bc44594a9d953a2a941b48b3297372e6c4fd8a9106c2282a677ccef222d33ce07290f498f307ec18b4c77a1b63fc2639c0c724a52dae38c87170e362daa636d0fd13c9310e9c3882897eb310c60c83b317e92dc634096f70a7d2cb63249182939f273c5a391c712825bd2595caab15660ecc5534a838ef22a0a550c2e50c6529ae34096f88a2f4fec60a8517185d29769f693ef153128ae28b8c7493bf0d7c59c49cf967e4ba459b49c39a0a51524ddc7a324de1f524dacba70a1a2e924cbd06d14422aec1b48b4a930b45ec550836f176925de8548fcb0b12428a4a5c071262125161068a6a8eff0844901442b8efe10aa487c7ff1d61230e06391ae912747049a846218d761882216c6750859223e323864f0da9218600185cd2b5636aa23ec47d08c65aa242dd51f1e4520be5d8815518751fee13295050882196a3ded0bd1db51d7622886d48db7084410482031ff51b06325864311561b3a332c12b0c8b0e3c18b4633899a18ca316c14d24211886360865a8c2f105420886d28ba71044767456980060fec1f78e3483e307c418b42d7983e313c1d98bfa82c305849e3816105ae01941ba42d782c24f1c1bb4275a44e25120b0caf902c105a60aa947482c316042ba85250a4e05a40b083750ad226141bb87c50ef6225439182d7079a49fc39b82750ba63bbc1be84ef25861ae47ff8419129e25dc19d89968ad30b5416b807482d3160457c81688a8f1dd4396890f243102e634c80b9272912a621f86d48907466490c42cd8ce657f212fd2b50cca4dac4984169859a149c1ad83cd06ee19c444a87c502d22e942ba9275183a1cb4508898d0ab2))) (q (ReplayFast.packedGroup 6 0x13a434091ab127646fc0a992ad1749054e34091ab127646fc49e88e5117622d42678bc117921c4c2879627265a45c448493312d8213ac1fa83990bfa054c6ed463f883e10745dc463b816253f42a3c56717510cf62b38bc484af2d9412b8bcd177e2f4c244856717ce4ab4468889f0cce2fa212bc2570d022d9439187c7067a107c99a8bcf17765984392850717ad0cf619e846b8ace2f5219ecb650f8e4b8c49f889f067a5d7c33c8567177a4694551433d913e15445e88bbd0912199c5f042578d022d945e18bb90ace322c5e241778cc60af41158256816353f42b7809b016253f20b4c6710f921e72058c1690162159c23581770c7e1b7419e8c412cf2233c45d810b173e4cb41e483cb21ce2e5a0bbc1690162159c23581770c7630546138155099a59e48e389410a8e5f645ba454789761c9c61744bb86be0b943908f0c82ef05a4058856708d605dc59d8b3f02aa242425d88cf11762d2499683c90796439c5a241778e5e05a4058856708d61de41af82e50a8e1c842658689180a1c6461d8c3d0a1e1c7c72b8c3706ea06d40bb471f8aaa132c61e8bf30a1e22e461b47198f9230ea344c72f02aa3c422a3c35f0e5e300460b8f9b184113b6116973688d71f1c276863f09da11ac5b78b9d16c62e1434c8d1d0e6a59e41ba8b9711a23e1ca7a446b89da0b9408593fd0c7232d46448ccd1dfe055420f86991a3a1cd4468899d06ea3324454837d0d1211aa276c4ed0a8e13b439784cb0e3212ec3468b47167e3474b3c841f1f520dd4468837d0f091c6608584ed982a2cec1af82e518021a343bc8c1f182e1a6439a87af1f8230741be863117b102c60b484ed0ace02c431f97ef0dbb2dbc6688cb519121aae1af8ca281632d94058863f995e042c5bc40b18c7218fc19e810b170a2d5405886ab172e49b454f463f996a32240aa841f1dfe1a0c05883dd199249b455f44ed82d2159c276863f0dba30546139679238e2504375d6fb185d1b7627686810dba2ca461e96fb127a239465f91708dbb305c77f91c712825bec610463f8ace1a0431d8b29180918ee640810b16b113b63e38b6509da180660a854782162cf2276c54714ba13b459d8a99167e1aac59b45478976151c59f80b124da2d122a3c72327520d6c276c10b05ca1cbc60b81551e221c7c60d44bb93be300459c8c050c76300a248c5c10a8d0d8e6008b3915522fb43f18c0886831c8c69a4177a4da30e20b4c56702d22bac56b868d191d05a62b3817702d230941a0836316ca469c1ad833d126e319a1b1cc25045e18e45ff8c4102aa1244b27433d82162d8a0b4c22f0ace05dc1bf836316ca12ec276933b234e1bc41ad833d02d20dfc38c872f2e922c6c690893f127a2e045bd88ed2f365c2c5be433da25a0cf40aa8b2516cd13b61bf87c918be1c9c9e6893b237e307cb3c8c3a89772d942aa8c0d0f9212d4a558e570de21be41ba92ff04da5cfc36b86932c56103cad484bb0c490d8e0bb856709da0d6c1af8b3906c62cf41bf872f09965d247d4893f17e65c9461b4363983e34741b144ed89da1c641bf872f0f5e2c941bf9749127e2d44b928b7a86c70dfc896836316ce05544398fa8867b0dfc19e922712865c4a1b1c37f19062c7c64043418f92318a0bbcb030ace05dc1a08aeb1606323a1a0c3410c722d946698c6686832d941bf834106c60554665863f06be2cf21b1cb6506c60d7c59f436399361c9c5928b3e86832d948968c1722320d7c59d41778ace0d8c0bb8ac716062bb41a086012c6e23448e3889f12821b7424486672df62c8236ed6f515e9180658e8af72ca22c621a0caf3160e2c1420d933482ef2c0c3bc822f02ee2ffc3308cd682ef08bc581837f0c02223c330817706821baa0bbc66106fe44b46009197083612240bb434182aa0d0436e929a8dd719841bf8aef083612240bb897f2e9233520bbc37f127e24ec44f9723220210ec375817723912bbe64b921b1929223e1bf8bef17e62fb45f884cd249118fe447837f045e4e64a3a8c9086c7159c58187c706c618e431f8ac7961e042c563463f845e2ffc3308c41184a055431f436386c6116a576caef16522bb222dc45b15b10d8e3918b0306fe18041ad836327522a9c5558aaf17be2ab2300c37f045e13b438c872f2e92180449d8661293e3fda276c4ed1805335e5ff8c13184a315424485bf2251334e49b8c12991f2b7456b8c8f15b524de61989371881328e3958f9a9937446c0aa8c3c992708bc1bf8ff896372c6c6908b7e97bf1cbc9874bdda4d631a4b8f8c3115d24e6461f4bcb8e5e2c925b5c37f163f05549cc44e98e4e1cbc5ed423b8e8208ea04dc09b091715b4a7e423ba86e08ea04dd4fd0916026c3e1928c8137122ca7e8567013613a458f8c68822b439c08a93b0963f30fc58f8b6b17952f661e585c1099e49549788f5511a202b411488ed1dee0ae25b5c41f0d1a4cd45ee4b1f987e30c46088acba9aa3bfa274c56709d22b2c5d48ba72fc22ecc9558baf0d0e5f5c3978f8b0fcd13a658f84e918660d9c6099753238e24ccbd992b506ee5b245594b1faf2e13a62748367163e0dc46014b1f82aa0d9c48491c712664ad41b88c0889d3159c6138567071e30141b3837709d22c7c34c92ab187217045b58bf31e2a43a25b5c68d167e5e9cadd89312dfa2aba58fc3670f9613a204dc09b163e) (q (ReplayFast.packedGroup 6 0xd6c1a6843d0cba4cec37c93c309861e14426882701221aca426ca9915722adc55582f11565209e20f8775104e4ab4468884f109a313c8be8ae4909b05dc566482799fe307c59d8ad9109a306a3c2cc0d1672303c60082f118111ace49081950b46519c1ac44c3967e30ec61e8c1705e230da21ec43102a60d8c32c85a522160e0e26784cd18290d36baf864923590606245899d005e53f415a85672c5e0d2c2aa879b03020d340a883830cba130c9ee8a5f0cd2196446891c7113e25043378095087a110c34683a5a25a1e9a1c1d2610cba05442b3815306c61a341c1897323e60e944dc438394be234444f93dd0eea0e0c3378095087a110c22f46699672198e0858c00869b53f42cc899d005e53f42aa834c82a72abc59f8153182d117e60d8b3b2b8a2b621c1caa9155a2a5c55a868d164506062aa85672c5e0d6c1c181512bce130c52f88d5104e117c0d581810cb2025432ecbef02162cda32cca9902162aaa22fc5670aaa169422f834a8b4b2d1c29fc10b183d130e59f84898216305a22fc6810b2a3adc22f96f9180612245f8445f980a12245f94459a34a2cac6ad43838b320d36b6592a686972d341a3c10b18490ad6a7e802f133a122c15a90f32c5e159c3e387c9068e054446686eb2c5e43f449d91bf127e23d40a888cd0cba1a04566834b0d6632fc9c78cfe86970af455397f8868f304c5a68c41157a318c8c190fd0d06107c1b48777045244743348c54856b53f42d2853f29fa00bc4ce848b0ace1e5c3ca835b0f8e1f24b17845f068e0d2c1a6838308b21964a858f3109861eb415a46598f2e261c909819903e2596417088eb1d0e31f222cc99d29fa1f240a888cd0f8e0b6c4c380912a16579cb0e880f08b220c4ab390490cb21bac49f893b11ea46fc0cc8fb518a23c6c0db882d0cc62a9a375d6f50dd519666028785155e2b7449f884f02ed0e0e245899d29fa00bc2b3853f0f92117c0a888cd069a0d1c3e3962f05762afc1c187ad0cb2542c15a46598f2e1f1c3e485a10cb23ad255fc53f09162674a7e87c9005e159c22f8151119a1a043e3962f2ff22b9c39387a7127646fc55382bd159923366168c3b181a233497146638d02198c35a935b19d90ad626182b5055e19f40f287a71d0e24fc47388ed0bba2d1455a8c5718b2180c6264aa795524ab45554a5fa7ba14f232cc6af0c3e31f222fc53f29fa00bc4ce85670f2e1e443e387c92c5e1e041c293c723aa4f548d697af2e060b6c328865908be542cb658d13035252cc09283a92c4a00b41cf94bd0e4a1d0457d87a7127e239c52f8b47189e43ec55b4a5f95ce526c570445f8f920b6c3cb8aa708be1d3652f874c88b3100c22c842722ae01b489a4aa79f6a3dbc0b78e9294bf1a3c52f4aa39eea3ef229fd4fd005e267424585670f2e1f1c3e4962f0a7d2a6e7de81791d31117e3cb87950b42117a29fcc13169a30cc6208abd18c6319c20f84cf1536054429f88d111ce180c62a4a9b957a318c33187770d064f548d682db223a08a46ef8f5494bf2a6cbfc82bd14bd2a6e6168a9b18752a7e190831b16e6451a54dcc8b17f51d365758ae515b62b743a68ad494bf2af45568c8b154d1f8e5628adb15ba2b5426787e2933b53f42b684ea92ff4cd461f47e3ac6a5e9a38fcc2d1e5a2d1a38cd3512fc248e231fc36d169913ae27585478ade53f2275c63f18d200bc38c838912e6151c3c094fd09d65f9438f82b105a248dca6095c322ca4272275c63f186213ac31f802f0fc61c6208ac2e702291f8e6618c9f0d0259c4b7c47198c7e13ac38c8c68848712d432882430fc5250e25a91d5235a19443f1d46729e65cfa38ccc312e225f5c608436f86da0dbc54d463f89d61c6427587e30c7e24de1b8888f86da2cf231fc63f09d51f8e6618f9d26a11a261e58b1089d753f427586888f0b4b8cbec8cd489d713acbcb94fc89d700bca7e8567184e13ac2b38b3f25c65f1449d44eb89d60deca5c8c048e3f0b4434c973e8a8f00bca7e85470f0a1c7c634837b1862304426792e3083e24ec8df91f50a7d1e16a7e802f0e3e1e123d7c35b23051e162a3823718d230c460884cf25c6107c7a4471fa9fa00bc2a3871f06da2ce45a6889316791c7ea7e802f0a8e1b7636e871998262d347b38c328dbb0dc431fcb391e5a300a2a3c5470ace30fc2b38b3f184e31046028aaf2e02441a2a3c5470c7e1a262b38c3e8c7f0db42b38b3e8a8f08dc2a39683187d18ee34f967e8a8f159c31f8c410ace18ec2a3893b0fc24f249bb8b808c771f2c2b3863b0ccf4ddc52f8b7e8c7f159c602463b925243ac2a3d2e3184d13ae78f8c0489d357840fa826722460aba270cb7706d22b02261c69f056911ae5d88ba90e9a2e8219ecbb117662e942879401175900bea7e856d005d095e56c8b251675054e3f18c3681632cfc5928adc81372cfc5928c3904762b72017d4fd0ade02c40178bd302162cd2017c1530162026ca7e8257005e2e9419e8bc32d2a2f6a19ed4fd013602c40a98257005e2e94661810b166100be235833d0ef62e9426584c30ce21f2427085550ace469c5ca8be525fe2f8428781b5175e1a4c01744e18996159c5f28bbd0e26143c971893d116a13841d98be08987159c5f142578a8e2e9c5b2863f2ede2e8a0a9c0b1176e53f404d80b104ae18ec0a98bc3179e2f6c26192ac82a7) (ReplayFast.packedGroup 6 0x26dc8a58255050f309c1a68c2c84ab2bec218872f0f4e24f44a088e50fca06d4289858f04b209542c54259967e1c645a542558e5e137438a89a915fa316a0dacc650e3230f20bbc0850af206d46198c67169a31045db872b099e055431c8f0f2a7d02f6123808509160d2c2bc80bd08be19e42c3817706b609546168bf1184e0964375425588d6273c12a82e50c6e30ea05ec587017a19e41b981778ab226ea05ec4590985026e393836e810b0d2c04d8177017a15e4143852b06ea2e9c6138b3d1a3a02140aa8615186114ae1ba8d1d0a562a6459f8b2f16965ecc8e388dc8a57265c31f871b26a21222143c5790ce610844db8f4d050e0dec6138c3115b62ab4347866d23d643ca143c72f0ce610844db8f4d06f6265c2958a9916960a1c562452b89ba2ba47a98c3e89bb1cbc9bb871b12524d4487584dd15b902f604d81770696122c29585870af202f42708c27167a2e9c6188e6d02aa185634e90f68a571a5c210877b0f8a34740328fff257513862708b3f165e2d2c1b386370dc24d42270d51109c102f6253920b0d2e1084a3691d700061ca474683a9017a02842ad94f682ef05dc300434d967a108433d852b2e1e26dc6188ba71cda197c1a6452b967a2b6c2958c312c5e19645d3452b95b619ec3408b3d111e197c68487e7174e1eb43c0823722950a1e347852a82ef0a1c245834b0af2026c3338677084205dc4db866f18762d1c5d88a9d0c2919be34096f50cde2cfc5948b2e8cdf24ec9f6810b174a2c9c60b43698886042c59f8b471fa22cba0bbc5a52dea24fc4a0884f0fca0da454c8b3f158a29ac356817702e219ba356c16f0cdf163c2868b3a86d35bd449f884f02162aac1b4866b95b22aac6a38c1a8ccf161c3e9899706f614f461f8c6114d6054433381552d022ed2333c2db25be417229ed3d70e3e30ea143c34b0af2026c14384212e1e1cbcb17844302162cfc5a3872f08425c3c3408b29165e12560858442850f0a1c1ad8495169647b4a88449586b60db41b391ed165d0a1e24585870fa60d2c3978579013614f41bb8e1d1c36521424a84cf269a24a41438bdd176914f633d872f08421e0411b89b722962bec3d3893b0fc20a1c5a583898216308a143d3d70e3e199a04dc34b0eea122c1298579013619bc14386710f8a34746138b3d17e22ab44c8926106b60dd420e809518561a1c3358adb12e60e24365919326be10a415d97af02a230a429e81d1280e2342335c41d2b8a30a2143c66f0af20a1c2c3855d1862309c59e8bf1155a0dec38d97710cd602541be86ed1d46020c5d3466f8af2161c3378d1d28da02e46138bf106b62e9c56d841d02aa21cc2a0466f8af213b66188c27167a2fc4447871b0cd64bcc3f386ed0d1e2e9caf68ada8137122c12985790b0e3d7c04d44bb8976185456444bb8e5e1a3c88c8c8b174112565d486ad15b9026e245834b0af212544cb84bb0cde265c04d8e7f176a2aec46a971f05ca13b204dc72f0e363c849a8852b17521a1c04d466f932e0dec2c3855d0e9a19bc59f8b01166d1d362c3855d187e2ff473f8abb012a471c751824106fa020a337c72f0e363c849a8866d17e64e0c04a837d01063a8a24ac34b04a615e424a866f0d6754445978367169519be25d84e189c218fe61f8bb50c2b0b9431b44e18e5e4ddc38d892926a243ac5d487ab01620df405f9236892b08dc3d78579092a12ee59f8b3716022d2a24ad5ed046e1e0433a85790d2e4f1c8d6865b02a2106424a8ae90d1e25fa24ac72f0e3643dc3f18bf30d1e19acbd4436f974e2c9456d428786de1382129c34b091615e41298c2717e230b4330868104b218548fd92190dca1b8c61592e70476234456d88f5289a0a1cb964259927e24ec568894084a715e41a5848b139e094c24a93ed04b22ec461d8ab70c7e2fea12cc9cf27da1a04b7a825508d62ca449f822d17e6213c9998258892b1cbc1238255176230ec41784cf121212ec60f42558e5e1a04b7a846b127e25045928b2911ea1f944ca8bf329425cb424a82110b1616442888515035e4c62129c34b08be15e44e7962f04aa30ec55b8bfb06d24ba404a841d11a2213c3378ae523260aec12981d1189d19be3ba868f2b8a313a12ac48b0d025bd449f893b109e23d48df92fd06d219bcb968bf3266a18f412a8bf68cdf0aec8c9874c8cb30d7c8c0463f85ca396222fc5790696117c261cc2718622fc4616892725e647ea22fc579069611664e78e6f2dea24ec8df87e1269639fa221c25717490e96786953e86930d24826434d8e361bb2092c0291a0605ac0928f44817b02f42dc41b5846e3d2c0da82370f5d090e31f8c68836b3c7c11b878100c631a45a68c3318821c6c9bc8bff1baa318c9a5892923d246b40a8953e8303133c5b84069933a00bca7e82b50ace122cb17834b03022e541a68671112a06d43348115096a4bfc4a1880f00d23e2208ac41f0d1a1dd432e86590cde090c60a912d08be133cba983890d322f644678c1d11760452121c0950cde4ab4468889f08864f020dac781180a309c61e8c17186e054c28784cb04864bfc0da8c390d265eb43ae434d933a0ad40c0848b005e53f4b17834b0ace0d340a8845909861e143468ee5238e25041d286b302162d1a359d6fb02162d2222ccb6506c616940a98a5f11a2227c22c865c82a7054c5f9434d8ace)))) (q (q (ReplayFast.packedGroup 6 0x2d345a4868d2fb224f445a88bb11ca2d345a4897516761c4ca73932d2f0206b40d783ef03e502f63e286930e6902e65f98aaf113230e204ac069005e005c04281150172042c6128c21174a02f4397871506be025460b40bd8a2e161c16e8c2518422e9439797d918ea1c541af8257127e24f45f788ed11ca19dc21285530e9217cca1083e9183a0f2cb8c909f1c625afc60f40b9822a01a405c810b184a305c5658ba48173042c05e8017022a00bc0348c25174a1cbc59280b90aa6225460f92e312821f94b8a40b9974a00bc034872f04ae02e400b40bd802e1c8c08a802f00d2021428689b5184a1cbc3468257164a02e42a996c3112a0dd4738864f25c65ca449f8c1d115223b447a83cb29524624236862f03ca02b41c780be8173161c5f780bd183e347405c8374822b00bc0348587002e021408a858500ce144c1a38c7502162fba08ac069022a5d4c8e3894102164b8c6124115aa5600bc0348017010a0454244872302ca19c43e2946d24c24bec085815282cb05940bb84250aa65b0c9ec95ff2d8a0b6c29f84250aa65b0caff96c502ca4f64085898d15562b642a182bd1e6505de2c38e8f04a6042c5f781771555094e759837d021630946628c1e822b1c8c285850d184a305c08a87c528da336c97d81539556307444c8bee822b0594346850d1ce2193cb7a893f113e213c47a811517de10942a996c327b20d6caff96c50cd5045620d92150cc25cb421d8aab0576024433c83732f11026e7f681791d7101a60428668805f151c04d8153056a005c03494fd234e00bc2b380852c5e0d2c129865d022a10f2129c017165a543a0a9c2b5002e01a4a7e91a7005e159cb17815281370ad400b806929fa469c01780852c5e0d8a00bc017167a005c04d8b4a847b1234465409b84a6005c04d857b167e5d4c8e389330479094e04280171671090e8e788c9123618bc4804017810a026c1218c0318620db400b8c2f279224a48f48253184e3b94ba88151174e0e347b54017848630c41b6808509d6263c04d8c030e8a094c6138017185a4ac41c6839518522e9c12f8ada802f0db438d86830cbe1234bb49361002e2d8458a8401042206bc0d693ba84ab08bc9b1424384860e22129c57b0135090e1219377125247a4ba9810b2f3a026a121c0850cc5026e04d8b3d0136090c5a541f3a2e207ccb134243813602145a68b3925c624ec3f0823da6aa2d0a0f9c2132ac105de243889b242905561bf82752e6102febde86b4817b5bd44a087e5127e23d4454889f0d1a52846ad8e2b207647dc87c921507f600ec10880c90a2a4c6204dc09b010a13ac05f83772a22161c05e409b810a026c0aa834702ee24ec3f0810b26ee308a0bbd21925c6302a04dc0bf2a22026c04284eb02ee300c6198c310d1a4aaca108c2d0be612345b04177810a026c1a38389255605da05fc09b047a0214b4180be82ef1c6c9bb8aff125207cc60640bf817e05dc1218c11198630fa121c71b26ee4d4449481f3180902fe05f8c4082ab30cc6188c2b29764dda05fc2430dba31a204dc085017e05546198adb174e0dfc04d415584a605549bb425398d22ba45e58bb482ab24a4875810b02aa309205fc08505ce0e141a9815102ca02fc0bbcc03186630c449b8c26817f02fca9f91c7126625049bb8c1125c631a20aac72f25c61e9c3478ad6817f310426e8c3e810b160c042409b98622e9c9478ada812b133c1728155074902163008085091602fc2bc80950a2e10c4354846506961cbc04d8975167e2d2459d84cf12461c4c9a688d922424bb204dc48b06961cbc04280bf012a10c435484650136133c9a688d91232042c28b8c211316163c12a858a813715e424440958c02122c042809b017e15e40bb86970ef619c404a825284ab1c5431a40958e5e161c16e85170ab23914b488eb9012a133c9a688d902f2163a04acaaf012a2fca129cabd18ce2d346198bff18821cac289871525d2234446788e7117623941ed8749079217ccb468c552dba31720dad3ed14ba2cba0bbc58706f6265c05ec7d1017902fe042848b0b0e1f542bc82dd0a2e3934724834b017e309c6178c2d167a0e0c39386eb26ba24f205fc34b010a122c05f85870faa094c28b82dd0cee10842bc809b02ee26dc1ba80bd14ba0cf20bbc72f05b641dc0bb84cf269a236448c97330216308460f8715162d05debfc8c3a817f021424585870faa026c1bd8997017b161c16e85172155026e0da80650ef605dc05e8697010a02fc2109485233a15e404d842100ca1a5c8ce877b290a1cbc058828700ca1deca4284210d2e46743978494816302c45d440bf836a05dc05e80852c5e15e405f8bf1174e309c6178b3d083a0b941af81550e4e21b4b6d89e8817f095405f838f246d095612a8b3f050f2cbc5b58ac484ab095456e8ac906be12ea12ac72f0d1e2c945d08c8b175106d60bb80bd010a122c2c387d1036a4aec168857904aa138404dcc2f01362cf212ac4a724161a5c11b91d70e523a34136970c836b02f4042848b0b0e1f4425881770cea1a5c2bc855d09da394472981b52c66144c86e92c72d6502f605e842104aa5c3c2bc8177010a122c2c387d5050e1cbc1b48259a43a067c9ef425584aa15e40bb80bd010a0a1c12c95110a7a31845da8c3f2e3e29aa12ac57902ee02f433d8421010a122c2328781046e) (q (ReplayFast.packedGroup 6 0x3b4c0d387370e8a15fc2b5828709c620c41d285b901420fa4385830f1d86002ca74838904e2053c1314271a5ca09c21f4d2590e1a010496b83db838231ea1d2c195034e20c40cf82ef034a3c6c00b87370e8a138c0ee830f05d23b0c00581e129d209c497283899e5e0fdc435903683bb0bbc00b925903ba0be44e6816d1ec504160cf81951da606940d380170afe138c3b38765065e0c2419884ff020a042c0b68f7929d230042338ecc844b089492c86a705d20e22027c01715f2013a1cacc451896301c61a8c190e5a470426696c087134efc2f7414f829e1a9c43887630bdd053e39b8771029e5704284436d84223b5c73d8fc9065a0a3c9898401121d06b61af835317462ec42468baa82ef53a40bb408f8b122592027c0170ad6156414387d50e6e1f4c3c787930f2e1dec095804f231e38fc384808f03120494b54808b010206b479393ec835b0c5c3ea87370fa61e5c1b682a103590db63e987970faa38fc39b81ad1e4e0b6a0d6d4d91d0627340bc8d24811f013c68180170ad6156414387d5025638fc8c782eb237a1c2418b87d30ef615fc04781a91d7e542ca39933e811f005c2bf856b050e06ac047835f17462edc5d88ba9012a2eaa047c193002e15aca1e8ee9009e340c2ac82870faa04ac8c7870b0e6e1f4c3c787970afe06b463c808f284e561c8d18770811f31e4a1e8ee90c463ba43b88dd729c6094c94281f3011e2e0a0d6cee9062e1f5439b8e2f28560d8c3b88dd7284e06b21b1c7630bca3c120d6c2531d2e083c3a2877110e231442f58ef929b23a0c047c84b1a4a53bc357824d156d013e00b812b0ad6156414387d50e6e1f4c3c787930f2e1dec2bf84e30ece1d941978331011e013c01481ad1e0a010c1c185c728420404889836d0a9202041af8cab174a2ea426683628707010c014877b07ca01b41b78081101e0194889436f80520f942029169070611f21b6c287002e15ac3ea87670afe1f4c3cb87930f1e15640478765065e0cc402781ad1e0a010c014877b06da02040b5949d23e10db614380170ad61f543b3857f0fa61e5c3c9878f0ab2023c3b2832f0662013c0d68f050256138c6558adf07060db41b74383856e3a321b7c287002e15ac3e987970f261e3c2ac808f123a32ac2bf87d50ece1d941978331009e04ac39b877b09c60404b54854929b20d8c88e86e505925fe42668442835b5d940ce8287002e15ac3ea8331065e1d943b3812b0e6e1f4c3bd857f09c61324385870709fe1bfc8dc92d706425aa46288077010232ac51e8363050a0a84599891d1cb64fb40ed8211035a04dc1b4840126321f7caab8c84835b1d9c19681ac86c72b7c1b1835f17462edc5d88ba902f602521b1cadf06460d8c1b6d423020a0da42c4834c86d305e47504105821604121b1d6a90cfa0544599891d223a0b24bfc8ae10a76233c8e3885d12821e9c373810b1a622aaa027c12b0ef606a4b818ebf261a542c229844f00fe2b0c99f8447009e105ca3983d523e1023e14380170ad61f54198832f0eca1d9c09587d30ef615fc0d58165287a06240c994411216561c986808f1e0a4d5c8de90ed17d5023e39b870b09fe0c841b1808f27da16e413f823525ad0d8e0fa8e6325ad023e269873706c64b5cb109179011d0d8e12981c7038209fca7783c3223a2ac473482c915c25fe404a81d11551002e76b8f1d1f4e002c7d6435382f605d47ad434d82f23a7a082cf1d1f923fa408287ee86971e9421786f9068f02041a8816a86873a3c757433d87fa17a2177cf7302da3ee2173c37702d6020421742bd87fa147a15ac40509890a1e2c08016808b038c022845684eb156c75181731efd097e220919e84af389c48f4255a8323e0a129ce8b02e63da20f9c67b1ae906be1bb837b06a65ebc38482ef245906b63b38fc90eca3f342008d8b2eca1d440ce819903be05ac76b8f1d1f3e0204932820d0b5e39ea0bbcfe70f2e3f1a0b2c0591c3d054e34c939305a219c444a87c5095102fe02e805b0666340a05cc6771e810256246859111b623648df8342810b2c2c8a440698e62235a017c9792e35005e300802f00d2005c04a8085017e2cfc20f975311a247a445488d901721ee43998917158a1a440bb8b47091a11a41e5977b168902e65a481ad0f762d1a042c095005e01a400b8085017e059439187b90e66245c05c88a106b6054c1c693b525621224ba988d1109e042c3358c1e82a71ccc3dc891709125d4c46a922702162b6412a8ba481731ccc3dc87230b0e06bc1c693b525621edc9158e8f0cfa02e4267841f2ea62c4c0a941af8e661ee448b87230b0e05dc74781af2ea6234447682530a161dac2f9892d2ef607ca129d75323d2236446a922711a2227c20f91b30b1a07cc915837d033e204c5d08bb10cc210ec008816f1f2507ce5d78bf915c60d7c1728e7c835f2ea461d8bf315ba1de41af8683083608bc4528c39245630dc1be8b5b10de244a0bbc7b92519059605f8095005e01a400b93fb2a561cac0b2838d02ee1224ba9810b23d2307c46c81ad891a5c720bbd22f0912042c91983cb18390596a95810b182e1aac5d2415397f22ad42439136817f15ec04ac069012a2d3434680bf2fae2cfa05fc0bf012a2d34034802f002e2cec397850d022a2d1c44a80bd0aa62d1459b83cb23364bda08ac48d20f102fe0178069012a) (ReplayFast.packedGroup 6 0x1aa4271824704f610f419d848907fe1164992832d06da4dcc2c482110679116600b87430ad63c6c92d88af281e16249b8836c887b3b0c00b856b0aea00f43548eeb068e08441ff843d264a0cb4910443d9d863c6c9104383855e0ac4a8543698e8638ba082cfc3020a3f321b1c58902e23db21a3d37307050ace159922107050ace9108fac84ef1e0444e41cd8e862be4b5441059f4e3e7c41b8e7a810f0b2c910885716a6206c47140858ce6191c22e405385da4e8a01ec03d0aea005a027c26504ee196a01ec0170afe12c414384a90fa61c8c02780532f9600f471a867727a6021400b8af9036a021c1a18104810f062401e4053802e15fc01e8195095200f4a1e901f002e0a1c3e9879509623ba4095804f0312021cb6382c500a5021e3e981610e461cdc18b831b2ed61c2c1b1862280a70d0c73a403d8952021c0278287002e0bd421e8053009e021c49080e505ea12a41438017056600f4235950b00fe570c132827704e6110424b87d30faa019439b81cd10b2414c38592d728e60722159c4a900a6013c043892105ea0a1c00b857f0faa1cdc3e987950e46125c07284bd05660ad4220877102560a8c0d4838f060a0da436c409b8006365c6bd85cf1c89021e027828709520d1c00b828709521f540b087d30f2a1cdc3bd8053009e11641ba84a700ca01dc043808120a2117c2bf801709c612f495980c301d6067c4c392c9013604ec42d87bd02360a3ca4c4053809e014c17a80530952013c143834789ba10ba15ec70b09aa0d1a029c05309520a1c00b87d30f221f5439b8161016e3afc00b8053050e12a43ea804f0fa61e4439b8161016e3ad43ca857f15f2129cb0a8342816f09b44298e772eb1014e02780b7085e12a41438017087a02dc02784a90962005c3a289871d6a2484271809b00a61d9463e82110d5e311c2c4819d03323b0419684e110b5014e75a809b07fa261c4908dd31536110c10780530b1206740cc8ec122dd014e00b84e31d6a026c1fe84431242374c15e88c51182014c40b819711c6216a19ed6f1137e0cf205bc04f016e130c17a40b789520a1c00b80b7087b05843ea40b7850e12a43ea84c3009e10f43b296251f66005c27187c1188e13ac63b8fed042204ec27681a5034602da276c4ed006e3c8a05bcf851f6613ac7f6813b0352141405b443d8986013c14384a90faa1d1421e44bb8736418221ed6251546083c2218fb3002e138ca7d84eb087a069c0d28ec109d910f6b128aa3041e12eca8581a304e610f2276cfed1e4613863a99414816f3ecc78380b689773e14b128aa3041e3ecc22184e30352141478384bb09c202de505828f016e13ae2c4816d1f2102de7f08fed2c6202da270c88500a5130e254804f050e130c26ec7d31c6a19e433b95e68987005c2588737010212a414387d315f2129a25dc3fd07e24332029c44310623ef47f38fb51fda3b6c10783fd00a512c625482870fa912a62b58016894f1e443518374892b00dc902448b82f63cfa21ecf231d124d247de43e9887a0fa486983fb217d014e01a8052870705d47ab435386a60e0a244ceeb02da3e0223bc4771fca0fe47eb447787fa0fdc7ec443d87fa10f2221c1370276110a1b6c36d1f9111b63a196a888d711dc15a445f8256005a22ccaf9002d110e09c8fba887b0fdc1ff90c687d30fe420090c287bb5aa40da88791b150e96293852500e90b3e2e382ce87132be41bb4225871208921afcb4106be2eaa1c4c35f176212345d14383a9d23f1a1b6c16d1ef90da62f786a6812b40bc1b4836d091a164446d88d9237e43ac1c192ad012a2dba1c1cb852df62e021b6cb9d18be2db45ae94e686d340bc5b18b5f16ae2d74bc69494869b037c8a0427186da084409b83690802480c40e811b02f23992131c58904e106b674b82f929dd05ce09581a882d7459418b41059ef605cc74f404f802e15ac2ac816b009e0a1c00b856b0afe05ec082416b850e005c2b587d30f2e06b4027878f0f2605ac21f9005050e005c2b587d302a21f5439b877b0afe2be413188792d522d3459c8b3f168e2cec597867d255a107c266854119ca0f745628b4515a62a620b5c287002e15ac3e98199033e1f542bf834d01021cdc3bd8af902d6049426a81010ece14242e38382869b005c2b5857f04c608941a64263802e15fc2b58287020906b600b856b035a15620bbc35302ed06b60d68195009e005c143856b0fa61e3c3cb857f1d7e114c2278263032a3b4c14380170ad61f4c75f81a5034e1dec2bf838f07120894a74438989c63d6476b8f1d1f8e3f0c19d80f3019604bc1fb918703fe31fa19dc83109c63c747e38271025e140c187800a84e33d6476b8fc310123f120d6c0170ad6156400b804f050e15ac3e9857f035a04140d58ebf089e098e1a98225a0fe2d1a0d6c01702560a1c2b587d30f261e5c3bd857f035a3afc0d48ed3088e542c06c807f267e0a6ca3982331272478c0e28644835b005c02782870ad615fc0d58105969a2ce459f8b47012a2d02027c04f070a005c2b58559050e1f4c0278195033e3afc227857f035a04120a7cba5182e3004612841f0675041614380170ad61f4c3cb87d50ef61e3c39b804f033e065476985591d7e111c2278453034e15fc1c7930d020a053c16d918701c63c5c02285b90449053e0ca819f05de069478d8017071e))) (q (ReplayFast.packedGroup 6 0x4ac005803d048a19c4027819d033e021c2178375094e022c13e916523c6071418b4087807a1f1405f801715f25d9401487430256002c35484e32cba020407784d5024a129c8f8956716e608641999175101e43d4096947f2a020f0c18a8247086242b4043821104a6122c0698b092cfa0b2a043cef120ca57bc8038fb5006a031c10685cc809f00f412280170afe04ac005804f035224843e280bf2b86542c99f8699070607d49c9930d2379013e0058921048a005c57c803d03e60dd403282470f22069c3e286710ef604ac005827304ca589408288311f66013c5b9830505fe0c242818fef0392134c19680870d6e56fcad2805b25ad021e00b812b1d8600f435484e30db60f0c043404f802e00f412281f315f20dd40328265009e0416338877b0245013e0058017050e00f4095856b0afe09143bd81a703e62be41ba80652c4a2a8c1078f1b048e19c435484e310623ecc13186b72b4a013c0d9810510e231440434263802e0a1c01e800b025615ac2bf81a703e62be41ba8fb310625894551820f1e36091c35494cb07fe04144388c512441041600596251546083c00b812b0209094e76d8f231fb63fb406483f918fd091600b856b15f21d0c00582870d660ddc3e88245033e0b9c01081251c2638443a84245802e2be41bb81f380160bd20f1d20d212507761f28508836711141ce41ad9d52420482c8efb1d46083c0d94177826e04e47de41238d7603945784105865a589400b84e31f6613b427594fa811348dc9a99234810b1d1cae540538b8e1a4c0e6400b802e15d4005803d0abe1f242ac401d9dd250f407090952f99002e00b856b007a007436380531d1a002c35b8673002e0c343bd85750f1e0732029c0170ad6002c01e801d002e1adc339874315f20c343bd85750f8a1e3cb54805300ca203a029c67300da01ac02c909508ae189439f82712d51002e00b856b002e04ac005943d007a005c00e8053297e1f14084878f0ef6537c0b286c70d6e19cc04287431d1a15fc0ca831b0e16400428484bb0f650216a6f81e280a70074005943d1dd2059400b803d0d6e19cca139587297e048c3bd87c5212a569422b95e3046a189496b8e25261a4efa005c105007a007400b800b0256114c22386b70ce652fc3bd805327260e3c2f040538082222c32d95a5038e4c3430792d7005a17941d3400b802e04ac01e800b071e0e0a005c03d0ce6007435b80530ef61f1400b878f010a56943a1857f267e002cb3b85f107be40b4281400b802e00f4339801d0d6e014c3e280891d861b1c418857f0f2e1d0c3bd808502ee569457c84530aea10c4354828709c6189403581ff044e4dc489a925b0886091c17181ad06da002c2c4833c835b110c4188347035a49041638691056506b60bd847681131d0c30b8b730812496c3858508810b33dc8014053a97e005a00ec0530312014c2d8943d1dd200740f2803d050e005c2ba81dd010a12dc224843f1bae371ca2082a3297e1dec3e287970c4235dc8b2874315f206d404481f3071e50847318e79109606b41e48b910bbe2d120f9c0170b6252fc3cb8ee91aee2be40da8089038e45943ac803d0d52091403b819504a63a740d68d01190a2a62042c6730da6021434c869303fa00ac1e141dd8b623ba433980e1089e1b4c34c86930ab607f43cb83da80a7005c2b5803d00a607cc00b8287007a007402981dd0ce61f443bd85750f2e1e3c13186bb22ca09e43a18af907b909c61a792d884c715d433986471b561b4c0428e730d322be401497652ce60f0a0eec673089e36ac36986990d2652fc2ba879722ca56f403581fd15f25d92029c0170ad6014c082c0171d7e52fa029c0170ad6005c095844f002e114c2ba803d0ce61b4c2ad87970c9a192c34c82cd267e1e3c1a9801d22ca418c27181a90e862be41878305036a3fbc28181dd06da098c817401d802e04ac01e8673002e007434c86d30b5a12dc02994410cc9014e01e8673003a1a6436985ad00a607cc01e86730d321b4c21f8449089e16b42188287002e1f443bd85750f2e1e3c9c9883d2eca06d448e81e1020a21e42364053807a19cc00e86990da616b400b94bf007a19cc00e86990da6113c75f401d803a00f425b85ad00a651040f1c195062d014e00e85ad007a078c02981f38f8a0c32029c01d089e005c2ba81e3033a396c0cf803d096611242d682cd050e1f443cb878f147a0bbc27a887109de4dc429a83a703e6016c029827085df1dec01e86bb0ce6005c15181cc83c700f400e85ad002e078c3e294be83c7007422785ad050e3afc3e8401d803a16c401e8017032a52fc3e297c7062d007601e80170ad6078c0ce819f1062007418687c50f2e380451e8af904e332ac48e8ec3002e138c0da8317264a09c200ec1e3033e005c2b58575007a19cc3698dab0ab61e5c3c782bd15f2020400b85750c961934b2e8029003a444a0f1c0170ad615d401e82cd03c606a499f82ee83c7005c2b5857503c60bbe75f855a83c7005c57c81e285670e54159922106c5078e00b803d0ce61b4c2ba856b08a6156c3cb864d0c961e3c0bb87c5034e3b0c418837d09c610f40da833b05de4c940f1832d06da4dcc2c486db06790bbe24483ff036a005c2ba803d059a0a1c8138f1b05de5584085814e887b005c0d388310ad615d401e86730da6192c3268dab0862) (q (ReplayFast.packedGroup 6 0x156478285b9277e0da491b816b0c4e3a1c04a908f05f24092058c7370e461dbc0b08cad0f41014e07680170afe15ac091800b15f2014c33886790cee40241ba81b50686429a029c0ed002e02c40cf8cf1042e463c38586f90e862be42ba812501160234040812b2ad215fc2b581230ef6002c82882a106d2014c8ac93c528463c14b5b845d06863ada058c00b01da4a9c00b8af90e8604ac2bf856b0aea1604091800b01c603fc136867927521e8c37c803d0ab2463c92c82a5089e0df40d38f17008e1ae41348f1b1d920d4c1af8eeb04260ffc08d80b10c722eda08dc9df174502c6247916f2ac21c9c0a796df016103fe1ba81b51d9103b600b8af9002e1d0c09180ff06ea19e407685750236067c0928cf10116459413e41af8592318a08dc0ed00164a9a076c01715f203fc00b85750236067c076411b81fe0dd41398247002e15ac2ba800b1d4a54240ee81871eba04ac78d80d70016094c10780170afe15ac2ba858109c6046c41688570596078c00081b3035d077600582532a1203fc091837504ca09cc0328679048e005c3bd84e30d52095c0958f1b041e046c42b85f9275e0b2a08dc86510360c9c08d81dc82e31b5c36a84090d260f9207fc01715f2002c0f980170aea03fc0058aa503e6048c00b857f0ad615d476481b527521bc437c8559089e49640b891652f0505c61af822502e10a1e3a18f448247005c1c4812284eb0bf41a84123802e048c57c800b0d6642ba027d7e9009d09c62ad8aa484d309a412982712ec2421207fc19f01fe5972138c49d1f7d09a60bd8fbe84c71acc7644257ab864aec77a875c84a73ddc7df4245a00a07ca0fad329203907ce6ee817b02fe3a120f1cfbf254a02520b8cfeb02e23e3a0eec2f91e5507267cb8175215d071e0998c7e820b041483941b792ce36120d9c58902da3e4a0d7c137036d06b67b087f71db905ce145905f20660a4c7794105a0d63bcc83388091ee102261a48492808b1d9c316403d8ef601940718088801700f400586c30d7a005c2ba804502e604140c4842f092e1d0c57c837706ea5d542534105802e2be400b800b0ad601140b9892129c600f43648dcd020a05940738ee9287a01d4096818f03261b0c36684e306ea091c13382c5078e0fa47308e751d5a403c01a80cb24061fb440e87f902365654733410582e6011400580170ad624846e68105007a0a1c0d687c503e906b600b856b008a05cc490800b007a37340c794e3020a06ca0b9c0170afe15d401e800b0d861af40b98223035a048c3bd87c50f1e2dcc8ba874315f2014c0e6802907ca1c1ca3f41ad8016005c2b581731b9a00f42ba8045020a1af4b8188fb1d7e06bc6c74173802e15ac2ba803d00161b0c35e855b0ef61e3c0b981992ad207320b9c017007a002c2ba856b0ab61e3c3bd8045020a1b0c36686bd1d7e039c0c78ee902ca05cc16c85591d1a1d0c8c78317052e40020b9c0170ad6002c01e80450d9215d42ad8ebf1dd2063c0c98797020a55f42ac85b90e86463c717930d05d24efc1dd4045820a005c2bf856b0aea00f400586c30d921b3435e828709c6038c0ee8173044604aca2081a91e625d8487a824704c248dc1348431057a011485681c70ef61f14032834b242245d422a80ef02ba04b41f481e315be25dc5058035039208340d641c982f63e820e3c6bd0aea15ac79880e321ea011436186cd21de1f4439b875b28fe010c876891f09f2195c211870d05da5aa2022c55b0ef6019402241738016038c00b856b007a1b0c36686bd039205cc0dd81f30ef6071c12282572f59091600b856b039207cc01e87c5020a0a1c0fac3c1240d07ce0b980170ad6002c0c794e3020a00f40d9c6c9050e07cc3e841738392002c00b8105036605cc798976107825f2a0b9c03d0016005c2bf81dd020a05ca0d9c1c9007a002c00b857f03ba038c082856b0d920a1c3e881b303323cc416a81f31a060e920f9c70129ad06ce01e800b0d861b2435e80171dde1bcc73581b283bb493c99f41c9802e15fc2b5803d00161af40e4943d29c6063cbf1877b038e01142e485c70e0e1bf40ee41c9802e15ac2ba803d00161af42ad877b0f2e071c02280651e620e1a0e3c77b01c658b403297cc820b005c0ca819f15f2041475f837702463232082c00b020a0e3c0cf819501c658f413682f5071e002c08280e32c7a00f436186bd02461dec032808882475f8c00b4105833e06540828921032a041400b819f1d7e5f8a082c00b034a55a400b819f032a00f436186bd020a048c3bd81b3af5a0bd20d6c1ad018e032c7f341ad8fd231fc41a88831e52004c7a34123802e2be40cf81951da9041607197e30ef6022602296328017005c2ba800a810f071cb4f404f8bca183a005c01715f21d0c095803d0ad6013c0c48193032a002c24b837506ee0594774867500ca48dc3e287912f8e4c348c783171c5e1c2c1748693010e459484e84fd277e594c712408781c2099480096328017013c0ca81930312005c2b58af9007a021c00597c70f8a1acc13a400b801600f400b918f0df2022401e86a90016005c09581ad062e2be44c2916504f1021e0278195002e15ac005803d01c251048c786f9010e022633887a4810f013c00b81950ad60384a20918f02560ba418b803d0326022414380e128821f44a1386130e01013e00b8af90e86) (ReplayFast.packedGroup 6 0xc1d78e4a85ff000c6c58e0d0b9e35c217ec2c500161d1400192032992231c6ca82cb0a41098e1828e5e8413098c30e82091b4105060a091bb1b290bd601d80351a790bbe00183f707f238e2176c6fd0e06010414f830b29110b1609b92d2816f0b143e585870dfa1bd417780b705da39ac4e583ed0b2e0bd2176c00307520b143e586fd0dea0bbc05b85870eca20ec17682f580161d140018e451c7a002469342ef858a1f1c32a864305de0bd4735837b2a8e09f217ac2c50f8e0b9c177c00307520bb448f82c50f96161c3a282ef1cd64a0c87a809a85df0bb416287c70eca172c12c80030752247cae1883100161d1432585c706ee46444f29621036e55ac7278db12a6204dc4a242ed8b2e0b12173c32f04bd0b3e0018e4b07f2002c3a280031c96390c0048d2a859b474c50a42cb933e000a0e7c00b0e8a000c1d48e4b2866366c6da83f9027627c44aa8a510062073c92142c9a78e4c9a162c00b05890b1e00183a9286633f44ee42c580060ea4aa042bfa6560fb4005874500060ea472594331c6e476c6b142bd82c214b20bdce1102f6365a159d5c32a310a9e13997b0852f36046c58d0f19423662145c44f227d078e37e87070e121c0c37a818f03c509c64d78065086509a632a87090f6a0d641bb4141828204fc6c342638c3a373a12fd2cd06f5004e41a8883002509661398f0284af0844104868b1b650956769958b02ea3592129c0650155089637e864b0b8e1bd43b585bb0ede104c2be8cf32e7e4c8a0facd73189107ce42f8cfd1565078e0b2819325b507762e3861f1d0e393a0e6c12b0b0906ce2bd87d0835b545407c8ed881db192c32180ec8357171c3eb8e872ddd061e1368432829f192c321814f0da105fe02f805d212905c6960900282d7366c0b681791afe5d84695415382a6361c0998d4c82a704c409e8d52829f12b436a411ba16a162485b410b89be56aa076c4f701d903fe00183a92bce587448f40ed8c2e14ca05fc79b23c1008e43c8d0f02fe362a010c0e92281006e011801b004208e49c240b183ea3b2204ac40b097d0236227950481170fbc1fc8e3080a711e480f40198002004200bd15107c9002e00b8af9011a0624045800b06ea07cc029809500321d8400b808b06ea15d404681890ad6002caf392ef04e1006604581b506ea02340cc819f0312005c2bf856b0aea002c0f983752eca00a44078f3101025874b2e806d00b24b5c81691f125aa0064782906107ca1b5c9d88ab0812b02340c480530116002cab38375101e07ca019c2070065023600b8af9011a022c00583750161023600b856b00a65b1c00b8af9001603fc045c0170aea002c046825901160d042b5857f01da019433c950f02c2156439b87230ed61a8c0148095017e369c6a4959f08f902fe00b85750016023412c80ed00a65d94a804095802e022c39b80ed0aea002c046877b04b2019439181012cb9023600b8af901da062400b856b0aea002c1bb82708117046c005801700a603b40c48af9012a042c03286790ef615d4bb280290e86559c5b9819f017e06742bf96b30f321a8c0e6808d01164edc0b5822302a60b7c16782a107ca053a0b5c0ed0312014c04a800b002e2be408586790e86046c2ba96b30f321a8c04597652a0209f20a9c743246e39cc1f281fd029f51fc38591e28237002c0768189012a07ca085c37703e5025600b857501da014c57c976500521d0cab38b73033e02fc0cc81890afe15ac2c0800b010243d496b902d23e22a7c0a68f0507ca41842e3920f0bce042c3bd9113012a5d843fd825f0f325fcc56f874f1971025602980ed0016005c2c0856b0312067c57c956703321d0c05f8575005202048168a9f029a2dcc2bf976525ae3c141f2920f021647c410c81df21ea0f0c2f39061025a19ecb2e80ef033a138c3d19005007a20c40b883e9012a169456690bb18fe0afc9b94095812a3f3a085c3770d662a9484b900525aa2b7a04ac09505f63e8a076c0170ad615d4029800b15f203b40c9819502160cbca208dcd02ca03a40708f1302361dec33c8d770e460d040b08559261a16e409293571e0a444c8de839b08b9049638592d7010e478a08dc0e106ee1acc12a410b81da014c00b856b2f8d03b609280170aea2be4005811b01da0d042b585810afe19e4a8781610ab21d0c391876b00a60cc419780650ef64a9c0c3827304ca114c0508447013e3d7432d913d1e0a042c02f861925ae5784353410b80a60cc419780170e86002c3b5913d254e15ac2718ac302164afa092c0ed002e1d0c57c811b0e46002c2b586792a1e05843b5861b0aea0d042bf855902a6014c198832f09c64a9c3c684530142113c95f913d1eba042e0d681b312fa042c4e040ed802e2be42bf856b00a6002c5b99567264a03b426292a71eba049413695d9190e1692076c0532ace2dcc00b8af9023615fc2b585750016053c032877b254e3a9413687fb0ab21a4c22780ec829f005c2b58053264a2be42ba800b11f60bd42ac844f06a60496764835f0366407208dc00b06ee098a076d5a90dad02c60da825480a7005c00581230aea15ac0588053032a463c37c87431dd2063c57c943d01da0dd40da82a71d361e7c338862881db048c00580170aea15ac0588053032a463c37c86790f3a3ba40c782eb05d21c2ca1e8193031206ac2bf85812ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x194c32185c70b961724367800902c2026cbb9810b14fa29fc4c18def2c420a7cbb08f3d08ba31ac721410b80064a5c6da4013800a004c2d381610822155a04dc7690d161d9c005809a802700242e385c9000a0584bb987690ece192c32186cf0d16002c00183a90026214c176898310be29f204dc0030752217c5384013800a1da43b3864b0c861b3c00586fd0e0e1c0c2e385cb0dea37bc543895f13060c2c10c962104c602ec08140098b26001600982bf0666001400981411cd61bd437e876f0012000c1d486430b8e026c2ff89931366104c03581ff138623bc21880f9001e0a8c0e98e330216391204dc797061900160098e6b0136264c110800500161d140018e451bee36c426f811281370014004800b00060ea4112408b80060ea432986432da100be17a829f1b85001e10282031b9d001600981411cd61bd437e876f0012002c00183a90caa190c2e380072a8e37b40028993136615f414581ff138609ec21882df13ae27dc4f889470ba20ec409389aa800b00bc0098e6b0dea1bf43b78f0b0dea1bf4009876f1cd61b2415d95471bda17cc0a0800900161d141238065013600141658d8702263602002c2ef0062553404580f3021a20444068839000a082c43a4005800a1fa204dc5c7170e2e245b48b8b171a1c7433f402f85de004c73595471bda002415b8209005e026c4bd82fc805f36546b282cb005d026e15b800b2a9a03cc8b04007802639ac37a86fd0ede19543218797000e264c2be828b0442347a003c6f50dfa004c3b787970012000c1d486530c865b4437a86fd00261dbc3cb80091cd6172c2b082690862026c153800681371b243e940078016004c16f803105de0824003809a85bf0b2c4d0400784120bbc005874500065534045800709be37d412d94790ebd026e00981410012002c4cc809a852f088c366960084b3541c14b8002844b247c2ff832c811736bc2c48dac80270b9c6cb82e70016000c1d486530c86004c23082fe80c3265c1a4401385ce00241628061044a0c9c07c80e50c86004c93787650016587434582a303a6022c32a87090c8609ec18282231af21b3416f8e4f068e0e2c4d68a0880271d9400980030752194c321846104af002c17f40138062002c2e385cb01ca03e4bb082592c3a43d415182470862074c6e2808b1c9e004c4308a530bf62942009c0030752139412b87e9002636c21a3ca4b253e35b2193ce5105cf002c193876505ce01943cb87c5059e0d1a1a4c0031a36369464e8e16868f073c50c8a1113d626b49f843278c860b9c193950e85cf0894004830c844b0b9c728876500c208941a38d96844b002c3668224868f0b9c72887650062002c0018e451af637841fc84df04ae25544b043418062000c1d48dc501161fa4948880d1356518468640cf806236140678d0e85cf018400586fd0caa1c2432186f505ce019419383570f3e34743b288f1039e0b3c187432780ca0024030827100161bf42e586f50f2e3c0c3b5857d058d0bfeaaf800285cf00242b084310ab6018413886550e120b9c1ab828307c2540c2be832725a10a0e0018d8b1c1a35c468d84df05050b9e004855b00c209c417382ff064f15ec6bc42ff8caa190c3458d1e85cf1bf437a876b0afa0b9a04dc00b0e8a0bfc001406180c217fc03080030752247c0048bf480c3026c004800b066636343b28061036f151400183a90ca6190c186855900ca3a34a75880e80c30adc6c685451b521fcc17782c50dfa192c38387030dea0c342ac80651d1a203ca8582cf010201ac193830f00c200d407790fd04c6279481e81b72aaa041c4d68a188137026c004800b066636343b2834103d3000c1d486530c86172c1a18ec5064a11740f443438fe61954384835705de000c1d485c7051a01942b08a1b141210c43a580312aaa55342fd89ad000d0d0600483331b1a1e5c04d833b8ac202bc7464333801253f2196c0032d9a293a193cd2f1a7e16246a042cf8b963c0a04dcdb901361d94004800b0caa1c241678357039e1a2c187c6550c8609ec14642cf8f2e156c2bd87d2856f00c46c980d71b09026e6c680090016000c1d49433149d002604d80090dea1bf4187425f800626c44de83b31389026e00485a10135089672292e11c9d026e00480030752165404d800b0e8a1bf432185c70dea1dac92882cf044a5d7c2be82272646051412f92a3259a0adc4cb808b1c0a38346ab909923b50c3e2d0876e859f121400586fd0c86171c37a876b24a217cc2be822726464a8c25a84b912ba35ac4ac895312a21cc41e5841b0bb502de4ad89570766254204dc0090b0e1d142ca809a8117022c0014009816e002415fce6b0016404207fd50700060ea4329864308ba36dc6d28a2d13da07444ed400981fe0afc34592d10f8e161c05b80092a0e265a15fc58701fe1d94167400985de002c3a280031c1a38240048d1a81ff1a2c07f41cf9c1a4b8470b40ff857e073c05b80fe860b003c00183a91c2e36946ab9099041a337207fc08125a2000c1d4865301fe038c2cb94f681ff1954321827b0b2e03fa15fc1cf25a21f2c3e380b70b0e1a2c15f42ff9b2a0eac6b242bf8e8a0bfc32a870906ae002c00183a90b8e2e6c50d8a090bea1d2c47e8e46839f192c32185c70eca0c1407c81cf24ee1b5415f9322839f1d942c381ce860b1d142c387651b36) (q (ReplayFast.packedGroup 6 0x1b4035909503b61b4c05787970152095418781ce815f190c32580652c5a0014055806b00da42543698def05ae000a024c599009102762e386d5016e187c04e400d800639040068d288103366c0be8d2a8093050405780490b2e03e412a80050b96020476280ef115610240178165021903be002864b0c861282040c0050006192c32185c70daa187ca918def1c8e137c52a4049815e042c5c780ef0b2e02042e58ec51b36392c7218e1b02260122040c0b70d1602020c8c0050b8e32f2040c081000a1954ab38938821702bc32a870904aa0d5c0818597000a192c321810b2ad212840b2c00519ed042e002864b0c86171c36a810b0c3e073c04f8def06c9057e0ff82ab22ed02be2cb80af02833a34009410b800a192c32185c70daa187c08540b7800a192c32185c70daa187c6f7899b18bd02be00980af08620b141778587000a000c1d4864b0c86171c36a861f1bde317c4cd868b016e0c2c0dc8141007227446ce8dca828300142e3864b0c861b5430f8def056e015c45884a31c8502de2c3856d0ad600142e3861f0b9226741f595231ada298a009c5670abd001600980050016000c1d481410b32168c48f80b68283004c0b28004802700140af819102820b24002801301d2002c3a280031c8a3844a208df71cd615f417b8de08323004c2d18004828300140a0815f9bae004a0a0c141002639ac4c9806f000a03a49234141800a004c074815e819f000c1d48e111bee393c6d897f528ad004e00982c9000a1bf437a80cf0322004c0a08209059200140e987630caa190c2e594271dd209fc0ed81b683a7004c10482c9019e00140a586fd0c96190c37a876d0daa4a0c0dd40cf8412033a0a0c0130592001437e86f50b56033c0a08191ae8e27243b641418592004c00285ab0016195432185cb284e3ba413f81db032203fa067c0051b9a1da432586430ece1b3c6f78643000a002c32a85cb284e3ba413f81db03a5004e0a080050dea1bf4009876f0b6239ac067943d1395033e00986f50dfa1dbc00285b11dd260044c440138432093c3b2800500060ea448f800b0b8e033c485943d0f96004c7278a19253e17d41d98a2e849f394410cc219000a16c4112c0030752194c321944117d6095a0c8c2c9000a002c32a870903220d44187421984321bf437a876b000a50f416942198b3200120bbc6fd0e0605da104c59f000905de0c9818f2911033e00183a9123e190c32586d3001605da004c00313ee27c41d989ec800b00140678009001655e43aa41f3841655ea05ac0030752171c42f80b4800b001434587670ed2002c00183a910be28620e5d5070006386c72a8d2b194236d2089ce1b05f636d2067c0cf1b2e033c00281f30b9608240f082470396044c3b187590012190c937800b026e000c4a68a1914220ec46f0825b20550826005800902261d520f9c0090412044e00480050ed2033c34581b6819f095c089844f00121954321827f000a08643b185cb03c234541a480cf0f8a265a067c1f30b96002432a864304ae044c227827f03c237b400282190ec61d64067800b000608944fb83b113e1086600481f30caa190c12b8113089e09fc37e85cb0dea1db4bd886430caa09fc6f68d37153107ce00486550c86095c089844f04fe00143b387690139044e15b80050016000c1d4864b0c8607cc10c87630da620ec3ac824f22ca089450e8003075200143b1883b00120adc3a293ff022651a401c915e84b7171c8fc424f80060ea40f9800504321d8c3ac883b0c86192c3698009056e37b4112c00b0e8a268c4a38df922da366210cc00903e6082600586fd0dea40443b641f38d1600143b487671bde36e400581d380060ea442f8a7e836f1954321827b00060ea47088de11c9e36c4bfa908a82ef55ac00941618496093c688410b9bde004a04ec2cf0215002604e8009000a004400183a90dfa194c32186f502c21ec43ee94eb0afa09b40bb876d0d9a16cca2382e082ef10442ab84b510a5058600485c70b9200140089773013a00bc00581b70ece1d8c69d856902c23f7ca2381d3300a42940bb41d380ca2254170417780060dec1238d971c7a05dc693900f0062560a05bc0b70005027600485c70b92001400897730e8a000c6cb8e331bc200c401d83ef036e1d9c04e8df6836f00247284161800a166c00481418016000c1d4891f05fd004e0018a5514fe0ecc51840118a460582004c0130f2e001400485a702c212141ad850b0016050403180110f7e29d453f8a910b1624ac95a41418282171c90c8a7d14e62984545858b0e5e1c5c9a74141927625043f087e50b1629e204dc2730865004e37e86f500261db4aa380130016512c4f540098026026c37e86f500121db400285a90f2e0cea089cdf31b9e1abc6fc409b8c86192c00486d3000a1bf437a80130eda16a40b0800b0136004450e409b8dfa1bd400980090eda1e5c321864b0da6337c0024009800a1d8c0a08113013600240db41418c96190c2e3957904421b54b4741138016004c00287630136171c2e4800902c25dcc017810d8006366c7218db51afe37ec10593ab04b5026e0028763082a192c32186d523fe002415e4013800a002c37e86f50ece0534009809b021a253c6a7410da00a1da4345876702171954321827d00060ea40f9409b802600143b4868b0ece002c00183a90c96) (ReplayFast.packedGroup 6 0x1c2438185c70b921bd4a0192dc805f000c0048e331c8a003c02c87c300c6192c32184df005e022c36980091c6638f400183a9123e020406e80e31a864894a8a84671471022e0048e450006137c1d4891f001a02062e38081144e293452c848314a502060048ed921ea5452017c0091c8a000c26f83a9123e016432585c7242e158c2b28167005e33d41bc951504da43d40068f3680e3171c2e485630aca0faa02cc009000a0772020c0050b8e187c00480031c8a393c26f8048805f002400185c702f6137c67a400f9ca20026004805b001e01640ab802e801f002402d805f000a003c29a802f8012008e0058d6b000a05fc021803f0b8e25644b1895b12ba17dc6b6400f800a00240bf80430082017c2e585970b261654360800f1bde008c05a8e551c363b14040952280471654002800902fe165c2c9805f0d82003c6f780430082601405a400f9ad600140bf8043007e171c4e389d313aa4af46b6400d800a241a004c023001a063c0048dcd2ad1003600780710046001432186f50016003401780650f3e0c9421982970d9a37b4a9189d71c2e36cc1288d28805f00340048023000a388c0068023001e01c4017957903950116075809a805f0024138400d8012008c007800b00e2001400183a90b8e00bc0328325008a3a3412c808b1bda04dc4fa89fd13ee27e44f685f7246255640a1820b0019022e19280050446559c16c90fd0131011603283250c861bd43cf800b000a000c1d485c71e62066c0228ded2ad227f44fb89f928b21d2c2fb9554808b01141a1402f8012008c00780710b9600bc762808a805f000c1d4883b001600142e3802f1bda251c4fa89ff13fa27dc4fc874b0bee5cd401881371b6607cc6fc402f801603bc02294fd061a07a2007c0230012003c073831c801f003c01786fd00ca1c1c37a8b4f06e9026e20888d2805f003c3cb80650046026c0c388330012002c03886550e12171c2e5802f06ea0d6414e809d000a1bf4381945926e24faca44409d800a000c2e3899b1512295c26f890c805f002401180710136061c0078797016e0194075883300161bf4325865504460274176963d0d2a0ae423d802f029a10d2017c8670aa60bfa007c37b00120c340388023300a002400580a905a240f404d81870d620b5412386cd106615a401780af115a04b40a3814d001e040c06093ad0fd102be16285610862366c018834125220302054c0050fae02da04dc005001601c4325864301361e5c250409b801201c4011809b01160014005864b0caa190cbb080a90d9e4dec1aa40a980065034bb09805000a548c4298d991c8235f46d98d451bf248fc01a820b2755026e011800904da022a038c023000a0dac038857d0b8e07642ea80090016458c6c6819a81330a3407f4023801202a40118061a84e05aa011c0610136190c032864b015e03b436980990866008c68a834902c22762076c0650b960502057c0050b8e187c04c8152813701843cb8009000a02a432586430136185c07686d10d82053c0b8409b8f2e001400580ae80c3026c05480610012001432586430212185ca1a810b0da615fc0c4808d02ed042e002864b0caa190c2e390952b52088410d8ded024609eca1485750afe27fc4eb89e313de1b7c4f941098136018400480050b8e187c0c4855b0af61f346bf810d02ea386a04dc0610152001432586430016026c30b8108813700142e3861f077e043204cc5cb03c10186054810b01320024002864b0c86172c04d87d70c2e1b4c03081e103be540ca27844f011a15c42ae40618c86192c369865504f610cc0308d1482a7001432a864304f6002ca918de31c2e36cc9f8824b13ad026e002864b0c861b440d540998152042c00486fd0e12059404c8199033e0c6a04cc0090152042c0b28b990ad2001400586fd0c961c1c38487030c861bd40be81910da603b404d800f02a654e408192db00ee174c0af84310fd2497404c8d0f2b6e342a0c8c10d000a0efa0bec00900160434054864b0caa190c1bd827d02fa09c4369417d800a1f34a9180192a4a27ea0b2c005001604343258643029a1f5c30b8534821b001432586430da255b2085c0050152105484a821b0012171c30f80ed2b52400a054c10d001200142e581650152042c032822502f905ae0c481e2815305940868009000a172c0b58065015205f600581e11bda27c44fe89f72f1a26b472340a980120434384816b00ca0594167800b0152192c32a864302fa1b4c1388d15069209d4187417d800a19543ea81cf2b4e0c3a0b5c16501520434004830d0caa1c241ab85610862001432586430fae1b4c138827f07c20a0a0b2c10d0b96042c0328141af6205946f68113801627aa085c0a90012042c2ad410d815200246d48797021700140d940a98c96190c08586d10151042e00480050016192c32185c70c3e1b54138864b0c8600142e3861f0daa1954934822104fa0b1a004c595001102de002816b2ad900262c980088153001400183a928660124b77409d84461bf438387090e061bd418393eb25b5012600285c718e20642004c5990b2e012432186f50f3e1554054809d300a019405b8008815f171c30f956c80130024057944a816f190c37a816b0f3d02be002864b0c8605943679212813b190c03280050c960272054c55500ca001432587090c86172caf3962d0156))) (q (ReplayFast.packedGroup 6 0xffc1fd83f520e6419c83591e50c0a0e6c01841b7a09a07d47db806b00e601bc8a390330072089c83e8e95036e08240d2819f034e3cd47b88ef304360ffc20083fb07ea41cc83b906720d606e627981b8843703340ff806b00e607843ef8093024e1ffc83984312b8e119425f42099f6e04c41838f34836f07d47db8e95043e402c035807300de451c81981bf03fe417c1048ef3036e068c79a41b783fe01ac039806f228e089c10f900b206606fc0fa8fb71d2a417c1048ef3019a41f409881b720ee53e440e8edf043306747b841b782623a54066807300de07843be81b703610826066903300f256744018843291907d60f08ee883e707846f48d2d000641ea0f4c41319d1078e06680c71d2a4f3c77941e1802641ea0eec025074253da0edc07303fe0f8c1cb932e83b31e0c2018ef3299e11944f341d3abae419a0e7c58727e5072eae18ef2837311d420141b7a73e20a20d9d59f00564c0a0d6c3fd07e20fdc83b906b20ce12042798402835737a4072844b0215000e14c84332a1a023433a8002833728840c8c36113d500d61bf8a22803f01e401a80cd003e53220c3c28f002d0606286817a82ff1ee4a6e417d8aaa12d4b9f92ff2c561b5c349959f081e0094312806b22690426338877b234e1554b9f810925fd05ee8e387e5117e54fc2c7858b1a0a48020bac81d051e201407a416b834a48aa031c41f0301015e02b8a690e562a4a02fc67500c5004e02f80130aa205a60058a1480bf15bc00580130aaa05ec2b5816902d6017c2b6817514665a54512405f8ada15ac02f4169946e296c0b48a930ad629a499e8a8482d31f24391816882f7002c1e68a1d002615540058a0d0d02002c20e933502ef15ac509416b94221ce439187c702d628320baca11143e284c99e8a1882e328440b5c507143105a639c85071509059e34083b311bd006e12280b08027165400940038006006a0b2c00304ed05860018c9882bf000c68b41578006344a0aac0030855054e001842c829f000c7ff414380065aa20a0c003200104ee001922c825b000c8b3412380063ce2086c00304d5042e00197cc8213000cbd641038006444a080c00309e103fe00191d681f3000ca5a40ef80064142076c0032285038600196b4819f000ca4240c18006530205bc0031ba902d60019584815f000c14d40a98006040204ec0030611026e00194e48133000c280408b800650e2040c00308a101c6001916a80cb000c281406380064532030c0030cb50166001870c8027004c02c80610a9e2852030c56f00b2288402c801300c22844266935900c652442b58a6480c7165c87f872d00c619cca6d8a1a80c752442b6856b14c645cc51d406180b2288a02fca391986292a02dc7a724321cbc53040598b0e15ac4ce40578e4e329a029c00309a101364f2804986fe2802021cd03050d01063478c92807f1a3c0aa4031934e1b5a017c5a300a5008e0998328803f00d4818401d8ce62f1a00bc0c724c5003e10b9228801b04dc904400987e60f4a003c71d1619001610585bc8007001c001801f00c1000e00e80050012393c00183a90fba247c2188e45000e194c32185c70b92010426f813b274a005c719800f0d9a00fc6e0804c800b000c1d48009123e0014006401d803e00740048e4f00063914003800509be01640118d27086e38f4074944121ca002c52b40238012393c722800309be016409d8041000a0fe400393d301c257a4ae18065242e35ec6a180350046003c36694411bc201348728df70422333c6598e9116024eea011c00701c2002432586430b961b4ca208ec5214a033a00ec01f0012007469380050006008c21b800d1c79008e0048e450006137c0058a26803b00142e3861f0e06001c325801c803f001c0048a7a800f001c02d805f005e001429a8022800f00246cb8031000e00bc002800307520b74adc937109c6010c02b80750822247c01780050b8e00249b880491c9e07d471e8003003e002c4a483b3090e10dc51f82b31a4d015e00180090092393c1fd812d029a051c6fb8d5f01e2084c63f401f80160014001801f1465010e0038057005e001400493710092393c005804280af0024003802f000a4dc40248e4f00060ea437e87070e061bd46608ec72fe9012600283128087171caa4403f8012000c02495ab0d9a08446f0401f87662a02003c0091c8a000c26f8003001200bc00285c7000e07d42ff8d971c8a20cc7198399007604fc0188e5107f601243668de10422015c44b887d0772007c27193bb0bee0f4200fc007001200bc00285c703ea17fc722883319524a6428981ad14ad001e00380091c9d001e004800500060ea4003891f001b0f147284007800a001c1e2800e800f00bc00280090bfe113417785c7000617246cb8e451c7a00c409f84371a4e003400f960508120c54271836b2b523724003833c801b0034129401f801200bcb788d971c8a04fc01886fd0e0e00fc6528509035a007a01fc02f000a3124b7880091976000c65b84371a4e1c4494c80f9242e4bd4658402f805e00fc2cd8022807f00bc031800900060ea448f8043007e35ac94c825e805f00bc0048b950b3a002401786f502d20102017c02f00c700242ce8e5080b300142e38c6e805f003c2d0800f00b21f0c031802f00e2022c036800900060ea448f8e450006137c040408b8dfa) (q (ReplayFast.packedGroup 6 0x544a8480c727a20174348846500623edca3081512a12015479a80f300fa02b46f288291056208c92e815902b614dc266806b263641ccad1975b0356495474a88d11be25bf48ec406b83c214142c2840302d650bcbad405580623edc02a8829102e013a02ac03100aa3eda02ec0311f6e4c743ff882900ab0544063950927a1013e0988ede8063064c0ca8ef320be00c481982af05262b32018c031009e01ac83b403180aa0a14018818f1e6a06247b880f703263bcc02e9077026a139c835840520e6533c773405d80da0784963405583263bcc0c48f71003e013c83b805d03fa175c0358411081a101c02a406b8062138c0f0919480bb013c83b803109c6063c79a81891ee203dc0c98ef3006e078401581bd03f25dcc835919500fa1044206907320ce04741cc930a80ab41ac839906707321262027c1891ee2063c79a80f7026a455401884e3031e3cd4273906b026a06247b881931de6007c0f0880500aa50f407b8195009e4e0408b8819104a161429b800b12e10156779846508ea279ca679072809f00ac0fc83e6806306247b881931de601f40c78f3501ee065482f805520ee360c40e8805006241cca67811d2b3a03d4059906b20660a14232805d00d6013c0c48f71031e3cd407b805520ee360c40e880503263bcc0189073299e065482f807d01ea0a1402e858103c22594059848d0dae2be40d7406b88120f6483e946f29f2402a02ec1891ee2063c79a80f700aa41dc6c1881903c200c4839896503263bcc40e880500fa533c059848708ca0474835888303b250f4833907707c60e5cbad8dbc806306247b88055006241da02ac18f1e6a06247b8819520be064c779801f03c2142c0a5805d00d61214074807528b640cc157829312de25ac19b85750afe202c4b689690016534402a406b8296007c0f0806b023e13cc7ef406b832641cca67818f1e6a3bcc83581bf07e20b0202ec411081a101c0824031831e3cd407b8d831032203407481510a1607840dd9441287a41340f9924500aa41ec82e975b089249f4a56894b0d2e02fc368401f80ba41dc00f8f7100620c8c0ff81991e6a02240788221010a41f202ec06f00e6078429a803100ba3cd407881ff0e8a01aa02ec05d03c213eca23401f803e029a035cf350266572200fc06b003e024c055c44f20f5024e02e809320e607842c4907709e6511a049c1e129f901fe03f8441069a03046df406b803e10c40a880311d2a07d47db8ebd027a37c492e882b22b9007e02e803100d601cc0f08093008e3bcc0fa801f08ea12fa00fcfb7018e04f40a881ff00d601cc8398127003e02ac2329486803f3edc74a8ebd003d02ae7db80ab014a00941f184e3035a141479a41ad818e04f407b8b09092a2074a45831f20ba09cc805412787ee074a049c06f00d6078404981bb1f6d024e02e81e108e241cc0ff81a31e6a06b4049405d80ba029e0fa8fb680bb06dc835803b006207fc09e81271d2a4b2c066805d20e60fc49ba405d80e60174035806f03fe00c483580a7036e3dc40938e952596079c77981e11d9d079e066813d03c207b483984bf03ce11943ab907c83db0fc400f41e78076078425f84c708ca4fd44f388030fda38a41f790772d6e419a093d07b03ce01cc0f08de9000615d483994fd0b12049a0f3c0a703c215620dbc199014e41ac03590f5036e06247db41b79d2a3cd40f080cd036e3cd400594a483c7068c77940a7814e41ea0dbc4e309ce049ea239076814f41ac01d803103fe029c74a81271f6e063c79a8133036e41cca6383f12406062440e8f7101ee127a0dbc031024e3edc0c78f350266029c74a906b0892419c0c48f7101ee06dc06281931de506de1f7803b03fe0784901881d2836046483b84e3288d049e0538e95086241ac01d803103fe04f4066812720e6112483383ef0efa4052093d06b00760fc4093946b1ee21ffc0db95c70397067477941b7833a4c6a053c43120d600ec01881ff089e114c839906707ee072c7db813d01aa029c0db87df2016119498d883f0442085499f90330bb20a140f641cba0d600c40c78f35026606fc0db8193299d06fe0c9931a814f41ac1cc83f7007600c40ff806f00d601cc09e80d51f4a1f7c441883f2d1641f46749033037e06dc232931b267e0a1405341b780760fdc0ff87df111a56ac037807303c22084b1488452ef9029e0ff81e6806301bc0358073209a451c10f82272066402c83e81bf03ea3edc0db8031014e41cc0f1906b039610c483d845320ce41c41cc83b711122204423888d28e2565c1428465267e4c6a0e5d073044e00c4035807300de451c81981ff00d643d47b8813701aa00e43ef87ff023a072a0f1d04d044e06dc018806b00e601bc8a39033007207d47db80a720e603540ff81e303c2002ca64858920ee13cc2ab41e380d6017403981e1026204fc79a9077257e4e32053c1b700e60784053808d20f5029e826821f044e06dc0d5907120ce00c40fa8fb720fa01ac039806f228e40cc0f08465014e131c21881e320d60e6499b959683c741340db81ab00d607840fa8fb72282029e232821f044e41c4833803100d601cc0379147206600e483e81ff03c21aa495d8697134a029c0f193cf1ee23bcc4f3880310fe22443f695970c2204c409f906b0e8a3cd49c69076835707848f286050d2e06aa018d07d03c2) (ReplayFast.packedGroup 6 0x4ac0d480010e86002c50b86a90cf21dec01380b30086216402c9357069a45a4175812708b9010e09587430e160c8424d80872c4202ec092403d80d610c406780290b0a04ac0d480ad00021d0c1e6800b142e5ab435486810cf21dec01e80270166010c28490e70e162794190804903ca445c49f893b10a246fc14a822f0115010e50b96ad0cf21dec1a684ff00ca0f7c9ab82eb035a072c05d879713ca0124047403d82561d0c678831b03f21c2c1758859024e4efc11c9158805301acb568431019e19e43bd8189015600a42c281990e86000401e8cf100860c6c459809f01de1c2c78285e706dd00f6000874300d65ab4bb281510862033c1e6800b142e1aa43bd802706b602cc0548127017e2b4c5088a1b243224ec8df803c81671c8c3c887990dee559c15a97f2804f0f34005806b2d5a009c39181f6800301ac00080270e464c9445940ab879a0544005806b2d5a1aa433c855313760d6c05f86a90862033c1e680ed033215d433c855313760d6c2a5842502a2002c50b806b2d5a1a0493680ab0166016c962893f1276155c47a910106360b8c500833f0c6218f45078a1b142644cc08440ed8de21ce4be440bf93ca446c50040ab833215d42a986790862033c0ce86a91376152c005806b24da03b449280b300560e9c1de80ab0df24bec3ea80bf2ed607c431140bf86620c040e982ae81571dec02c83210e461e44a2f80ab151e437a059c163035606b4274406b80161aa421880cf0cf201ac2a9842513760e3c0d3819f0b72444409884d909ae1944353802d2bba09cc23094ff256501ae21880cf00d60f32013c0270862033c1e696c3001601ae1be806a813b28449568a0e804f10c406796c3079a009c005806b80d6445a01ec03d141d009e00591050d5210c406783cd27521f5439c97cb0092279404e80a1013e111c2298ad3004e50f477481bb036e510409092b92ed60c5c73c870b03ca50fc038d1ef1435009ebe5809d088e2b4c11996c30862033c88286a9079a4ea43ea87390d0219e43bd802700e259740f3812b00b601ae49d91bf141e284401ed2ad1429009ebe5809d08a6113c05082330d524ea43ea87390cf21dec19787650ece056420b803d04f6071476381df22ca01ac1d18027017d027611986a927521f5433c827f29da3c04119867904fe00f63548431019e0f349d487d52d86073401e408b940e280c9568a04807b022c01e93690eca1c8cb61877b0e721aa421880cf2a0245940e2802b00b20c84264837d071e4dbca11809d0bda0f0c231409d8d521a9c0868419222e002c49d91bf0a72285201ed3690ece1d94198832f0e461ce421880cf0cf200f4937408ba6d21d9c3b28331065e1c8c39c86a90862033c33c926f283a00f6354803d2d8619e43bd91b7283e369c83182790286022c05980a1267e06ec0d4809d02b6161201ed6c30cf20854050809f007a113c229918700ea0a941508417064206b41ea8584842b3734b6186790ef60a046ac8237046621dc0a1936f042a0f0c1cf809d03510856a1191872c91033e06783cc815753f40558d4a83fb1aa430f8b931f31033eb1781f500161dec06789e5009207f43918a0113d6085450a85712d862844509835b0ddd085617282098eea284439086330e5e15fc50941fd801615e40fbc775143e28044f58a1514221c9c3898aa083eb002c50641f38b7e0ecc21c87f0812323d444f866108761ad404882bb272d07b620c970f27b9079e1c78739062e06a4a6b870502830ab40a041e38256599a042c08513c907863878242810b550c0424045aa8601120ecd54322610496aa1812483a7550c75d41cbaa8657da0a0d543028104eeaa1813a837f550c6f341bdaa8622b20dbd5432c2106beaa189c88207550c08141adaa8640b20d5d543224d05eeaa1958682df550c28c416baa8633820add54325ad0566aa192be826b550c92b4133aa86242a098d543229d04a6aa18428824f550c8de402daa8600b203ad54300e9047e7a88f250b123d3a08dc5130e5605ea00dc01b1549045e3408ed082131a0cb9741058e764d1a060c7330f724ee205fc78f0aa6136c02c40b38cf608d403040abaf1a35a2053c86f127e0f5a04cc8d1127e2a5429c40938f920422047c11b1fa50226468893f221d02163a1922303f6439c34f81f7047e0f7c47b902d02524ec2035c09923bd015682b810e806300e498b401f80aa3bcc10c80551de6023c83980311f6e01ac74a80cd0112497400f9077010a3cd409881e101ee05bc6f8843108e241ac255941a811f01ac044925d003e41dc0428f3500aa3bcc0188fb703c2024c7b89271011e138c273878320d501ae00f907700623edc053806b20e5029e02a8ef3014e007c83b80851e6a139c83581e1015611c2053c0551de6570c00f907700623edc0428f3503c2024c7b8808f015641ca049c0550395022640c80311f6e021479a80551de6013c10c401f80aa3bcc018819d2a1200c47db80551de6007c839819d1ee20354042851b1e69007e0188fb7010a3cd402a8ef3003e10d40a6904d01e2499440f8819102e21a440688290342364483a900b20ba525c74a408583c6015602a8f7100623edc00580c703323cd4037cc4327a101ae0f0805d8b1253f202ac15100623edc063950900aa203441593d080ab00c47db813702a2542446180311f6e)))) (q (q (ReplayFast.packedGroup 6 0x57046dd82a91b4500e60bc816d1a3235bc8028e0e800b00f40028e0b009636ec0358145060e37f40288dff007207fc10382031c2a37440b5816f01ce03740718e071b1234e468c858902f20a4c1a2403980a237fc035804b1b7600e40028e0b007a17142e081eb108e022c10f808f1ba2024470383fd00761faa048c40b01d63582047c06b0116087c2e285c1009636ec0f5883f105201446ff8039000a382c01e94151c0e102c6e38d611b12039483a8d18811717142e0804b1b7607ac420883500a237fc0358145000a382c2df8da303aa091c04583fd0802381c70a816f044e374407e824d1a31022e2e285c1009636ec0f58841106a16fc6d181d500d62124479884700a237fc0a28039007a1fac06181bf1c2a1834305874505865a4c6e84051800a382c1fc806b060e37f40a2804b1b7600f42e285c30b82137c0288889110221f4423888d102a07ac0f7820704060a141498e151ba234e472e8409032e380c6b783cf2496119499f8d1880d7012c6dd80051c1617142e08deb040a07ac420888300d637fc042c3f900a101ae6f5804b1b7608142e285c103d621040028e0b109223cc0358e15106a01c40d98da280e317142df82f903ad01ae2e085bf0e8e084c200860c80a3170c2df88bc809701441858deb0b8a16fc8b28da305f2075c41a8863034100ee06a80cb00963622002c005007636ec028c30b00e237aa01dc0051a0e08141008207007637ac6d18e1509f60c0c0808415208900ee10282071bd657d470a4005807a17142e080051b7600e40f5883f007636240d18d39018e1f7cad18e0707ee0fc41ff8dff1c06410470a403b8b8a17040028dbb03d6210401c85c3030635bc07980510fb500161858deb007636240c18d6f00160014035407f842e04d201dc30b1bd6051c005808b007637fc20684f7028e01fc298403b828e022c005830b1bd613dc47c80850e8a00ec1888e02810b022c01e808526ea0fec70a408b81aa034c7038dd1010f085c0de4085882a33a429880c300ff1d1447c4071840a082c6dd806ba2ca368a015c40d035e4c0ca5782210056070c0db93e32b6500f601e81371b11014603e804b831634e201ec03d025e3552020c1931a7100f602580510b8a17040c1818d031635bc6fe8d3900fa00f46dd81eb100e567201ec30b027237aa016c3191439006600c8a21141e28448d48a188033283c00c8a192ca2284200cca1f141e1a0ca5384310d521c8c01e80190f3a1e9443d87b906b612f450b8a230eea0104a6283c9005a28540448e3b00d5010620d86611152228c49f8903243252840848a1b0be65084020402d8eea1a0c33080710be65ce40168cef1206286c87588a323f640ec371829121ce2792038c35b0e46106c330857514261cbcbee8117008218ec50d4041863227947588041140101ae20d86830cc2227c45488f511fe10ec81d82890211006600c80538026285a00cca190b0e00f43918a0f00a61ee43cf8019018217cc4748a1080a700f43918a0f08361a0ca538a2300a6280403f822d045e08c40358071066a331a03fc7750cc207cc508406b9446106c3308a0100822794114822d046201c449f80a725c648641be8a1300d6286a038c41b0cc2227c47a843b2942181c08440538eea16fc20d86830cc2014c44f88f516b601c421d810906e609244ec407180e201fc4ec4053927e02649718a1500a6284a03fc41b0d0622a447a809122722792038c071045631b201eca0f0cf2276450c85bf00fe288c038822d045628044f2803d0f3643f201ec03d142e10c435484bd1432190450794a7142223a493385f30bea575cb3f8a1a80e31dd420d86830cc24a54878893f120a4b8c88b92192f72284c1be8085143500f6009803d0e461f1ca538a19086228441d98071078e4302038c529143617d42b382cc807b1f1c50c8723141e106ca53859b007a104c29492890ed6286c509872500e100f650c8a1108625abc35484c1007a159c50a403d8766198401e906480ff1ee433c86a900fe245418c801e80ff1ee4a2140718bea3c62036ca4723122a2a035c69f03f6439c0f182b907be02ec0d64065a14a19dc0518427004a038c13693530136477202cc23b13c9012635080fe803b1dec2108697257600740a78374803b02e400e40438016284201ec3b3083a456c8e988d10d5e5a72016c48d0e5a524a013c70f25d50006000856700022d9421883cd019e002c5088027143d00a61329466804f009c4f7969513e5009e1788a18800310c406786a90cf200a40008553084a04c42a6910d0ca2136426b802700da4acc04f8273005a5784aee86a6804f154c212854d09ae19e4013944907861182013c4d7084a154c1e194c2800300a421880cf079a002c03585850e8604ac0008027032616e401e8cf10636079438582eb05d247bc78293bf143500f6774943d025619e43bd97c702923734a20872302f604947848f0526ae040c093839b17d5009e21880cf0b0a04ac00087430052002c50b806b0d5219e43bd81a9007a028404f933f0466010c01380b3292e028caf0815b10b20164081807f06020f540ac94810d5245a40ee93230f2e07f46cf811f280a007a021c12b0e8633c418d88b3028100f60358431019e161409580010e860f34005803d008633c418d81e50e1601c2021c03d00d610c406780290b0a) (q (ReplayFast.packedGroup 6 0x42ba011c00b020d0026012800d1e8600240398407082a428493290b1214e00347a1812f103a008c01990e32072406c0e081de804703540658fcf03263bf2004c025214e00347a180f1025e00dc018814b232a14d427187450232207c40e8869005642140048023207201fc00f80d7041e480c1f89465214100ae0068f43025e00dc0998769003e42c406b83ff0efd00260068f43025e00dc84292af0012007c06b820f24063b841ff909b005642c2018c00b004a429c7e780d5006100960128f8300723f3c2088003001a3d0c00b851a8073052c20885350e8a1044074814b00ea05640ff800d1e8604bc195908480073e0c70e80030391009682a802509c600347a180f1025e046440b88291f9e00e483a8ea680734014857402585ba00943918d1d25de3f7c8254031801a01bc7a14025861a42ba00bc0cd004a3a9a001c003283100360c78fcf007600f4025801721564b548578039008a06641838f83212e068c0a2813f1dfa01f40c3905d02de42c402780f5100600c400640459f9e005c855813f00964b542c3803d007642140cc8f83034a068c84b80471dfa01f40d88c73030e20b4232905d1a923cec8584017834606647c18fcf007a00ec77e807d00a2428409b8017060e425c0c3905d008a429c1f8811d10063a0418590b1006240e200bc051214206647c18efd028e00ec00b81a5212d01460a3804b0b0e04ac203852c809f0a4c006401780fa3f3c842813d1186005c0c384670526417485380872071012e01d8040801f4214105800f2035010602990ae807b031c0d18efc80770664058403987f20fcc84d8eed2141009670e80d501a6031c853905d1dfa570ca85867b0882098405a80af267d003e8428e1d040a083c109903920ba42c4b06812c801b0c2c81c4009843a04d2002c03b000a3554078800d1c1600e46c18819007a170400485c30b8a00146aa80f1006e1f6c0078dff007a102c8f28d1900f2383c69c84491c410036027803d0082362402880251a72012c70180051aaa00dc6918e19033a1b1c3668d6f1c2a37441fa821100190106012804080a300f4012847b1a7100962e185c5000a35540788037004a346403c87db10324992025c03d001e06e46ff4025801e37fc01e8981004a00f40078f651bfd00f6025819d0079012e01e8e07000a355469c80f100ba01e468c8e0f0096382c703800f1bfe00146aa845323ce575c701808509c6164c7ef404f8b3a386201ece07000a35546b780f7007a34e403e805c807b35bc01e807700f6346406c800f00a237fa01ec03d1b1200146aa80f7006e17142e187db1032013a028d5f91c1d00f60078dff0096382c2068e07000a355401b803d0b8a170c0a580711ade03dc0358d1901a201ec3ed87d90fea022c69c80db00ea07fc3f483f100a25822045c0051aaa03dc02e406b8096382c0358e0e80e3003c6ff804b1c16103403884e30b3e4652038c0051aaa03c401b85c50b86238c40c881d0fb6022c0468d1900f201c2046c00f1bfe012c705840d1c0e00146aa8037007a06dc0c281ff1a72032c901408b801e37fc0028d551c0e0214701839b07fe567c70a40858b8617042db4071830a34e2028c4312bae380a025c04b1b120144703405d8196003c6ff80051aaa00dc01e85c50b861f6c042881908ca119c08c8e0309c6100a028c00f1bfe00146aa803701e2017427184e700a2380c69c84030196119404280711c1d02162e285c32fa101c60078dff00ee01e4afd8d1880bb00146aa80f1001e37fc01b85c50b86238c40c87db00ee383cafd8d1900f201ec69c819d1add01460078dff000a355427184e70f06380a025ce0700ba00ee0098e0e8073003c6ff80051aaa139c8768e02801f012c00780851c150026232800908ea380a007c04b0b8616fc0078e07082200e46c4814b0b6a00ec1db8431205214d47078d1d0ac100ee0078e07082200e46c4814b01d201d40ff83fb07de00ec70a8e0310820764ae088351bd601c46d14039801e381c01c85a71c1d00e60078e07082200e46f5814d0a6a1d9c70c40399c1e170c2df804b011634640288431076e0fec70a800f1c0e033401c80051aaa03c401e91610df60be412394af1b450146066800f1c0e00146aa80f100a20fbc70184711a720eb41c0408b801e381c01c8411007a4014a86844f011a35bc232808b00a20fbc7018471118634e2045c6971a0e034c0638dd11a721b14239816080a300e40028d55006e00f487080511ba1003e02580051aaa00dc01e85c30b8216fc1fb83b7086e383c68c800f1bd601ac6c480d501161d1470c87631c2a084c945408b8096170c2df83f7076e10c470784371a32022c6b790f5002656e2045c04b0b8616fc1fb83b71c1e10dc68c806b1b1203540028d5502da022c0e782dc811700146aa85c30b82138c1c884f31c05003e2e185bf00960fdc1db84371a32383c0078d8900d716aca13400f829a383c0078e15082a1da40358534801f03542e185bf00960fdc1db84371a32383c0028d55006e00f42e0808b0e8a4a2c1038211041a36ec6e8800f1b45022e21880051aaa03c401b803d0b8a170cae18d390116029487a80771ade1f6c0b6882b1002359a045d5b900d716a470c40519a763862025c881102e00149328d54807717041fc83f707f60fbc7058e071c2a380c0a580e903d2) (ReplayFast.packedGroup 6 0x8bc1bf868f0f51011e93d9752806f441c9ce89dc800700dc001401f80862802000c001003d0116000806c8037000400d40438002066a020c001276500fe000899680770004629403780021f42019c001007500b600083788053000457440258002299a00ec0011441005e0008376802b00042b0401380020dea008d707126223d4454865f091a534c89c86e92501002651280191485001e395823d26da49547558a55119e2a1c34d8104800b01a450d400182260024a9680070016005c0128a2300021f1450e8a17000a283c2ba8a13022a2842002c5790003002c0128a23142a004c50082e50412002c0098a01000e00443cb8a15004a288c3e28a1d0d02283c023841f0112001400089d88027001c00b800b142e00945118a150f8a287434080128023005c0058a17004a288c50a80070f8a287434080110027010c57c8a130e5e00cc8d540118016009451180070f8a28743918a0105ca00444ec93ed06ea00fc93789e50c82192450c838f2be6405a008ca230d025f2c1ad803f13ca000402381ed0afe4cd450940078016005c391801325f628340128a23142e28440038a0f008e106c2438a1d1a3a02f450d872d005a284c39b80110ed617cc00a8a18800f005c391801325f62844506802514461dd450b85711426132c397850d143222e400382e503a22804a6e89d880271c8c50a8013141a007439b8170803b005c0098a0d004a288c50987730e5e471c4a091fb1ebe2872009c037141e1c8c9778013017a0072009c677004a287400080291e82004a01bca150096107c00b802514461a342328a1711a2471c47388a911da250412092e3142600dc50d80bd143a011c246846900020f248738012806f1cdc1be802514461c8c39691fb143a3474008876b0be628642ee93a703ca276415894dd009900960128041006e1ee40058a01142a0b942c18915141e27941178045009e234446a88a911da489c19c837d2456160450d86891425013e2c1809c80974ab4508404586b64da40da4041801254b40058577299a005c50b8a0f141a28442b98a13116e286201bc0092a590096004800b071a287c39992b10f7205fc01240098016005c50b80090086002c2c18a0f0e7a0e4c34a8a1d223e15ec50a4009802e002c50b83cd006e28540048a10806f15d4005801714461c9c3ba8745006e1c545098513008228041728a1105ba132c2488a1b008a24f4bec96d900b2283a022c4cb0e8a005cb7589110faa3922020c0370016288c0058a11008215e45074041801628ac0338a0c806f002c01b40098e4e1c549a282f3001100de50b80178ade005a014c375036a000a00bc04300a6155402091a7079a01440258045099a013c393800b13d62864014837313b2005c01b8a1c805327ac3bd8375140200040148a83143a02dc49e8ecb141e27941bf971280a707d402280430096002c50c8a1f267a05da028c3cd00160114021804f14321214b4a8a0f095e129450e81671419013e0058a1f00972d940fa800b1422002c50c804500821c8c39c8506802f01043bd91a70aaa05f400b92fe808f006450640458ace05a2020c0430f921f1c022811300160102022c56f0799010650e8a1905e2287a01ec7311d5500ee6a887ce8073002c50e40378c062b3c470403383022502002c35d000a5c82018ca29003229b200fc377003d00be157817313c900b626592f707961434453402b945228dc5128063146100968e880128047046c49940218e5e133c9a689290f1618ac3179334803f066c001401b946a00645484017812649cc032401385b600b400f400f86ce0642006c7771ea900263bb86328007000c00480171f9d002600180c31c3a064c77e80cb018a03248538ea720ba168c004800d287a00ba006c1570246098404040098d7e042c220815e8007003c8428013001242ac00d850d00064b540128efd0b0e00347a180f11b9a007c0c481951b063e0c0ba9096801f002400d96bb002642ac2868003214e0ff40068f4301e20c8c00781c6803700347a180f1025e006c0068f43270e202a00dc00b021d000e0068f430066000c00d80fa8007004c2c380310066008c8508405001242ac0068f4301e204bc01b8e1d01d2008425f86730862000c271851108060f8c9fc847f21360e5c34981db265e0ed4030807510fa052440a90850222083c10992af20ba42c412e94ae800700cc0068f432722004c2c38023214210140c48002804700c40098587001242ac0068f4301e204bc01b83f309ce00cc011803901d200ac84d800b001242ac0068f4309ce0fcc078812f0a3a51dc02a84310c125bfc8584039801a3d0c00d93908067121400490ab2d76137c857844919c500c60128efd001242ac0068f4308ca00c423a89e1214100c600490ab07e611d4850402b881600ca012c013001200948508031005500ce0ff800f029201d2018c009215600347a184e701be11ec0c98587001200347a1801b215e4e44b5d8449012900960098587001200347a18481004a00c40c992d501be101425f90af08925aec9c84031804a12042c38009215600347a180f1025e138c28687832136043c40888870056037c202912b097e0e5c2188dbc804b0024012802b83264b52012c01b033a168c2028002802701040128aa5002653f2012c009008253f400985a31f120722004c0090b26))) (q (q (ReplayFast.packedGroup 5 0x8dc8d6815123060d6c78f8113000a07940048acd001a284c00a86850025005601684191446004634787a7127646fc00c400d80ae19f400a8011001a284c0128a6f1492011c54640258f4e24fc49d88ed237e1f840228e2d0f0e18bc00cd4e11429005633e80570027288c3d3893b0fc2403400e4009800a079411b91ad02ba05448c1835b00160e1457c8f1f022657840fd80150012006433e8013004a00ac02d8a22805724fc49d88ed0fc240340224025985e00942f18a68803306749ca400980120a8400c813b00562fc200ac15d23261a94094826f02c9001611b800b070a46b457c9183048e06640ce8d33062e1d045b98031000a00540179761151e025a018c35b0016007c5668a230d1e016c49d8a11003a1f849ce400f8016280400185810afe15d45078a15003a288c0078370800f1aa40034001800200e2015c6a9005500b602f80388053054c01c4027a8fa00e200fc2b10071006e9f28038802f57b401c40158d524c7a009c6990071004634b8038801b1a4c01c400985a200e2003c0070af60e34006835b0011001e0088013000e00e4008835b002a012401d8581001600745078a1514ee284a003c57b0b06005c0038add0072197c0038ad726c22b6200bc0070051005607080130021002601c858300161604018801b0012010400c8a7717e1004687e800708b6001c636400d8ade001c87e852f2cd6279400a8189010610ba003c0390ade160c2bd94fd0016044c00e8a150e36004450740058d5200ca001ca1300062794500801d000e288c39796d91276440467d89ea800700740038a2300062854a488a108007001c0028a17002e000c0068001143d000e0da802d0005001600280178af228740038a23003a280450792e312761f843fe89ea800b00042b28007143e288c50792e3127a22ec50896eb0a1e0012006c01d01f208cc5068155004e283a003ca01002e001c399891713ca08bc01a8583003a2874507865f0d0a0e4c915857b143628542e0800c800f0e4c01a858309c615bc50b801f18be290c289857b000e29b200fc01d0ade285c2c1801f148a215452b401f803a197c2b78a17002e48ac2c1870f0e56144c00f8787125e23943a485fd148221545294035a51a005e00e856f142e005c3df8a1f0e56144c2c18a0f0af628540f0803d246617ccbc78a1a802f160c507856f142e007450e88551421000e0018001940200043df8017036a010c4f289eb006a244c9138935006e0072021c001002e06d43df92ab003a27ac38d89d91446286c33686872f55005e00e8a010086005c50080010f7e27ac38d83cd0f1224a402596c913c900060008a008097) (ReplayFast.packedGroup 3 0x283c01480170832279434793351429002600288931429000600085751429000657c8005000e000450f8727001900160028a230b02000a002ca230ade285c2bd800f0022001401f80088023001c013400f8b02288a003c01d001e284c003925f1421001e0078003000e288a007caf9001d003687f8a10800b08dc00591831e3e2be41ad80050a8e002600e8a1f142a284c71680230f11001611b91ad02a2460c1ad800b070a2be478f800504ce00244f2961b1446007450f8a1b1c5a284c78f8a15003a08dc8c1835b070a4bd42378a0d0036007a004c00b00ae284c511868f002218bc00e8e2d268500160058af900ae)) (q (ReplayFast.packedGroup 1 0x740008a13000a000c0038a1520da0082003c579000600144ec8a0f25c624ec3f0910713d5000e0008003046e5a0c0008003046e00143c080070012) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41498 : (runProg 6 (evenMask 217) (s41498,get4 s41498 0) p41498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s41498 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,Z7502,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,Z6538,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),Z3632,(R Z7693 u46 46),(R u65 Z206 65)⟩,⟨Z1127,(R (R Z4891 u78 78) u114 114),Z1127,Z1127⟩,⟨(R u111 Z2021 111),(R Z5708 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2808 53),(R Z6789 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),Z5266,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2230,(R Z5861 u114 114),Z2230,Z2230⟩,⟨(R u121 Z2938 121),Z7010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4310 u90 90),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5394 u90 90),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6294,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7360,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,(R Z7562 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2714 u114 114),(R Z6586 u46 46),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z270,Z3677,(R Z7753 u64 64),Z270⟩,⟨Z1162,(R (R Z5102 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2055,Z5750,Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z6843,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3862,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1393 91),(R Z5300 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2268,Z6002,Z2268,Z2268⟩,⟨(R u57 Z2956 57),Z7197,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4451 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1698 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2488 111),Z6358,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3207,(R Z7407 u46 46),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3500,Z7618,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4854 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z5631 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6666,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3725,(R Z7804 u46 46),Z330⟩,⟨Z1195,Z5163,Z1195,Z1195⟩,⟨Z2079,(R (R Z5776 u106 106) u114 114),Z2079,Z2079⟩,⟨Z2899,Z6902,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z566 4),Z3885,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1473,Z1473⟩,⟨(R Z2321 u47 47),Z6082,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7255,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4564 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u114 114),(R Z5532 u106 106),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3296,Z7444,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,Z7661,(R u68 Z164 68)⟩,⟨Z1105,(R Z4871 u78 78),Z1105,Z1105⟩,⟨Z1975,(R (R Z5648 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2756 53),(R Z6727 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3775,(R (R Z7851 u46 46) u64 64),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R (R (R Z5241 u32 32) u96 96) u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2157 u46 46),(R Z5806 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2918 57),Z6947,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4039 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1507,(R Z5371 u90 90),Z1507,Z1507⟩,⟨(R (R Z2400 u78 78) u106 106),Z6226,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3094,(R Z7306 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4764 u78 78),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1808,(R Z5560 u114 114),Z1808,Z1808⟩,⟨Z2646,(R Z6478 u46 46),Z2646,Z2646⟩,⟨Z3331,(R Z7470 u46 46),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,Z7510,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z4820 u78 78) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6546,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3639,(R Z7722 u64 64),(R u65 Z213 65)⟩,⟨Z1132,(R Z4895 u78 78),Z1132,Z1132⟩,⟨Z2033,(R Z5716 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R Z6805 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u10 Z453 10),Z3829,(R u10 Z453 10),(R u10 Z453 10)⟩,⟨(R u91 Z1374 91),(R (R Z5271 u106 106) u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2239,Z5954,Z2239,Z2239⟩,⟨(R u121 Z2943 121),(R Z7021 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1593 79),(R Z5398 u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2472,Z6309,Z2472,Z2472⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7373 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,Z7568,(R u65 Z32 65)⟩,⟨Z1023,(R Z4841 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2718 u114 114),(R Z6614 u46 46),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3684,(R Z7759 u46 46),(R Z279 u78 78)⟩,⟨Z1167,(R (R Z5116 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2060,(R Z5756 u106 106),Z2060,Z2060⟩,⟨Z2859,(R Z6852 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z535 91),Z3873,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1418 u27 27),Z5305,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2285,Z6022,Z2285,Z2285⟩,⟨(R u57 Z3001 57),(R Z7211 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4463 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5513 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2492,Z6370,Z2492,Z2492⟩,⟨(R Z3233 u64 64),Z7417,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3506,(R Z7639 u46 46),(R u4 Z146 4)⟩,⟨Z1079,(R Z4858 u78 78),Z1079,Z1079⟩,⟨Z1961,(R (R Z5635 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u117 Z2741 117),(R Z6685 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R Z7817 u64 64),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R Z5782 u106 106),Z2083,Z2083⟩,⟨Z2903,Z6911,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3988 u78 78) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1478,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1478,Z1478⟩,⟨Z2330,(R Z6100 u64 64),Z2330,Z2330⟩,⟨(R Z3073 u64 64),(R Z7271 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z859,Z4663,Z859,Z859⟩,⟨Z1765,Z5539,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6434 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3304,Z7448,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,Z7667,(R u68 Z168 68)⟩,⟨Z1114,(R Z4875 u78 78),Z1114,Z1114⟩,⟨(R Z1998 u47 47),(R (R Z5652 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2760 53),(R Z6763 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3782,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5245 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u47 47),Z5814,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2926 57),Z6966,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z4212,Z645,Z645⟩,⟨Z1517,(R (R Z5375 u90 90) u106 106),Z1517,Z1517⟩,⟨(R u111 Z2432 111),Z6242,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3098,Z7333,Z3098,Z3098⟩⟩,⟨⟨Z940,(R Z4781 u78 78),Z940,Z940⟩,⟨Z1816,(R Z5576 u114 114),Z1816,Z1816⟩,⟨Z2659,(R Z6492 u64 64),Z2659,Z2659⟩,⟨Z3351,Z7477,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,Z7520,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2692,(R Z6554 u46 46),Z2692,Z2692⟩⟩,⟨⟨Z228,Z3645,Z7733,Z228⟩,⟨Z1143,(R Z4899 u78 78),Z1143,Z1143⟩,⟨Z2040,Z5722,Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z6823,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),Z3837,(R u10 (R Z464 u2 2) 10),(R u10 (R Z464 u2 2) 10)⟩,⟨(R u91 Z1381 91),Z5277,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2247,Z5974,Z2247,Z2247⟩,⟨(R u57 Z2948 57),(R Z7027 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4436 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u91 Z1597 91),(R (R Z5407 u90 90) u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6322,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3197,(R Z7388 u46 46),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3475,Z7576,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4845 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R (R Z5623 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3696,(R Z7768 u64 64),(R Z302 u15 15)⟩,⟨Z1177,(R (R Z5120 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2066,(R Z5761 u106 106),Z2066,Z2066⟩,⟨(R Z2880 u64 64),(R Z6865 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z3877,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1430 91),(R Z5329 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2292 u106 106),Z6046,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3013 57),Z7233,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4480,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1726,(R (R Z5517 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2496,(R Z6386 u46 46),Z2496,Z2496⟩,⟨(R u111 Z3243 111),Z7427,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3540,Z7644,(R u4 Z155 4)⟩,⟨Z1093,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1093,Z1093⟩,⟨Z1966,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3738,(R Z7832 u64 64),(R u4 Z347 4)⟩,⟨Z1212,Z5232,Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z5787 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2907,(R Z6928 u46 46),Z2907,Z2907⟩⟩,⟨⟨Z599,(R Z4004 u78 78),Z599,Z599⟩,⟨Z1495,(R Z5355 u90 90),Z1495,Z1495⟩,⟨Z2377,Z6182,Z2377,Z2377⟩,⟨Z3085,(R Z7286 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z882,(R Z4679 u114 114),Z882,Z882⟩,⟨Z1789,(R Z5543 u106 106),Z1789,Z1789⟩,⟨Z2581,Z6453,Z2581,Z2581⟩,⟨(R Z3313 u96 96),(R Z7457 u46 46),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3595,Z7676,(R u68 Z172 68)⟩,⟨Z1118,(R (R Z4883 u78 78) u114 114),Z1118,Z1118⟩,⟨Z2004,(R Z5667 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2781 117),Z6768,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3795,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z1290,Z5255,Z1290,Z1290⟩,⟨Z2219,Z5829,Z2219,Z2219⟩,⟨(R u121 Z2930 121),(R Z6978 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z655,Z4243,Z655,Z655⟩,⟨(R Z1526 u32 32),(R (R Z5384 u90 90) u114 114),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u111 Z2438 111),Z6254,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3102,(R Z7342 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u91 Z948 91),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6506,Z2665,Z2665⟩,⟨Z3357,(R Z7484 u46 46),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z7529,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1871,Z1871⟩,⟨Z2700,(R Z6565 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R Z250 u2 2),Z3671,(R Z7744 u46 46),(R Z250 u2 2)⟩,⟨Z1157,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1157,Z1157⟩,⟨Z2047,(R Z5732 u114 114),Z2047,Z2047⟩,⟨(R u117 Z2836 117),(R Z6835 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3858,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1389 91),(R Z5286 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2261,Z5989,Z2261,Z2261⟩,⟨(R u57 Z2952 57),(R Z7187 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4443 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u1 Z1663 1),(R Z5412 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2484 111),Z6342,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3203,(R Z7397 u64 64),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,(R Z7596 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4849 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),(R (R Z5627 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),Z6654,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3713,(R (R Z7793 u46 46) u64 64),(R u79 Z315 79)⟩,⟨Z1181,(R (R Z5124 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2073,(R Z5770 u106 106),Z2073,Z2073⟩,⟨Z2892,(R Z6874 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z3881,(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1469,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1469,Z1469⟩,⟨(R (R Z2316 u46 46) u47 47),Z6061,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7250,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4540,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1736 u2 2),Z5521,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2500,Z6406,Z2500,Z2500⟩,⟨Z3291,Z7434,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3548,(R Z7648 u46 46),(R u68 Z160 68)⟩,⟨Z1101,(R (R Z4866 u78 78) u106 106),Z1101,Z1101⟩,⟨Z1971,(R (R Z5644 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z6717,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3758,(R Z7842 u64 64),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z5795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,Z6940,Z2911,Z2911⟩⟩,⟨⟨(R Z620 u15 15),(R Z4016 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1499,(R Z5364 u90 90),Z1499,Z1499⟩,⟨(R (R Z2396 u78 78) u106 106),Z6202,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3090,Z7297,Z3090,Z3090⟩⟩,⟨⟨(R Z890 u2 2),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1799,Z5555,Z1799,Z1799⟩,⟨Z2623,Z6466,Z2623,Z2623⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3603,(R Z7683 u46 46),(R u1 Z176 1)⟩,⟨Z1123,(R Z4887 u78 78),Z1123,Z1123⟩,⟨(R u111 Z2011 111),(R Z5693 u114 114),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2788 117),Z6781,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u10 Z1302 10),Z5261,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2223,Z5845,Z2223,Z2223⟩,⟨(R u121 Z2934 121),Z6995,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z663 10),(R (R Z4275 u90 90) u106 106),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5389 u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6274,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7355,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4794 u78 78) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6526,Z2669,Z2669⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7506,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z4815 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z6541,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3633,Z7695,(R u65 Z207 65)⟩,⟨Z1128,(R (R Z4892 u78 78) u114 114),Z1128,Z1128⟩,⟨Z2026,(R Z5709 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z6791,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z436 u74 74),Z3826,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1370 91),Z5267,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2232 111),Z5866,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2939 121),Z7011,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4370 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 Z1590 91),(R Z5395 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6298,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3158,(R Z7361 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,(R (R Z7563 u46 46) u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2715 u114 114),Z6602,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3680,(R Z7755 u46 46),(R Z275 u78 78)⟩,⟨Z1163,Z5107,Z1163,Z1163⟩,⟨Z2056,(R Z5753 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2847 117),(R Z6844 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3863,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1394,(R Z5302 u114 114),Z1394,Z1394⟩,⟨Z2274,Z6006,Z2274,Z2274⟩,⟨(R u121 Z2973 121),(R Z7198 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4455 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u65 Z1700 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2489 111),Z6361,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3208,(R Z7410 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,(R Z7622 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4855 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1955,Z1955⟩,⟨(R u117 Z2738 117),(R Z6670 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3726,Z7806,Z334⟩,⟨Z1198,(R Z5179 u114 114),Z1198,Z1198⟩,⟨Z2080,(R Z5779 u106 106),Z2080,Z2080⟩,⟨Z2900,Z6904,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z577 68),Z3886,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),Z1474,Z1474⟩,⟨(R u111 Z2322 111),(R Z6086 u46 46),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7256 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4595,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5533,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6422,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3298,Z7445,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3582,Z7662,(R u68 Z165 68)⟩,⟨Z1108,(R Z4872 u78 78),Z1108,Z1108⟩,⟨Z1976,(R (R Z5649 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u53 Z2757 53),(R Z6730 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3776,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R (R Z5242 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2189,Z5808,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z6949,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4040 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1508,(R Z5372 u90 90),Z1508,Z1508⟩,⟨(R u111 Z2428 111),(R Z6230 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3095,Z7310,Z3095,Z3095⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z4768 u78 78) u90 90),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1813,Z5562,Z1813,Z1813⟩,⟨Z2647,Z6486,Z2647,Z2647⟩,⟨Z3333,(R Z7473 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,(R Z7511 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R Z4822 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z6549,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z218 65),Z3641,(R Z7728 u46 46),(R u65 Z218 65)⟩,⟨Z1134,(R Z4896 u78 78),Z1134,Z1134⟩,⟨Z2036,(R Z5719 u114 114),Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z6819,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u10 Z459 10),Z3830,(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R u91 Z1375 91),(R Z5273 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,Z5962,Z2242,Z2242⟩,⟨(R u121 Z2944 121),Z7022,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1594,(R Z5399 u90 90),Z1594,Z1594⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6310,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7382 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,Z7570,(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4842 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2721 53),Z6622,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3689,(R Z7762 u64 64),(R Z280 u78 78)⟩,⟨Z1172,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1172,Z1172⟩,⟨Z2061,(R Z5757 u106 106),Z2061,Z2061⟩,⟨Z2869,(R Z6855 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3874,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5308,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2289 u106 106),(R Z6026 u64 64),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3002 57),(R Z7214 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z758,(R (R Z4466 u32 32) u96 96),Z758,Z758⟩,⟨Z1718,(R (R Z5514 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2493,Z6374,Z2493,Z2493⟩,⟨(R (R Z3234 u47 47) u64 64),Z7423,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3527,Z7641,(R u4 Z152 4)⟩,⟨Z1087,(R (R Z4859 u78 78) u106 106),Z1087,Z1087⟩,⟨Z1963,(R (R Z5637 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z6686 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3733,(R Z7822 u64 64),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z5224,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5783 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2904,(R Z6916 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2334 111),Z6170,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨Z1782,Z5540,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3307,(R Z7449 u46 46),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,(R Z7672 u64 64),(R u68 Z169 68)⟩,⟨Z1115,(R (R Z4877 u78 78) u114 114),Z1115,Z1115⟩,⟨(R Z2001 u47 47),(R Z5657 u114 114),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2761 53),Z6764,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3787,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5246 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u47 47),Z5816,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2927 57),(R Z6970 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4220,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1518,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1518,Z1518⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6246,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3099,Z7337,Z3099,Z3099⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,Z5582,Z1817,Z1817⟩,⟨Z2660,Z6493,Z2660,Z2660⟩,⟨Z3352,(R Z7478 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,Z7522,(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,(R Z6556 u46 46),Z2697,Z2697⟩⟩,⟨⟨Z242,Z3647,(R Z7737 u46 46),Z242⟩,⟨Z1146,(R Z4902 u78 78),Z1146,Z1146⟩,⟨Z2042,Z5724,Z2042,Z2042⟩,⟨(R u117 Z2833 117),(R Z6825 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u10 (R Z466 u2 2) 10),Z3840,(R u10 (R Z466 u2 2) 10),(R u10 (R Z466 u2 2) 10)⟩,⟨(R u91 Z1384 91),Z5281,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨(R u57 Z2949 57),(R Z7030 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4438 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5409 u90 90),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u111 Z2481 111),Z6326,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3198,(R Z7391 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,(R Z7577 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4846 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R (R Z5624 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2726 53),(R Z6638 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3707,Z7785,(R Z303 u15 15)⟩,⟨Z1178,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1178,Z1178⟩,⟨Z2068,(R Z5765 u106 106),Z2068,Z2068⟩,⟨(R Z2881 u64 64),(R Z6868 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z3878,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5336 u90 90),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2293,Z6050,Z2293,Z2293⟩,⟨(R u121 Z3026 121),(R Z7234 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4510,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1729,(R (R Z5518 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2497,Z6394,Z2497,Z2497⟩,⟨(R u111 Z3245 111),Z7428,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,Z7645,(R u4 Z156 4)⟩,⟨Z1097,(R (R Z4863 u78 78) u106 106),Z1097,Z1097⟩,⟨Z1968,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3739,Z7835,(R u4 Z351 4)⟩,⟨Z1218,Z5233,Z1218,Z1218⟩,⟨(R u121 Z2123 121),Z5792,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R Z6931 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z606,(R Z4008 u78 78),Z606,Z606⟩,⟨Z1496,(R Z5356 u90 90),Z1496,Z1496⟩,⟨Z2382,Z6190,Z2382,Z2382⟩,⟨Z3086,(R (R Z7289 u46 46) u64 64),Z3086,Z3086⟩⟩,⟨⟨(R Z885 u2 2),(R Z4680 u114 114),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1790,(R Z5550 u106 106),Z1790,Z1790⟩,⟨Z2582,Z6454,Z2582,Z2582⟩,⟨(R Z3314 u96 96),(R Z7460 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3596,(R Z7677 u64 64),(R u68 Z173 68)⟩,⟨Z1119,(R Z4884 u78 78),Z1119,Z1119⟩,⟨Z2007,(R Z5669 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2782 117),Z6769,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3799,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u10 Z1291 10),(R Z5258 u106 106),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u111 Z2220 111),(R Z5838 u114 114),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2931 121),(R Z6981 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z657 10),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1535,(R Z5386 u90 90),Z1535,Z1535⟩,⟨(R u111 Z2439 111),Z6258,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7343,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4791 u78 78) u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),(R (R Z5590 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6510,Z2666,Z2666⟩,⟨Z3359,(R (R Z7485 u46 46) u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3425,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2709,(R Z6566 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R Z251 u2 2),Z3672,(R Z7747 u64 64),(R Z251 u2 2)⟩,⟨Z1158,(R Z5079 u90 90),Z1158,Z1158⟩,⟨Z2050,(R Z5740 u114 114),Z2050,Z2050⟩,⟨(R u117 Z2843 117),(R Z6838 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3859,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1390 91),Z5288,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2264,Z5990,Z2264,Z2264⟩,⟨(R u57 Z2953 57),Z7191,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1689 65),(R Z5413 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2485 111),(R Z6346 u64 64),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3204,Z7399,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,(R Z7604 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4850 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),(R (R Z5628 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6657 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3719,(R Z7796 u64 64),(R u79 Z321 79)⟩,⟨Z1182,(R (R Z5125 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2076,(R Z5772 u106 106),Z2076,Z2076⟩,⟨Z2893,(R Z6879 u46 46),Z2893,Z2893⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z3882,(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1470,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1470,Z1470⟩,⟨(R (R Z2318 u46 46) u47 47),Z6070,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z3036 121),Z7251,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4550,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1738 u2 2),Z5523,(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨Z2506,Z6409,Z2506,Z2506⟩,⟨Z3292,Z7439,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,Z7650,(R u68 Z161 68)⟩,⟨Z1102,(R (R Z4867 u78 78) u106 106),Z1102,Z1102⟩,⟨Z1972,(R (R Z5645 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z6719,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3759,(R Z7844 u46 46),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),(R (R Z5238 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2131 u106 106),(R Z5796 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2914 57),(R Z6942 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4028 u78 78) u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1500,(R Z5366 u90 90),Z1500,Z1500⟩,⟨(R (R Z2397 u78 78) u106 106),Z6206,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3091,Z7301,Z3091,Z3091⟩⟩,⟨⟨(R Z911 u90 90),(R Z4756 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1802,Z5556,Z1802,Z1802⟩,⟨Z2634,Z6470,Z2634,Z2634⟩,⟨Z3319,(R Z7464 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3611,(R (R Z7684 u46 46) u64 64),(R u1 Z180 1)⟩,⟨Z1124,(R Z4888 u78 78),Z1124,Z1124⟩,⟨(R u111 Z2012 111),(R Z5695 u114 114),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2789 117),Z6783,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u10 Z1305 10),Z5263,(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2224,(R Z5854 u114 114),Z2224,Z2224⟩,⟨(R u121 Z2935 121),(R Z6997 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z664 10),(R Z4287 u90 90),(R u10 Z664 10),(R u10 Z664 10)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5391 u90 90) u114 114),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6278 u46 46),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7356,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4795 u78 78) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,(R Z6530 u64 64),Z2670,Z2670⟩,⟨Z3376,Z7499,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,Z7507,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R Z4816 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,Z6542,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z208 65),Z3635,(R Z7696 u64 64),(R u65 Z208 65)⟩,⟨Z1129,(R (R Z4893 u78 78) u114 114),Z1129,Z1129⟩,⟨Z2030,(R Z5713 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z6792 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u10 Z446 10),Z3827,(R u10 Z446 10),(R u10 Z446 10)⟩,⟨(R u91 Z1372 91),(R Z5268 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2233 111),Z5867,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2941 121),(R Z7015 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4372 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5396 u90 90),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2448 111),Z6302,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7366 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,(R Z7566 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4838 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2716 u114 114),Z6606,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3682,Z7757,(R Z276 u78 78)⟩,⟨Z1164,Z5111,Z1164,Z1164⟩,⟨Z2058,(R Z5754 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2848 117),Z6846,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3866,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1410,Z5303,Z1410,Z1410⟩,⟨Z2276,Z6010,Z2276,Z2276⟩,⟨Z2999,(R Z7201 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4458 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u65 Z1703 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2490 111),Z6362,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3209,Z7411,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3503,(R Z7632 u64 64),(R u4 Z144 4)⟩,⟨Z1070,(R Z4856 u78 78),Z1070,Z1070⟩,⟨Z1957,(R (R Z5633 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2739 117),(R Z6674 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3727,(R Z7807 u64 64),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2081,(R Z5780 u106 106),Z2081,Z2081⟩,⟨Z2901,Z6905,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3986 u78 78) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1475,Z1475⟩,⟨(R u111 Z2325 111),Z6094,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3052,Z7265,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z845 65),(R Z4600 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5534,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6426,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3301,Z7446,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3583,(R Z7663 u46 46),(R u68 Z166 68)⟩,⟨Z1110,(R Z4873 u78 78),Z1110,Z1110⟩,⟨Z1977,(R (R Z5650 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2758 53),Z6754,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3778,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R (R Z5243 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z5812,Z2191,Z2191⟩,⟨(R u57 Z2921 57),(R Z6958 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4175,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1509,(R (R Z5373 u90 90) u106 106),Z1509,Z1509⟩,⟨(R u111 Z2429 111),Z6234,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3096,Z7326,Z3096,Z3096⟩⟩,⟨⟨Z917,(R (R (R Z4771 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1814,Z5563,Z1814,Z1814⟩,⟨Z2649,(R Z6489 u64 64),Z2649,Z2649⟩,⟨Z3337,Z7474,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,Z7516,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6550,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z219 65),Z3642,(R (R Z7729 u46 46) u64 64),(R u65 Z219 65)⟩,⟨Z1135,(R Z4897 u78 78),Z1135,Z1135⟩,⟨Z2038,Z5720,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6821,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),Z3833,(R u10 (R Z461 u2 2) 10),(R u10 (R Z461 u2 2) 10)⟩,⟨(R u91 Z1376 91),(R Z5274 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2243,Z5966,Z2243,Z2243⟩,⟨(R u121 Z2945 121),(R Z7023 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1595 79),(R Z5401 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6314,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R Z3183 u46 46),(R Z7384 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3471,Z7572,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z4843 u78 78) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),(R Z6626 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3691,(R Z7764 u46 46),Z281⟩,⟨Z1174,(R (R Z5118 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2062,(R Z5758 u106 106),Z2062,Z2062⟩,⟨Z2871,(R Z6859 u46 46),Z2871,Z2871⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨(R Z1420 u32 32),Z5310,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z6034,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3010 57),Z7220,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z771,(R (R Z4467 u32 32) u96 96),Z771,Z771⟩,⟨Z1723,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1723,Z1723⟩,⟨Z2494,Z6378,Z2494,Z2494⟩,⟨(R (R Z3235 u47 47) u64 64),Z7424,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3530,(R Z7642 u64 64),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4860 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1964,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1964,Z1964⟩,⟨(R u117 Z2743 117),(R Z6687 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3735,(R Z7823 u46 46),(R u4 Z345 4)⟩,⟨Z1209,Z5226,Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R Z5785 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2905,Z6922,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1481,Z1481⟩,⟨Z2346,Z6174,Z2346,Z2346⟩,⟨(R Z3075 u64 64),(R Z7279 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z873,(R Z4674 u114 114),Z873,Z873⟩,⟨Z1787,Z5541,Z1787,Z1787⟩,⟨Z2576,(R Z6446 u64 64),Z2576,Z2576⟩,⟨Z3311,Z7451,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3591,Z7673,(R u68 Z170 68)⟩,⟨Z1116,(R Z4879 u78 78),Z1116,Z1116⟩,⟨(R Z2002 u47 47),(R Z5665 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2762 53),Z6765,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,Z3789,Z384,Z384⟩,⟨(R u121 Z1279 121),Z5249,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u47 47),(R Z5823 u114 114),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2928 57),Z6972,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u10 Z653 10),Z4224,(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1519,(R (R Z5378 u90 90) u106 106),Z1519,Z1519⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6250,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3100,Z7338,Z3100,Z3100⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4787 u78 78) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,(R (R Z5587 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2661,Z6494,Z2661,Z2661⟩,⟨Z3353,(R Z7479 u46 46),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3420,Z7525,(R (R u1 Z18 1) u2 2)⟩,⟨(R u68 Z999 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z6561,Z2698,Z2698⟩⟩,⟨⟨Z248,Z3649,Z7739,Z248⟩,⟨Z1155,(R Z4903 u78 78),Z1155,Z1155⟩,⟨Z2044,(R Z5726 u114 114),Z2044,Z2044⟩,⟨(R u117 Z2834 117),(R Z6828 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,⟨(R u91 Z1387 91),Z5282,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z5982,Z2249,Z2249⟩,⟨(R u57 Z2950 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4439 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u79 Z1599 79),(R Z5410 u90 90),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2482 111),Z6330,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3199,(R Z7393 u46 46),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z7586,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4847 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R (R Z5625 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6646,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3710,(R Z7786 u64 64),Z304⟩,⟨Z1179,(R (R Z5122 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2070,(R Z5767 u106 106),Z2070,Z2070⟩,⟨(R Z2883 u64 64),(R Z6870 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z3879,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1449,(R Z5339 u90 90),Z1449,Z1449⟩,⟨(R Z2294 u106 106),Z6054,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3027 121),(R Z7237 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4520,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1734 u2 2),(R (R Z5519 u32 32) u96 96),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2498,(R Z6398 u64 64),Z2498,Z2498⟩,⟨(R u111 Z3247 111),(R Z7430 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,Z7646,(R u4 Z157 4)⟩,⟨Z1098,(R (R Z4864 u78 78) u106 106),Z1098,Z1098⟩,⟨Z1969,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1969,Z1969⟩,⟨(R u117 Z2748 117),(R Z6710 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3741,(R Z7838 u46 46),(R u4 Z352 4)⟩,⟨Z1221,(R (R Z5235 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z5793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2909,Z6934,Z2909,Z2909⟩⟩,⟨⟨Z609,(R (R Z4011 u78 78) u106 106),Z609,Z609⟩,⟨Z1497,(R Z5362 u90 90),Z1497,Z1497⟩,⟨Z2388,Z6193,Z2388,Z2388⟩,⟨Z3088,(R Z7292 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R Z887 u2 2),Z4696,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1793,Z5551,Z1793,Z1793⟩,⟨Z2585,Z6456,Z2585,Z2585⟩,⟨(R Z3315 u96 96),Z7461,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3599,(R Z7678 u46 46),(R u68 Z174 68)⟩,⟨Z1121,(R Z4885 u78 78),Z1121,Z1121⟩,⟨(R u111 Z2008 111),Z5675,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2783 117),(R Z6775 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z3800,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,⟨Z1299,Z5259,Z1299,Z1299⟩,⟨(R u111 Z2221 111),(R Z5839 u114 114),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2932 121),(R Z6988 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z658 10),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u10 Z658 10),(R u10 Z658 10)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5387 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6262,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7349 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4792 u78 78) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6514,Z2667,Z2667⟩,⟨Z3372,(R Z7488 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7553 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2710,(R Z6568 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R Z254 u2 2),Z3674,Z7748,(R Z254 u2 2)⟩,⟨Z1160,(R Z5084 u90 90),Z1160,Z1160⟩,⟨Z2052,Z5744,Z2052,Z2052⟩,⟨(R u117 Z2844 117),Z6839,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3860,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1391 91),Z5289,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2266,Z5994,Z2266,Z2266⟩,⟨(R u57 Z2954 57),Z7192,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u65 Z1692 65),(R Z5414 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2486 111),Z6350,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3205,Z7400,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3496,Z7606,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4852 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),(R (R Z5629 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6658 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3721,Z7797,(R u79 Z322 79)⟩,⟨Z1186,(R (R Z5126 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2077,(R (R Z5774 u106 106) u114 114),Z2077,Z2077⟩,⟨Z2894,(R (R Z6880 u46 46) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z563 4),Z3883,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1471,Z1471⟩,⟨(R (R Z2319 u46 46) u47 47),Z6074,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7252,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z811,(R Z4556 u106 106),Z811,Z811⟩,⟨Z1739,Z5524,Z1739,Z1739⟩,⟨Z2507,Z6410,Z2507,Z2507⟩,⟨Z3293,(R Z7440 u46 46),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,(R Z7651 u64 64),(R u68 Z162 68)⟩,⟨Z1103,(R Z4869 u78 78),Z1103,Z1103⟩,⟨Z1973,(R (R Z5646 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6721,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3762,(R (R Z7845 u46 46) u64 64),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R (R Z5239 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2138,(R Z5802 u114 114),Z2138,Z2138⟩,⟨(R u57 Z2916 57),(R Z6945 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4032 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1505,(R Z5369 u90 90),Z1505,Z1505⟩,⟨(R Z2398 u78 78),Z6210,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3092,(R Z7303 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4758 u78 78) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1803,Z5557,Z1803,Z1803⟩,⟨Z2635,Z6474,Z2635,Z2635⟩,⟨Z3323,(R Z7467 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3613,(R Z7687 u64 64),(R u1 Z186 1)⟩,⟨Z1125,(R (R Z4889 u78 78) u114 114),Z1125,Z1125⟩,⟨Z2013,(R Z5696 u114 114),Z2013,Z2013⟩,⟨Z2806,Z6784,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z3808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5264,Z1310,Z1310⟩,⟨Z2225,(R Z5856 u114 114),Z2225,Z2225⟩,⟨(R u121 Z2936 121),(R Z7000 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z666,(R Z4288 u90 90),Z666,Z666⟩,⟨Z1553,(R Z5392 u90 90),Z1553,Z1553⟩,⟨(R u111 Z2444 111),Z6286,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7357,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z966,(R (R Z4796 u78 78) u90 90),Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6533,Z2671,Z2671⟩,⟨Z3380,(R Z7500 u64 64),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R Z7508 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z4818 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2679,Z6545,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z212 65),Z3637,(R Z7719 u46 46),(R u65 Z212 65)⟩,⟨Z1131,(R Z4894 u78 78),Z1131,Z1131⟩,⟨Z2032,(R Z5714 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z6796,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u10 Z447 10),Z3828,(R u10 Z447 10),(R u10 Z447 10)⟩,⟨(R u91 Z1373 91),(R Z5269 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,Z5914,Z2235,Z2235⟩,⟨(R u121 Z2942 121),(R Z7018 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4422 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 Z1592 91),(R (R Z5397 u90 90) u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨(R Z3180 u64 64),(R Z7369 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7567,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2717,Z6610,Z2717,Z2717⟩⟩,⟨⟨Z277,Z3683,(R Z7758 u64 64),Z277⟩,⟨Z1165,(R (R Z5115 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2059,(R (R Z5755 u106 106) u114 114),Z2059,Z2059⟩,⟨Z2857,(R Z6847 u64 64),Z2857,Z2857⟩⟩,⟨⟨(R u79 Z532 79),Z3868,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5304,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2278,(R Z6014 u46 46),Z2278,Z2278⟩,⟨(R u57 Z3000 57),Z7202,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4460 u32 32) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1706,(R (R Z5512 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2491,Z6366,Z2491,Z2491⟩,⟨(R (R Z3232 u47 47) u64 64),Z7413,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3505,Z7633,(R u4 Z145 4)⟩,⟨Z1076,(R Z4857 u78 78),Z1076,Z1076⟩,⟨Z1959,(R (R Z5634 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3729,Z7810,(R u4 Z339 4)⟩,⟨Z1205,(R Z5207 u90 90),Z1205,Z1205⟩,⟨Z2082,(R Z5781 u106 106),Z2082,Z2082⟩,⟨Z2902,Z6910,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3987 u78 78) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1476,Z1476⟩,⟨Z2328,(R Z6098 u64 64),Z2328,Z2328⟩,⟨Z3072,(R Z7268 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z849 65),Z4608,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5538,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6430,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3302,Z7447,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3585,(R Z7666 u64 64),(R u68 Z167 68)⟩,⟨Z1113,(R Z4874 u78 78),Z1113,Z1113⟩,⟨Z1984,(R (R Z5651 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R Z6760 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3780,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5244 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z5813,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z6965,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z644,Z4186,Z644,Z644⟩,⟨Z1510,(R (R Z5374 u90 90) u106 106),Z1510,Z1510⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6238,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3097,(R Z7331 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4774 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,Z5565,Z1815,Z1815⟩,⟨Z2658,(R Z6490 u64 64),Z2658,Z2658⟩,⟨Z3341,(R Z7475 u46 46),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R Z7518 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,(R Z6553 u46 46),Z2691,Z2691⟩⟩,⟨⟨Z225,Z3644,(R Z7732 u64 64),Z225⟩,⟨Z1137,(R Z4898 u78 78),Z1137,Z1137⟩,⟨Z2039,Z5721,Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z6822,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u10 (R Z462 u2 2) 10),Z3835,(R u10 (R Z462 u2 2) 10),(R u10 (R Z462 u2 2) 10)⟩,⟨(R u91 Z1378 91),(R Z5276 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2245,Z5970,Z2245,Z2245⟩,⟨(R u57 Z2947 57),(R Z7026 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4435 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5405 u90 90) u114 114),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6318,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3196,(R Z7387 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3472,Z7573,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4844 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1919,(R (R Z5622 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u53 Z2724 53),Z6630,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z291,Z3692,(R (R Z7765 u46 46) u64 64),Z291⟩,⟨Z1176,(R (R Z5119 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2064,(R Z5760 u106 106),Z2064,Z2064⟩,⟨Z2878,(R Z6862 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3876,(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R u91 Z1429 91),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2291 u106 106),Z6042,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3011 57),Z7228,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z773,(R (R Z4468 u32 32) u96 96),Z773,Z773⟩,⟨Z1724,(R (R Z5516 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2495,Z6382,Z2495,Z2495⟩,⟨(R Z3237 u47 47),Z7426,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,Z7643,(R u4 Z154 4)⟩,⟨Z1090,(R (R Z4861 u78 78) u106 106),Z1090,Z1090⟩,⟨Z1965,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R Z6694 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3737,(R (R Z7829 u46 46) u64 64),(R u4 Z346 4)⟩,⟨Z1211,Z5231,Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R Z5786 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2906,Z6926,Z2906,Z2906⟩⟩,⟨⟨(R Z595 u74 74),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1490,(R Z5352 u90 90),Z1490,Z1490⟩,⟨Z2376,Z6178,Z2376,Z2376⟩,⟨Z3084,(R Z7282 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z879,(R Z4676 u114 114),Z879,Z879⟩,⟨Z1788,(R Z5542 u106 106),Z1788,Z1788⟩,⟨Z2579,Z6450,Z2579,Z2579⟩,⟨(R Z3312 u96 96),(R Z7452 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3594,(R Z7674 u46 46),(R u68 Z171 68)⟩,⟨Z1117,(R Z4882 u78 78),Z1117,Z1117⟩,⟨(R Z2003 u47 47),(R (R Z5666 u106 106) u114 114),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),Z6767,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3794,Z387,Z387⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2216 111),(R Z5825 u114 114),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z654,Z4228,Z654,Z654⟩,⟨Z1520,(R (R Z5381 u90 90) u106 106),Z1520,Z1520⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6253,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3101,(R Z7339 u46 46),Z3101,Z3101⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4788 u78 78) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1822 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6502,Z2663,Z2663⟩,⟨Z3355,Z7481,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R Z7527 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1865,Z1865⟩,⟨Z2699,Z6562,Z2699,Z2699⟩⟩,⟨⟨(R Z249 u2 2),Z3651,(R Z7740 u64 64),(R Z249 u2 2)⟩,⟨Z1156,(R (R Z5060 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2045,Z5729,Z2045,Z2045⟩,⟨(R u117 Z2835 117),Z6829,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3854,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1388 91),Z5283,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2254,Z5986,Z2254,Z2254⟩,⟨(R u57 Z2951 57),(R Z7036 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4440 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z5411 u90 90),Z1659,Z1659⟩,⟨(R u111 Z2483 111),(R Z6334 u46 46),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3200,(R (R Z7394 u46 46) u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,Z7589,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4848 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1937,Z1937⟩,⟨(R u53 Z2729 53),(R Z6650 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3712,(R Z7790 u64 64),(R Z306 u15 15)⟩,⟨Z1180,(R (R Z5123 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2072,(R (R Z5768 u106 106) u114 114),Z2072,Z2072⟩,⟨Z2890,(R Z6873 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z3880,(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨Z1450,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1450,Z1450⟩,⟨Z2295,Z6058,Z2295,Z2295⟩,⟨(R u121 Z3028 121),Z7249,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4538,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1735 u2 2),(R (R Z5520 u32 32) u96 96),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2499,Z6402,Z2499,Z2499⟩,⟨Z3259,(R Z7433 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3547,Z7647,(R u4 (R Z158 u2 2) 4)⟩,⟨Z1100,(R (R Z4865 u78 78) u106 106),Z1100,Z1100⟩,⟨Z1970,(R (R Z5643 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u117 Z2749 117),Z6716,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R (R Z7839 u46 46) u64 64),(R u4 Z353 4)⟩,⟨Z1224,(R (R Z5236 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2910,Z6936,Z2910,Z2910⟩⟩,⟨⟨Z619,(R (R Z4012 u78 78) u106 106),Z619,Z619⟩,⟨Z1498,(R (R Z5363 u90 90) u106 106),Z1498,Z1498⟩,⟨(R Z2395 u106 106),Z6194,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3089,Z7295,Z3089,Z3089⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4752 u78 78) u90 90),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1796,(R Z5553 u114 114),Z1796,Z1796⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨(R Z3316 u96 96),Z7462,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z175,Z3601,(R Z7681 u64 64),Z175⟩,⟨Z1122,(R Z4886 u78 78),Z1122,Z1122⟩,⟨Z2010,(R Z5687 u114 114),Z2010,Z2010⟩,⟨(R u117 Z2787 117),(R Z6778 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u10 Z1300 10),Z5260,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u111 Z2222 111),Z5843,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2933 121),(R Z6991 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z660,(R (R (R Z4264 u32 32) u90 90) u96 96),Z660,Z660⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5388 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2441 111),Z6270,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z956,(R (R (R Z4793 u78 78) u90 90) u114 114),Z956,Z956⟩,⟨(R u4 Z1831 4),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R Z6518 u46 46),Z2668,Z2668⟩,⟨Z3373,Z7489,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,(R Z7556 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2713 u114 114),Z6570,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨Z264,Z3675,Z7749,Z264⟩,⟨Z1161,(R Z5087 u90 90),Z1161,Z1161⟩,⟨Z2053,Z5748,Z2053,Z2053⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z523,Z3861,Z523,Z523⟩,⟨(R u91 Z1392 91),Z5290,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2267,Z5998,Z2267,Z2267⟩,⟨(R u57 Z2955 57),Z7195,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u65 Z1694 65),(R Z5416 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2487 111),Z6354,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3206,Z7401,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3498,Z7607,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4853 u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,(R (R Z5630 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z6660 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3722,Z7803,(R u79 Z327 79)⟩,⟨Z1189,(R Z5156 u106 106),Z1189,Z1189⟩,⟨Z2078,(R (R Z5775 u106 106) u114 114),Z2078,Z2078⟩,⟨Z2895,(R Z6883 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),Z3884,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z6078,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7253 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4563 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5531,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6414,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3295,(R Z7443 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,(R Z7659 u64 64),(R u68 Z163 68)⟩,⟨Z1104,(R (R Z4870 u78 78) u114 114),Z1104,Z1104⟩,⟨Z1974,(R (R Z5647 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u53 Z2755 53),Z6725,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3763,(R Z7848 u64 64),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u10 Z2151 10),(R Z5804 u114 114),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u57 Z2917 57),Z6946,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4036 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1506,(R Z5370 u90 90),Z1506,Z1506⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6218 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3093,Z7305,Z3093,Z3093⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4763 u78 78),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1805,Z5558,Z1805,Z1805⟩,⟨Z2639,(R Z6477 u46 46),Z2639,Z2639⟩,⟨Z3327,Z7468,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3620,Z7691,(R u65 Z202 65)⟩,⟨Z1126,(R (R Z4890 u78 78) u114 114),Z1126,Z1126⟩,⟨(R u111 Z2014 111),Z5699,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2807 53),Z6787,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),Z5265,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2226 111),(R Z5860 u114 114),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2937 121),(R Z7008 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z669 10),(R (R Z4291 u90 90) u114 114),(R u10 Z669 10),(R u10 Z669 10)⟩,⟨Z1568,(R Z5393 u90 90),Z1568,Z1568⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6290 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7358 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z970,(R (R Z4797 u78 78) u90 90),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z6537,Z2672,Z2672⟩,⟨Z3382,Z7501,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41498 ok41498)
