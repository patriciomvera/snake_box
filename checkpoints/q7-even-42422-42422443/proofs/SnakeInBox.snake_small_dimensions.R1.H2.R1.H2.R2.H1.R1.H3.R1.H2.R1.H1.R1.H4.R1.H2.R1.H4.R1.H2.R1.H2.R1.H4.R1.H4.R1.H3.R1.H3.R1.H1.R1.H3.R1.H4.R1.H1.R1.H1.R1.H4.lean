import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23490 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139646433230876) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 1144040757645852736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 17114521807) (lf 3375425)) (node (node (lf 11610988683) (lf 86868935573534) (lf 11610988683) (lf 11610988683)) (node (lf 855785096216887446) (lf 1022435872064864268) (lf 855785096216887446) (lf 855785096216887446)) (lf 1941675) (lf 95666437472284)) (node (node (lf 14563877015) (lf 7600896323561772761134) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705567) (lf 972865489972428814) (lf 69823216705567) (lf 69823216705567)) (lf 2023543) (lf 1135020364855738446)) (node (node (lf 1368103) (lf 1144040757645852724) (lf 1368103) (lf 1368103)) (node (lf 13960249484) (lf 140750106132540) (lf 13960249484) (lf 13960249484)) (lf 17114783935) (lf 1135001672419213340))) (node (node (node (lf 172037) (lf 6862963501421172195358) (lf 172037) (lf 172037)) (node (lf 7010555477762724118670) (lf 1135020364117442638) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57731139018789) (lf 3440993)) (node (node (lf 1140973581) (lf 6862972516317008347180) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 124808529707088) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1941677) (lf 138547525812252)) (node (node (lf 51129237020685) (lf 927837187193028654) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568176) (lf 720658413683654676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2023639) (lf 139646903238752)) (node (node (lf 7046766629) (lf 9150512904345811009594) (lf 7046766629) (lf 7046766629)) (node (lf 16040714383) (lf 140751985180760) (lf 16040714383) (lf 16040714383)) (lf 3227913) (lf 113254932578332))) (node (node (node (lf 598041) (lf 86867861471262) (lf 598041) (lf 598041)) (node (lf 97318457409704) (lf 1135032458745249888) (lf 97318457409704) (lf 97318457409704)) (lf 135805189808295) (lf 3375473)) (node (node (lf 7674638256168252850316) (lf 9297996777246626889772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 68723839311931) (lf 140752723509296) (lf 68723839311931) (lf 68723839311931)) (lf 16040714415) (lf 1026915282100977708)) (node (node (lf 10671546511) (lf 1035923579323858990) (lf 10671546511) (lf 10671546511)) (node (lf 127008023044291) (lf 792721505414152214) (lf 127008023044291) (lf 127008023044291)) (lf 141303956054201) (lf 136348502524016)) (node (node (lf 11745468587) (lf 9371981919621785370682) (lf 11745468587) (lf 11745468587)) (node (lf 16376332436) (lf 6936804530807277813808) (lf 16376332436) (lf 16376332436)) (lf 3293461) (lf 1116994970222805020))) (node (node (node (lf 1646761) (lf 1116979577060065310) (lf 1646761) (lf 1646761)) (node (lf 33538661720085) (lf 9372063007504822370404) (lf 33538661720085) (lf 33538661720085)) (lf 136904835899593) (lf 3219847)) (node (node (lf 10256524826167014998022) (lf 1026915280557473836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 68723570745373) (lf 87970326216716) (lf 68723570745373) (lf 68723570745373)) (lf 2023603) (lf 963872583899070522)) (node (node (lf 11208532131) (lf 126450682822708) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 855775199403425830) (lf 7047094345) (lf 7047094345)) (lf 141304224719037) (lf 1035914782559158300)) (node (node (lf 90673421238059478307602444) (lf 1117010363385823296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1777753) (lf 1153035866567475262) (lf 1777753) (lf 1777753)) (lf 3457325) (lf 113257214492700)))) (node (node (node (node (lf 1597573) (lf 1135032458745249820) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1135043453861691456) (lf 1433647) (lf 1433647)) (lf 53332555800657) (lf 3522881)) (node (node (lf 43433863667727) (lf 8486529181489698734110) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287171734) (lf 124805308383252) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 130857723248810) (lf 102263641554972)) (node (node (lf 12416458905) (lf 837765195719196718) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1153011674090078222) (lf 17114325179) (lf 17114325179)) (lf 8523800679) (lf 1035945571099918422)) (node (node (lf 10847144907794660253702) (lf 1144050653250650164) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535523139599) (lf 972881983854805054) (lf 44535523139599) (lf 44535523139599)) (lf 141304291885304) (lf 95661806960668))) (node (node (node (lf 1220741) (lf 9297933719155262193694) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715618958) (lf 1117010363385905238) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 128108474179749) (lf 3375461)) (node (node (lf 5435957261) (lf 9297942734051098345516) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 17181728928) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7584211023) (lf 837756401169678366)) (node (node (lf 1279072875734867980) (lf 9298086850338686091310) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1441187618913452080) (lf 846764700808478740) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 13872496543863466164280) (lf 125353386180708)) (node (node (lf 11879653543) (lf 1026922976333529146) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 6936768495413189017636) (lf 62128917192777) (lf 62128917192777)) (lf 3178765) (lf 126450682724380))) (node (node (node (lf 1253511) (lf 837756396404949022) (lf 1253511) (lf 1253511)) (node (lf 97318323159184) (lf 1135033558256894048) (lf 97318323159184) (lf 97318323159184)) (lf 9076870067985174806694) (lf 3482023)) (node (node (lf 1220755) (lf 94565516705836) (lf 1220755) (lf 1220755)) (node (lf 33539064438813) (lf 1022431477910601798) (lf 33539064438813) (lf 33539064438813)) (lf 13577312605488510992432) (lf 95666572099630)) (node (node (lf 1564831) (lf 1135002771931398190) (lf 1564831) (lf 1564831)) (node (lf 8486466154191170060422) (lf 936836693490270230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9445854497302812229816) (lf 1135043454599921784)) (node (node (lf 11745452195) (lf 9372062984415078187066) (lf 11745452195) (lf 11745452195)) (node (lf 48934106587207) (lf 7674737344151785357360) (lf 48934106587207) (lf 48934106587207)) (lf 3359007) (lf 117653516058652))) (node (node (node (lf 9597722763) (lf 927828391100006430) (lf 9597722763) (lf 9597722763)) (node (lf 12819308723) (lf 9372063008604333998182) (lf 12819308723) (lf 12819308723)) (lf 1049465172316979368) (lf 3441021)) (node (node (lf 14429708439) (lf 1035922479812231212) (lf 14429708439) (lf 14429708439)) (node (lf 138551150198956) (lf 1153018271025725452) (lf 138551150198956) (lf 138551150198956)) (lf 8389599349) (lf 113258757996608)) (node (node (lf 8338730055520019054755) (lf 113257214492724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 855780696961564720) (lf 14564270279) (lf 14564270279)) (lf 140754468896956) (lf 1144001175226662940)) (node (node (lf 103915460059301) (lf 126450683084864) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711885015) (lf 1153035867104346182) (lf 16711885015) (lf 16711885015)) (lf 3375413) (lf 117654187327516)))) (node (node (node (node (lf 1597575) (lf 1135033558256893980) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 113257214640206) (lf 34637770711055) (lf 34637770711055)) (lf 193520556769360) (lf 3457359)) (node (node (lf 96217938911371) (lf 1035914783230836766) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524816023605) (lf 124805576917028) (lf 66524816023605) (lf 66524816023605)) (lf 8389501029) (lf 117656804573212)) (node (node (lf 1302675) (lf 927837185984954414) (lf 1302675) (lf 1302675)) (node (lf 17114325167) (lf 1153022669206519822) (lf 17114325167) (lf 17114325167)) (lf 16712130791) (lf 125353251864672)) (node (node (lf 127005338427555) (lf 102261024358458) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322920481182758518798) (lf 936857584882286662) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 17249059064) (lf 1026916379263352860))) (node (node (node (lf 188423) (lf 7600842271570151194654) (lf 188423) (lf 188423)) (node (lf 62125695688749) (lf 9371972927815693402198) (lf 62125695688749) (lf 62125695688749)) (lf 9003074083391570215076) (lf 3539301)) (node (node (lf 11879456911) (lf 1026915279751774252) (lf 11879456911) (lf 11879456911)) (node (lf 12685107371) (lf 124805576359972) (lf 12685107371) (lf 12685107371)) (lf 7449927727) (lf 86870479077406)) (node (node (lf 157234323775502) (lf 9298122879135705120814) (lf 157234323775502) (lf 157234323775502)) (node (lf 1459221259681832964) (lf 1044923084413141012) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 136905775456473) (lf 1144039658604183652)) (node (node (lf 12416524453) (lf 1135009369001033786) (lf 12416524453) (lf 12416524453)) (node (lf 14027448465) (lf 8560136017098110894116) (lf 14027448465) (lf 14027448465)) (lf 3293453) (lf 139646432870428))) (node (node (node (lf 1253509) (lf 837756399626174494) (lf 1253509) (lf 1253509)) (node (lf 1466531) (lf 139646433362016) (lf 1466531) (lf 1466531)) (lf 57731273498697) (lf 3252619)) (node (node (lf 1466515) (lf 8412643133699505373228) (lf 1466515) (lf 1466515)) (node (lf 35738221977629) (lf 720654015100207116) (lf 35738221977629) (lf 35738221977629)) (lf 974965) (lf 117656804573236)) (node (node (lf 88521290481808) (lf 1035930175722176564) (lf 88521290481808) (lf 88521290481808)) (node (lf 4899528773) (lf 7674674279463350894614) (lf 4899528773) (lf 4899528773)) (lf 1024123) (lf 783713199668314140)) (node (node (lf 1417261) (lf 1035941170838618176) (lf 1417261) (lf 1417261)) (node (lf 14564384967) (lf 1153025970828460092) (lf 14564384967) (lf 14564384967)) (lf 3227941) (lf 7516717084))) (node (node (node (lf 1400971) (lf 9150512888952648220702) (lf 1400971) (lf 1400971)) (node (lf 16577454265) (lf 1022398488668962828) (lf 16577454265) (lf 16577454265)) (lf 909421) (lf 3383707)) (node (node (lf 3825410071) (lf 1144008871808729132) (lf 3825410071) (lf 3825410071)) (node (lf 35738356244527) (lf 1153002877996924942) (lf 35738356244527) (lf 35738356244527)) (lf 8389566517) (lf 9060614208)) (node (node (lf 88255274378863047984037892) (lf 126450683084852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 846777895753318456) (lf 15638012101) (lf 15638012101)) (lf 1720444884832141422) (lf 94562295316508)) (node (node (lf 103915728511117) (lf 139646433230912) (lf 103915728511117) (lf 103915728511117)) (lf 1117012018962432152) (lf 3309881) (lf 1117010363385823260)))) (node (node (node (node (lf 1597587) (lf 139646433361948) (lf 1597587) (lf 1597587)) (node (lf 105015240155303) (lf 9371972923417646891086) (lf 105015240155303) (lf 105015240155303)) (lf 1892579) (lf 3277145)) (node (node (lf 7600770206283894702214) (lf 1134993975838375966) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622825) (lf 124807187529788) (lf 16711622825) (lf 16711622825)) (lf 1941733) (lf 7516422149)) (node (node (lf 1532051) (lf 1116988373153087534) (lf 1532051) (lf 1532051)) (node (lf 35738356260921) (lf 1153035863346249742) (lf 35738356260921) (lf 35738356260921)) (lf 17114783959) (lf 138546787385349)) (node (node (lf 3288670247) (lf 1144016568389730362) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 114359947460688) (lf 114912858267791) (lf 114912858267791)) (lf 3547567) (lf 1135002771930857500))) (node (node (node (lf 1237127) (lf 9371729702649489375262) (lf 1237127) (lf 1237127)) (node (lf 91882494582086001678942224) (lf 1135024762163953750) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 108203214782563847118798886) (lf 3457383)) (node (node (lf 14026940557) (lf 837764095133827116) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 1022431476434206768) (lf 1548349) (lf 1548349)) (lf 16040911055) (lf 1134993976576671774)) (node (node (lf 88521357582479) (lf 1116988373153349678) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 7674674278363839266836) (lf 1630279) (lf 1630279)) (lf 136905641238713) (lf 1135033558995271782)) (node (node (lf 15637881001) (lf 9150611983537613340730) (lf 15637881001) (lf 15637881001)) (node (lf 16443449493) (lf 846767995585265702) (lf 16443449493) (lf 16443449493)) (lf 3178773) (lf 102261024309276))) (node (node (node (lf 1384593) (lf 963857187447767070) (lf 1384593) (lf 1384593)) (node (lf 33538930286643) (lf 9371981942711529554020) (lf 33538930286643) (lf 33538930286643)) (lf 66528037642341) (lf 3449251)) (node (node (lf 10182836929063844724740) (lf 1116987273641721900) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723839311901) (lf 828750301762093068) (lf 68723839311901) (lf 68723839311901)) (lf 2023669) (lf 136348368306228)) (node (node (lf 88521290481808) (lf 113254932676660) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416069) (lf 792723705108496420) (lf 5436416069) (lf 5436416069)) (lf 14020088513050675347548) (lf 927828389891653660)) (node (node (lf 33538124849165) (lf 1144027563506122816) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441649815) (lf 1044938474623041596) (lf 119311441649815) (lf 119311441649815)) (lf 3211559) (lf 963883575726948380))) (node (node (node (lf 9887652990688889487364) (lf 963857189192777758) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12013854871) (lf 1022413881831981068) (lf 12013854871) (lf 12013854871)) (lf 614443) (lf 3506559)) (node (node (lf 5973155865) (lf 95663954493486) (lf 5973155865) (lf 5973155865)) (node (lf 69823350956079) (lf 828750301896310798) (lf 69823350956079) (lf 69823350956079)) (lf 2040053) (lf 963883579015348302)) (node (node (lf 8412490009117514285188) (lf 139646433230900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513093) (lf 855787294031331388) (lf 15906513093) (lf 15906513093)) (lf 14093884496544902529086) (lf 1026915279751708700)) (node (node (lf 130304812884133) (lf 1144039658134208576) (lf 130304812884133) (lf 130304812884133)) (lf 1761439) (lf 3473723) (lf 126450683084828))))) (node (node (node (node (node (lf 286731) (lf 1035953265466703900) (lf 286731) (lf 286731)) (node (lf 8707709976289488486540) (lf 136347495825472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 17114521759) (lf 3408193)) (node (node (lf 11611021453) (lf 1116979577060327454) (lf 11611021453) (lf 11611021453)) (node (lf 1107989974287270054) (lf 124805308334094) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1958115) (lf 95666571690012)) (node (node (lf 10805780629) (lf 7896044228741662457902) (lf 10805780629) (lf 10805780629)) (node (lf 69823216607263) (lf 87970460434446) (lf 69823216607263) (lf 69823216607263)) (lf 8523817079) (lf 1144027564110495822)) (node (node (lf 10846892702916925472774) (lf 136347495825460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15839395980) (lf 882809991307231294) (lf 15839395980) (lf 15839395980)) (lf 17114718399) (lf 1144008871808172060))) (node (node (node (lf 303109) (lf 774706001621647390) (lf 303109) (lf 303109)) (node (lf 8781505959783715651750) (lf 1026938369496318038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 107598678076773038304280644) (lf 3473761)) (node (node (lf 3288473615) (lf 7600842279266732589100) (lf 3288473615) (lf 3288473615)) (node (lf 11585104751533025091634) (lf 124809066578008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1957999) (lf 139647037456412)) (node (node (lf 51131384569877) (lf 8412643134799017001006) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441187619047702584) (lf 738678309751390228) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 2039929) (lf 139646433230855)) (node (node (lf 7046832169) (lf 963872581281824826) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074416623758) (lf 127554087092316) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3260681) (lf 117653515960348))) (node (node (node (lf 598057) (lf 86868935213086) (lf 598057) (lf 598057)) (node (lf 797232803100295312) (lf 1144039658134208608) (lf 797232803100295312) (lf 797232803100295312)) (lf 9076870068535266394310) (lf 3408241)) (node (node (lf 1204243) (lf 927836086473326636) (lf 1204243) (lf 1204243)) (node (lf 33539064504365) (lf 140752723574840) (lf 33539064504365) (lf 33539064504365)) (lf 1144045712428351662) (lf 94565516541959)) (node (node (lf 1302679) (lf 9298194936729743179822) (lf 1302679) (lf 1302679)) (node (lf 127008023109831) (lf 828750302433181718) (lf 127008023109831) (lf 127008023109831)) (lf 136904835801273) (lf 138547525812336)) (node (node (lf 11611234467) (lf 1116994970223247418) (lf 11611234467) (lf 11611234467)) (node (lf 134154915709076) (lf 7010609521500759752752) (lf 134154915709076) (lf 134154915709076)) (lf 3162391) (lf 1135009369000722460))) (node (node (node (lf 7379454317793767374980) (lf 1134993975837982750) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025198314593337380) (lf 1117019159479058534) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 136904835899561) (lf 3375485)) (node (node (lf 10256777031044749778950) (lf 9150611975841031946284) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 139100906021037) (lf 1044923083876270092) (lf 139100906021037) (lf 139100906021037)) (lf 1859763) (lf 102263641866298)) (node (node (lf 11476967587) (lf 7516717108) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 140748629737510) (lf 7047159881) (lf 7047159881)) (lf 141304224653501) (lf 86868935032860)) (node (node (lf 97318390292645) (lf 1135024762163740736) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769431) (lf 1153040264614051902) (lf 66526963769431) (lf 66526963769431)) (lf 3522861) (lf 1117005965339246620)))) (node (node (node (node (lf 1138823) (lf 1144039658134208540) (lf 1138823) (lf 1138823)) (node (lf 34637904994343) (lf 1144052852273938496) (lf 34637904994343) (lf 34637904994343)) (lf 1585320401323098192) (lf 3547567)) (node (node (lf 81605370651179753903570950) (lf 1026907583976079390) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1107989973884518550) (lf 1022407285298987028) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 7584194661) (lf 4295196677)) (node (node (lf 14563942553) (lf 9150422825756193669166) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866543) (lf 1153012773601722382) (lf 140200551866543) (lf 140200551866543)) (lf 8523800663) (lf 117656804786262)) (node (node (lf 11745435815) (lf 1144052852273938484) (lf 11745435815) (lf 11745435815)) (node (lf 44535523106831) (lf 104464342810686) (lf 44535523106831) (lf 44535523106831)) (lf 141304291885304) (lf 927837185984806940))) (node (node (node (lf 1351813) (lf 9371720695450234617886) (lf 1351813) (lf 1351813)) (node (lf 8781505959233624260750) (lf 1135024762163822678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003074085041039229124) (lf 3391845)) (node (node (lf 5436219409) (lf 9371729710346070769708) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559987) (lf 1022413883442593828) (lf 105016045559987) (lf 105016045559987)) (lf 7584210991) (lf 86870478815262)) (node (node (lf 1302559) (lf 9371873826633658515502) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 855771900063236116) (lf 13356277955) (lf 13356277955)) (lf 13872496543863466033208) (lf 1117018059967332359)) (node (node (lf 12416524455) (lf 1035930175722487866) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 1153018272636338212) (lf 62128917192721) (lf 62128917192721)) (lf 3195149) (lf 7516618780))) (node (node (node (lf 1384583) (lf 7600896314765679738910) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 1144040757645852768) (lf 1466419) (lf 1466419)) (lf 1908841) (lf 3539313)) (node (node (lf 12013707411) (lf 1135001672419377196) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860077) (lf 1044959921408114758) (lf 68723570860077) (lf 68723570860077)) (lf 13577312605488510795824) (lf 95666572230702)) (node (node (lf 105014031999119) (lf 1144009971320356910) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466157489772093574) (lf 87970997305366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9187586568371679461560) (lf 1144050653854679160)) (node (node (lf 12550791339) (lf 9372080998813587701818) (lf 12550791339) (lf 12550791339)) (node (lf 48934106488855) (lf 7674692312553558081592) (lf 48934106488855) (lf 48934106488855)) (lf 3408159) (lf 6442975260))) (node (node (node (lf 1155211) (lf 8412643126002923978782) (lf 1155211) (lf 1155211)) (node (lf 12416606375) (lf 1135043453861691504) (lf 12416606375) (lf 12416606375)) (lf 9150634525732254580904) (lf 3473789)) (node (node (lf 7895918115861830975622) (lf 9371981911925203976236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138551150198956) (lf 7674674273965792755724) (lf 138551150198956) (lf 138551150198956)) (lf 8121131109) (lf 9060483136)) (node (node (lf 1351717) (lf 1144027563506122804) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 936845490254381104) (lf 15638012103) (lf 15638012103)) (lf 140754468831420) (lf 783720896249823260)) (node (node (lf 103915460059277) (lf 7516979264) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564384921) (lf 1153049061244076102) (lf 14564384921) (lf 14564384921)) (lf 3424565) (lf 1026938369496236060)))) (node (node (node (node (lf 1335435) (lf 1144040757645852700) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1117005965339394126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 827491) (lf 3244369)) (node (node (lf 113811198697611) (lf 9150620975343705309214) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524279119897) (lf 124805711134758) (lf 66524279119897) (lf 66524279119897)) (lf 7315693613) (lf 9060483100)) (node (node (lf 12550660235) (lf 963865983540789294) (lf 12550660235) (lf 12550660235)) (node (lf 17114325151) (lf 1153025967741452302) (lf 17114325151) (lf 17114325151)) (lf 16712130775) (lf 125353386082400)) (node (node (lf 15503581351) (lf 1035930175722225722) (lf 15503581351) (lf 15503581351)) (node (lf 12322920480632667160590) (lf 972886381901316166) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17249042680) (lf 1035923578652311580))) (node (node (node (lf 319495) (lf 783713203023888414) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 1035945569556414550) (lf 62126769446959) (lf 62126769446959)) (lf 1892455) (lf 3359079)) (node (node (lf 14026940559) (lf 1135001672419278892) (lf 14026940559) (lf 14026940559)) (node (lf 12819325107) (lf 1044959919126413348) (lf 12819325107) (lf 12819325107)) (lf 8523735119) (lf 1026907585519583262)) (node (node (lf 1288063580368977934) (lf 1026916379263762478) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1614019) (lf 140748226986004) (lf 1614019) (lf 1614019)) (lf 136905775325369) (lf 1144039658738401380)) (node (node (lf 15637749925) (lf 1144016568389992506) (lf 15637749925) (lf 15637749925)) (node (lf 114912791167120) (lf 1153024869706203172) (lf 114912791167120) (lf 114912791167120)) (lf 3162383) (lf 102258876825628))) (node (node (node (lf 1384581) (lf 9297996769550045495326) (lf 1384581) (lf 1384581)) (node (lf 1466515) (lf 1135043453861691488) (lf 1466515) (lf 1466515)) (lf 57731273498665) (lf 3375481)) (node (node (lf 1220629) (lf 9371873825534146887724) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 720657313635139596) (lf 68723839311925) (lf 68723839311925)) (lf 958515) (lf 9060483124)) (node (node (lf 88521290481808) (lf 102262098051124) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 1153025968278323222) (lf 5436416071) (lf 5436416071)) (lf 1040507) (lf 86864908501020)) (node (node (lf 33538393350181) (lf 113257214492736) (lf 33538393350181) (lf 33538393350181)) (node (lf 16577667287) (lf 891816086486958140) (lf 16577667287) (lf 16577667287)) (lf 3260709) (lf 136347495432220))) (node (node (node (lf 1155085) (lf 9298086841542593069086) (lf 1155085) (lf 1155085)) (node (lf 12416508055) (lf 124805308317708) (lf 12416508055) (lf 12416508055)) (lf 893003) (lf 3408255)) (node (node (lf 5972893719) (lf 9372080991117006307372) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244511) (lf 720658413281001486) (lf 35738356244511) (lf 35738356244511)) (lf 7852564533) (lf 138547525812288)) (node (node (lf 88255274414891845003001860) (lf 7516979252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 855785095008075832) (lf 14564335817) (lf 14564335817)) (lf 14093884496544902529086) (lf 927836086473162780)) (node (node (lf 130304812916909) (lf 1035953265466703936) (lf 130304812916909) (lf 130304812916909)) (lf 68725987057693) (lf 3359035) (lf 1135024762163740700)))) (node (node (node (node (lf 1597603) (lf 1135043453861691420) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 1035941171509903438) (lf 97318524477583) (lf 97318524477583)) (lf 1859779) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 1144001175227334686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622809) (lf 124807321747518) (lf 16711622809) (lf 16711622809)) (lf 15906676909) (lf 7516422151)) (node (node (lf 1532043) (lf 1135002771931004974) (lf 1532043) (lf 1532043)) (node (lf 35738356260913) (lf 1153040261392826382) (lf 35738356260913) (lf 35738356260913)) (lf 2089207) (lf 138546787385351)) (node (node (lf 7046766631) (lf 927843784262795322) (lf 7046766631) (lf 7046766631)) (node (lf 16040730831) (lf 1044949473497514064) (lf 16040730831) (lf 16040730831)) (lf 3383707) (lf 1144009971319816220))) (node (node (node (lf 1368199) (lf 837756396002246686) (lf 1368199) (lf 1368199)) (node (lf 91882494649641645491159056) (lf 1035953265466703968) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 108203214782563297027211302) (lf 3309929)) (node (node (lf 11879587985) (lf 8412553061706957799468) (lf 11879587985) (lf 11879587985)) (node (lf 35738222026805) (lf 1022435874480783408) (lf 35738222026805) (lf 35738222026805)) (lf 16040911023) (lf 1144001175697211422)) (node (node (lf 105014166282391) (lf 1135002771931267118) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630687899719) (lf 8560117993903508357140) (lf 56630687899719) (lf 56630687899719)) (lf 136905641107641) (lf 1144040758115811430)) (node (node (lf 3154485291) (lf 1035930176393625658) (lf 3154485291) (lf 3154485291)) (node (lf 16443285653) (lf 1153025969352065062) (lf 16443285653) (lf 16443285653)) (lf 3195157) (lf 1026922976333217820))) (node (node (node (lf 1646737) (lf 86867861569566) (lf 1646737) (lf 1646737)) (node (lf 33538930286629) (lf 1117018059967430756) (lf 33538930286629) (lf 33538930286629)) (lf 108807751488355205487591464) (lf 3473785)) (node (node (lf 10182836931263069331460) (lf 1135001672419639340) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33538661785629) (lf 846764700271607820) (lf 33538661785629) (lf 33538661785629)) (lf 2007267) (lf 136347495333895)) (node (node (lf 10805772432) (lf 117653516058676) (lf 10805772432) (lf 10805772432)) (node (lf 5973286981) (lf 828752502127525924) (lf 5973286981) (lf 5973286981)) (lf 14020088513050675347516) (lf 963857187447488540)) (node (node (lf 90671650296583557193433100) (lf 117654187327552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430036119) (lf 140750105575484) (lf 14430036119) (lf 14430036119)) (lf 3227943) (lf 113256140750876))) (node (node (node (lf 9887652997285959254020) (lf 9298122870339612098590) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819161239) (lf 1022418279878557708) (lf 12819161239) (lf 12819161239)) (lf 109412288176133264657432618) (lf 3539327)) (node (node (lf 10268893333) (lf 1026916379263402030) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956063) (lf 846764700405825550) (lf 69823350956063) (lf 69823350956063)) (lf 16980549861) (lf 113258758144078)) (node (node (lf 1026913085091496068) (lf 125351842578484) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027366541) (lf 936852087324147772) (lf 14027366541) (lf 14027366541)) (lf 17249067255) (lf 1035922479140667420)) (node (node (lf 130304812884109) (lf 126451354222656) (lf 130304812884109) (lf 130304812884109)) (lf 2089167) (lf 3506491) (lf 7516979228))))) (node (node (node (node (node (lf 286739) (lf 125351842578460) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 138546787516480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 17114456223) (lf 3440961)) (node (node (lf 774698310208405636) (lf 1134993975838244894) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974287270038) (lf 1044959917650018318) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1958059) (lf 8925904924)) (node (node (lf 12416393365) (lf 837765194645454894) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 1044923084010487822) (lf 12819325103) (lf 12819325103)) (lf 8121147495) (lf 117656804655190)) (node (node (lf 88859811084653856798556166) (lf 138546787516468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15839297676) (lf 891817190561988670) (lf 15839297676) (lf 15839297676)) (lf 1153061708850118846) (lf 95661001654300))) (node (node (node (lf 565253) (lf 7600833264370896437278) (lf 565253) (lf 565253)) (node (lf 8781442908838841073806) (lf 1035945568885276758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 107598678076773038304280612) (lf 3490145)) (node (node (lf 5435957263) (lf 783720899605282860) (lf 5435957263) (lf 5435957263)) (node (lf 11585104751533025091626) (lf 15235022940) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 7584211047) (lf 783713205641134110)) (node (node (lf 51131384569869) (lf 8486430111093989425198) (lf 51131384569869) (lf 51131384569869)) (node (lf 1441187619047702576) (lf 792721505279934484) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66527500640313) (lf 139647037456480)) (node (node (lf 7046897705) (lf 8486466146488078221370) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 17181179996) (lf 1712209) (lf 1712209)) (lf 3293449) (lf 6442876956))) (node (node (node (lf 79791760605869320014184452) (lf 1134993975837884446) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318457409680) (lf 126451354222688) (lf 97318457409680) (lf 97318457409680)) (lf 9076870068535266394278) (lf 3441009)) (node (node (lf 1543675923) (lf 94564442964012) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504349) (lf 140750239850558) (lf 33539064504349) (lf 33539064504349)) (lf 62129454063665) (lf 94567060602924)) (node (node (lf 12819095695) (lf 9371981913024715604014) (lf 12819095695) (lf 12819095695)) (node (lf 7896134315035445444742) (lf 846764700942696470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9445854497302812360920) (lf 139646903238768)) (node (node (lf 12550774955) (lf 1135009369001164858) (lf 12550774955) (lf 12550774955)) (node (lf 16376168596) (lf 1153024870511509552) (lf 16376168596) (lf 16376168596)) (lf 3293463) (lf 1144016568389681180))) (node (node (node (lf 1138699) (lf 1144001175226941470) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 1135033558256975974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1117020816129425608) (lf 3391869)) (node (node (lf 10671546515) (lf 9298185928430976794668) (lf 10671546515) (lf 10671546515)) (node (lf 12685099180) (lf 140748226920460) (lf 12685099180) (lf 12685099180)) (lf 135256306630834) (lf 102263641997370)) (node (node (lf 12013838499) (lf 138546787123252) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 828759099197292592) (lf 13490512069) (lf 13490512069)) (lf 140754468897004) (lf 1116979577059786780)) (node (node (lf 103915728511147) (lf 1144031961552699456) (lf 103915728511147) (lf 103915728511147)) (node (lf 12691792317210438467608) (lf 140750239793214) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3457327) (lf 1135020364117164060)))) (node (node (node (node (lf 1204359) (lf 126451354222620) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 963883577471844430) (lf 26941189316623) (lf 26941189316623)) (lf 193520556802136) (lf 3342661)) (node (node (lf 81605370723237347941498886) (lf 9150611968144450551838) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 140752723279892) (lf 1515577) (lf 1515577)) (lf 8389533805) (lf 9060220956)) (node (node (lf 14564139161) (lf 9297996778346138517550) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866527) (lf 1153018271159943182) (lf 140200551866527) (lf 140200551866527)) (lf 7986798679) (lf 1135024762902249558)) (node (node (lf 127005338443943) (lf 927843783054721082) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920481182758551622) (lf 1044939577892864062) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 141304291885304) (lf 963865983540641820))) (node (node (node (lf 1613957) (lf 6862972508620426952734) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 1144031961552781398) (lf 1450033) (lf 1450033)) (lf 9003074085041039229092) (lf 3424613)) (node (node (lf 9731956877) (lf 837764092583641132) (lf 9731956877) (lf 9731956877)) (node (lf 12819341499) (lf 1022420480512458788) (lf 12819341499) (lf 12819341499)) (lf 8523735143) (lf 927828393717252126)) (node (node (lf 34636696838159) (lf 963865984212058158) (lf 34636696838159) (lf 34636696838159)) (node (lf 124258103099587) (lf 936836693356052500) (lf 124258103099587) (lf 124258103099587)) (lf 141303956299993) (lf 1117018060974129252)) (node (node (lf 15637749927) (lf 102262098362426) (lf 15637749927) (lf 15637749927)) (node (lf 12396716465226540187664) (lf 7674674287159932289060) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3244301) (lf 136347495333916))) (node (node (node (lf 1646727) (lf 837756398552432670) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 136347495825504) (lf 3959857203) (lf 3959857203)) (lf 62129454243941) (lf 3359091)) (node (node (lf 1237139) (lf 1144008871808335916) (lf 1237139) (lf 1237139)) (node (lf 68723570860061) (lf 1044959922079203408) (lf 68723570860061) (lf 68723570860061)) (lf 13577312605488242360368) (lf 1135002772669693998)) (node (node (lf 10671546511) (lf 102258876825652) (lf 10671546511) (lf 10671546511)) (node (lf 8486466157489704943750) (lf 1044923084547358742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9445854497302006923448) (lf 1144052852877934716)) (node (node (lf 11745452171) (lf 963883575726948416) (lf 11745452171) (lf 11745452171)) (node (lf 47834326425623) (lf 8560136028093227171896) (lf 47834326425623) (lf 47834326425623)) (lf 3490079) (lf 125351036977180))) (node (node (node (lf 1171595) (lf 8486430102297896402974) (lf 1171595) (lf 1171595)) (node (lf 12416606359) (lf 1144050653250650224) (lf 12416606359) (lf 12416606359)) (lf 1117020816129196200) (lf 3539325)) (node (node (lf 1253401) (lf 1116987273641852972) (lf 1253401) (lf 1253401)) (node (lf 16912982188) (lf 1153024868095590412) (lf 16912982188) (lf 16912982188)) (lf 8121131061) (lf 125353386082368)) (node (node (lf 55528894341157) (lf 117654187327540) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 96767761416240) (lf 14027399365) (lf 14027399365)) (lf 139104597409980) (lf 94561490010140)) (node (node (lf 103915728511141) (lf 136347495694400) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711885001) (lf 1044953867785830488) (lf 16711885001) (lf 16711885001)) (lf 3473717) (lf 1035945568885194780)))) (node (node (node (node (lf 1597579) (lf 136347495825436) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 1135020364117311566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 843875) (lf 3424599)) (node (node (lf 113811198828687) (lf 9298194927933650157598) (lf 113811198828687) (lf 113811198828687)) (node (lf 11511056563710483300376) (lf 124806382223408) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 8389500973) (lf 125353386082332)) (node (node (lf 1302667) (lf 95663954591790) (lf 1302667) (lf 1302667)) (node (lf 140200551768223) (lf 1153029266276384782) (lf 140200551768223) (lf 140200551768223)) (lf 2040055) (lf 126452897726560)) (node (node (lf 8486285992611741450374) (lf 102262098100282) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448519) (lf 108862389321798) (lf 14027448519) (lf 14027448519)) (lf 3416479) (lf 95665028186140))) (node (node (node (lf 581639) (lf 783713204097630238) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 9150621006130030886998) (lf 62126769446957) (lf 62126769446957)) (lf 57731273252903) (lf 3408231)) (node (node (lf 10805715085) (lf 1144008871808237612) (lf 10805715085) (lf 10805715085)) (node (lf 12819325099) (lf 140752723410980) (lf 12819325099) (lf 12819325099)) (lf 8523735087) (lf 1035914784774340638)) (node (node (lf 10805829783) (lf 1035923578652721198) (lf 10805829783) (lf 10805829783)) (node (lf 1646789) (lf 7674584206371291693076) (lf 1646789) (lf 1646789)) (lf 141303956283577) (lf 126451354222599)) (node (node (lf 12416589993) (lf 8486529196882861523002) (lf 12416589993) (lf 12416589993)) (node (lf 16443449541) (lf 1153030367264423972) (lf 16443449541) (lf 16443449541)) (lf 3211535) (lf 927843783054671900))) (node (node (node (lf 1646725) (lf 9371783745845017919518) (lf 1646725) (lf 1646725)) (node (lf 12550824099) (lf 1144050653250650208) (lf 12550824099) (lf 12550824099)) (lf 66528037642343) (lf 3408249)) (node (node (lf 83417800140907063963435012) (lf 8412679162496524402732) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738221912093) (lf 720658413146783756) (lf 35738221912093) (lf 35738221912093)) (lf 974899) (lf 125351036878855)) (node (node (lf 10805821592) (lf 1135009369000722484) (lf 10805821592) (lf 10805821592)) (node (lf 5973286983) (lf 1153040261929697302) (lf 5973286983) (lf 5973286983)) (lf 1007675) (lf 837756396002066460)) (node (node (lf 26941055082509) (lf 1117005965339246656) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384919) (lf 1153030368875036732) (lf 14564384919) (lf 14564384919)) (lf 3309861) (lf 138546787123228))) (node (node (node (lf 80999653353768227677749252) (lf 9371873817837565493278) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577405079) (lf 1022407284762116108) (lf 16577405079) (lf 16577405079)) (lf 892971) (lf 3441023)) (node (node (lf 3825410069) (lf 837765192095268910) (lf 3825410069) (lf 3825410069)) (node (lf 69823350956091) (lf 1153003977508569102) (lf 69823350956091) (lf 69823350956091)) (lf 16980582645) (lf 139646903238720)) (node (node (lf 88255274414894044227608580) (lf 136347495694388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638077641) (lf 936849888300892216) (lf 15638077641) (lf 15638077641)) (lf 1720444884832141374) (lf 963864884028997660)) (node (node (lf 130304007577741) (lf 125351842578496) (lf 130304007577741) (lf 130304007577741)) (lf 1761487) (lf 3391803) (lf 1144031961552699420)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144050653250650140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 9371981930616901648462) (lf 105015240155279) (lf 105015240155279)) (lf 1859747) (lf 3375457)) (node (node (lf 7600842271574581174406) (lf 9298275992726942973982) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 136351858360472) (lf 124807724400708) (lf 136351858360472) (lf 136351858360472)) (lf 2072813) (lf 9060614172)) (node (node (lf 102265185779850) (lf 1144009971319963694) (lf 102265185779850) (lf 102265185779850)) (node (lf 35738356228145) (lf 140747018567694) (lf 35738356228145) (lf 35738356228145)) (lf 16577781975) (lf 138547525812320)) (node (node (lf 3288670245) (lf 8486430117691059191866) (lf 3288670245) (lf 3288670245)) (node (lf 14027448463) (lf 140751448309840) (lf 14027448463) (lf 14027448463)) (lf 3178761) (lf 102258474123292))) (node (node (node (lf 1630343) (lf 86865713987614) (lf 1630343) (lf 1630343)) (node (lf 97318524526761) (lf 125351842578528) (lf 97318524526761) (lf 97318524526761)) (lf 131407277777095) (lf 3539307)) (node (node (lf 14027071633) (lf 8486340038001930223660) (lf 14027071633) (lf 14027071633)) (node (lf 35738222026797) (lf 124806381666352) (lf 35738222026797) (lf 35738222026797)) (lf 17114718415) (lf 1144001175831429150)) (node (node (lf 105014166282383) (lf 1144009971320225838) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687948871) (lf 7674692292762348781588) (lf 56630687948871) (lf 56630687948871)) (lf 141303956185305) (lf 1144040758250029158)) (node (node (lf 3959791659) (lf 9150620990736868098106) (lf 3959791659) (lf 3959791659)) (node (lf 16376332484) (lf 1153030367398641702) (lf 16376332484) (lf 16376332484)) (lf 3227925) (lf 1035930175722176540))) (node (node (node (lf 1384601) (lf 1026907583170478110) (lf 1384601) (lf 1384601)) (node (lf 33538930286613) (lf 1135032458745348196) (lf 33538930286613) (lf 33538930286613)) (lf 136904835916005) (lf 3506553)) (node (node (lf 83572884127876) (lf 1144008871808598060) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570810925) (lf 855771899526365196) (lf 68723570810925) (lf 68723570810925)) (lf 2007219) (lf 139647037456436)) (node (node (lf 1335331) (lf 6442975284) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 846766900637040676) (lf 7047028805) (lf 7047028805)) (lf 14020088513050675216444) (lf 86867861291036)) (node (node (lf 90673421238059478307651620) (lf 1035945568885194816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804116066455) (lf 1153049060572987452) (lf 135804116066455) (lf 135804116066455)) (lf 3309863) (lf 1026933971449659420))) (node (node (node (lf 9887652997286160605188) (lf 1026907583170740254) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16577454231) (lf 1022425976460066828) (lf 16577454231) (lf 16577454231)) (lf 1958125) (lf 86870478536732)) (node (node (lf 10805780631) (lf 1035923578652360750) (lf 10805780631) (lf 10805780631)) (node (lf 34638576082975) (lf 855771899660582926) (lf 34638576082975) (lf 34638576082975)) (lf 2072821) (lf 1026933973798649934)) (node (node (lf 1026915284114751620) (lf 1144039658134208564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906414733) (lf 972880884343177276) (lf 15906414733) (lf 15906414733)) (lf 17249067247) (lf 94565516541980)) (node (node (lf 6936768500368374268044) (lf 1117019159478976576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1695903) (lf 3522875) (lf 136347495694364))))) (node (node (node (node (node (lf 1204357) (lf 1117018059967332380) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 139646433361984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 139652339712158) (lf 3473729)) (node (node (lf 1171471) (lf 1144001175227203614) (lf 1171471) (lf 1171471)) (node (lf 1107986675349635222) (lf 140752723230734) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1859755) (lf 9060122652)) (node (node (lf 14563877013) (lf 8486340039101441851438) (lf 14563877013) (lf 14563877013)) (node (lf 12819325087) (lf 140748226936846) (lf 12819325087) (lf 12819325087)) (lf 8121147479) (lf 1026938371845161046)) (node (node (lf 10847144904496058220550) (lf 139646433361972) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695823) (lf 936853186835775550) (lf 1695823) (lf 1695823)) (lf 141304359002361) (lf 837765192095219740))) (node (node (node (lf 1155205) (lf 8412490003615593103390) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651726) (lf 117655261151318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 107598678076771388835266596) (lf 3514795)) (node (node (lf 3288473613) (lf 8412499018511429255212) (lf 3288473613) (lf 3288473613)) (node (lf 11585104750433446281258) (lf 127558583844968) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 8523751535) (lf 86870478716958)) (node (node (lf 1279055281468375052) (lf 927837188266770478) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047669808) (lf 828750302298963988) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13872496543863466164312) (lf 125351842578439)) (node (node (lf 11342766245) (lf 9298122885732774887482) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 140753058922600) (lf 62128917192783) (lf 62128917192783)) (lf 3326217) (lf 125351036878876))) (node (node (node (lf 1187975) (lf 1144001175226843166) (lf 1187975) (lf 1187975)) (node (lf 97318457376912) (lf 1117019159478976608) (lf 97318457376912) (lf 97318457376912)) (lf 9076843046387410583718) (lf 3457393)) (node (node (lf 10134659219) (lf 1026915279751872556) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 140752723673156) (lf 68723570860085) (lf 68723570860085)) (lf 13577312605488510992464) (lf 927837189810274350)) (node (node (lf 1302671) (lf 1116988373153480750) (lf 1302671) (lf 1302671)) (node (lf 8486430125394151096454) (lf 855771900197453846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9445854497302812360888) (lf 139647037456496)) (node (node (lf 11611234443) (lf 1144016568390123578) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 1153025970023153712) (lf 1761367) (lf 1761367)) (lf 3391773) (lf 113254932676636))) (node (node (node (lf 1006739467) (lf 7896134291938117009438) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025196665124454420) (lf 1144040757645934694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1117020816129425576) (lf 3416479)) (node (node (lf 14429642899) (lf 9371972904725949218860) (lf 14429642899) (lf 14429642899)) (node (lf 16912982202) (lf 1153011673955860492) (lf 16912982202) (lf 16912982202)) (lf 2007157) (lf 1144016568994218042)) (node (node (lf 12013854883) (lf 139646432968756) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 846773497706807344) (lf 14027399367) (lf 14027399367)) (lf 1153060609204256956) (lf 1134993975837704220)) (node (node (lf 97318390292621) (lf 125351037239360) (lf 97318390292621) (lf 97318390292621)) (node (lf 12691900403601495359512) (lf 1153030369411907652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309873) (lf 1144027563506122780)))) (node (node (node (node (lf 1335431) (lf 1117019159478976540) (lf 1335431) (lf 1335431)) (node (lf 34637904994319) (lf 1026933971449806926) (lf 34637904994319) (lf 34637904994319)) (lf 193520556802128) (lf 3440975)) (node (node (lf 81605370723245044590043142) (lf 9298185920734395400222) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737953542169) (lf 124805308399638) (lf 35737953542169) (lf 35737953542169)) (lf 7584194605) (lf 113258757996572)) (node (node (lf 12550660243) (lf 9371783754641110941742) (lf 12550660243) (lf 12550660243)) (node (lf 12819226783) (lf 7674674275065304383502) (lf 12819226783) (lf 12819226783)) (lf 17114800375) (lf 1144031962157006934)) (node (node (lf 11745419427) (lf 963872580610555962) (lf 11745419427) (lf 11745419427)) (node (lf 12322920481182758551566) (lf 140750240350270) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17249059068) (lf 95663954444316))) (node (node (node (lf 122887) (lf 783713200876404766) (lf 122887) (lf 122887)) (node (lf 35737416622125) (lf 9150611998930776129622) (lf 35737416622125) (lf 35737416622125)) (lf 9003056068993060733092) (lf 3457381)) (node (node (lf 10805715087) (lf 94562295382060) (lf 10805715087) (lf 10805715087)) (node (lf 12685107379) (lf 1022424878559035428) (lf 12685107379) (lf 12685107379)) (lf 7449927759) (lf 963857190736281630)) (node (node (lf 157234323775510) (lf 963865985285799982) (lf 157234323775510) (lf 157234323775510)) (node (lf 1613893) (lf 87970863087636) (lf 1613893) (lf 1613893)) (lf 141303956299961) (lf 1135032459483644004)) (node (node (lf 11879653541) (lf 1116994970223116346) (lf 11879653541) (lf 11879653541)) (node (lf 12396716473473078722576) (lf 7674692301558441803812) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3260685) (lf 138546787024924))) (node (node (node (lf 1187973) (lf 8486340030305348829214) (lf 1187973) (lf 1187973)) (node (lf 1532083) (lf 138546787516512) (lf 1532083) (lf 1532083)) (lf 66527500755045) (lf 3424627)) (node (node (lf 12013723795) (lf 927836087681400876) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977645) (lf 140753059471464) (lf 35738221977645) (lf 35738221977645)) (lf 13577312604388730732592) (lf 1144009971924451374)) (node (node (lf 12819095703) (lf 102261024309300) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 140748227002390) (lf 1646665) (lf 1646665)) (lf 9445854496202495295672) (lf 774706000279355420)) (node (node (lf 12550758563) (lf 113256140750912) (lf 12550758563) (lf 12550758563)) (node (lf 12618104419557713690646) (lf 1153024871048380472) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3195173) (lf 126450682822684))) (node (node (node (lf 11476787339) (lf 927828392173748254) (lf 11476787339) (lf 11476787339)) (node (lf 12819308695) (lf 1144052852273938544) (lf 12819308695) (lf 12819308695)) (lf 1117020815994978472) (lf 3359103)) (node (node (lf 1677910037) (lf 1135001672419770412) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 720657313769357326) (lf 1564735) (lf 1564735)) (lf 8389566565) (lf 126452897726528)) (node (node (lf 88253503491431971867082756) (lf 125351037239348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 140749300826160) (lf 14564270277) (lf 14564270277)) (lf 2089087) (lf 837764092583575580)) (node (node (lf 97318390243469) (lf 138546787385408) (lf 97318390243469) (lf 97318390243469)) (lf 16711884953) (lf 3277113) (lf 117655261069340)))) (node (node (node (node (lf 1335443) (lf 138546787516444) (lf 1335443) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 1144027563506270286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1876195) (lf 3227993)) (node (node (lf 6420178585566483398790) (lf 1116979577060458526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11511308769138242289688) (lf 124806919094328) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16980484325) (lf 126452897726492)) (node (node (lf 1532063) (lf 95665028333614) (lf 1532063) (lf 1532063)) (node (lf 1144019321196232862) (lf 1153030365788028942) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 17114783975) (lf 9060614240)) (node (node (lf 1384489) (lf 1135009369000771642) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 140750777221190) (lf 131405666967751) (lf 131405666967751)) (lf 3514795) (lf 1116988373152940060))) (node (node (node (lf 1171591) (lf 9297942726354516951070) (lf 1171591) (lf 1171591)) (node (lf 62126769446929) (lf 1117010363386036310) (lf 62126769446929) (lf 62126769446929)) (lf 108203214782563847118798918) (lf 3424615)) (node (node (lf 11879456909) (lf 837764092986343468) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844221098) (lf 1022431475763118118) (lf 855787295844221098) (lf 855787295844221098)) (lf 17114718439) (lf 86870479208478)) (node (node (lf 1319071) (lf 95665028595758) (lf 1319071) (lf 1319071)) (node (lf 1876165) (lf 6936768486617095995412) (lf 1876165) (lf 1876165)) (lf 136905641238745) (lf 1117019160485757030)) (node (node (lf 15637815465) (lf 1026922977138868282) (lf 15637815465) (lf 15637815465)) (node (lf 14564237461) (lf 1153018272770555942) (lf 14564237461) (lf 14564237461)) (lf 3244303) (lf 963872580610506780))) (node (node (node (lf 1253521) (lf 927828389891932190) (lf 1253521) (lf 1253521)) (node (lf 12550824083) (lf 1144052852273938528) (lf 12550824083) (lf 12550824083)) (lf 66527500754985) (lf 3424633)) (node (node (lf 10182728842672787832836) (lf 1026915279752134700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311917) (lf 792721504743063564) (lf 68723839311917) (lf 68723839311917)) (lf 111830139851395718072385586) (lf 9060614196)) (node (node (lf 10805821584) (lf 1144016568389681204) (lf 10805821584) (lf 10805821584)) (node (lf 7047028807) (lf 140747555438614) (lf 7047028807) (lf 7047028807)) (lf 2072701) (lf 86865713807388)) (node (node (lf 33538393350157) (lf 1135020364117164096) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415303) (lf 1153040264479834172) (lf 135804250415303) (lf 135804250415303)) (lf 3162407) (lf 139646432968732))) (node (node (node (lf 9887580933094851559428) (lf 963857188119035934) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819259543) (lf 1022408384273760268) (lf 12819259543) (lf 12819259543)) (lf 909355) (lf 3473791)) (node (node (lf 5972893717) (lf 927837185984856110) (lf 5972893717) (lf 5972893717)) (node (lf 35738356146207) (lf 792721504877281294) (lf 35738356146207) (lf 35738356146207)) (lf 16712114405) (lf 139647037456448)) (node (node (lf 774711505958748292) (lf 138546787385396) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638143177) (lf 140749837697080) (lf 15638143177) (lf 15638143177)) (lf 1720444884832075838) (lf 94564442800156)) (node (node (lf 103915460010125) (lf 1117018059967332416) (lf 103915460010125) (lf 103915460010125)) (lf 2089175) (lf 3440955) (lf 125351037239324)))) (node (node (node (node (lf 106501) (lf 1144052852273938460) (lf 106501) (lf 106501)) (node (lf 105015105872015) (lf 1117005965339525198) (lf 105015105872015) (lf 105015105872015)) (lf 1876069) (lf 3408225)) (node (node (lf 7600842271574514024582) (lf 9372080983420424912926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 124807858618438) (lf 1531963) (lf 1531963)) (lf 16980484269) (lf 136348502523932)) (node (node (lf 33537050976269) (lf 7896134300734210031662) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 1153049057485979662) (lf 35738222010417) (lf 35738222010417)) (lf 2023655) (lf 139646433230853)) (node (node (lf 3825541157) (lf 927843785336537146) (lf 3825541157) (lf 3825541157)) (node (lf 16040714439) (lf 1044953871544025176) (lf 16040714439) (lf 16040714439)) (lf 3211529) (lf 4295393308))) (node (node (node (lf 598033) (lf 927828389891833886) (lf 598033) (lf 598033)) (node (lf 97318524526737) (lf 1117018059967332448) (lf 97318524526737) (lf 97318524526737)) (lf 128108608413863) (lf 3285391)) (node (node (lf 14027202705) (lf 9150422824656682041388) (lf 14027202705) (lf 14027202705)) (node (lf 35738222026781) (lf 1044959919931719728) (lf 35738222026781) (lf 35738222026781)) (lf 17114718383) (lf 94567060471852)) (node (node (lf 10805829775) (lf 9371972905825460846638) (lf 10805829775) (lf 10805829775)) (node (lf 127007486173379) (lf 8560136008302017871892) (lf 127007486173379) (lf 127007486173379)) (lf 141303956185273) (lf 136348368306288)) (node (node (lf 3959808043) (lf 9298194943326812946490) (lf 3959808043) (lf 3959808043)) (node (lf 14497120404) (lf 1153040263003439142) (lf 14497120404) (lf 14497120404)) (lf 3277077) (lf 102262098051100))) (node (node (node (lf 1646745) (lf 86868935311390) (lf 1646745) (lf 1646745)) (node (lf 31339638464533) (lf 1144039658134306916) (lf 31339638464533) (lf 31339638464533)) (lf 136904835915945) (lf 3187075)) (node (node (lf 1237015) (lf 8486529189186280128556) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 936836692819181580) (lf 68723570810909) (lf 68723570810909)) (lf 2023651) (lf 927843786880041018)) (node (node (lf 2617548835) (lf 125351036977204) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 855774099891798052) (lf 5973352521) (lf 5973352521)) (lf 14020088513050138345532) (lf 1026907583170199580)) (node (node (lf 90673421238057828838834188) (lf 117655261069376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1108004270018969750) (lf 1153030369009254462) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375405) (lf 1035941170838618140))) (node (node (node (lf 95117487743115) (lf 1035914782559698974) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577257623) (lf 1022431474018287628) (lf 16577257623) (lf 16577257623)) (lf 1941731) (lf 94567060045852)) (node (node (lf 12416393367) (lf 837765192497971246) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 936836692953399310) (lf 69823216705583) (lf 69823216705583)) (lf 2007269) (lf 1035941173053407310)) (node (node (lf 1026915284316102788) (lf 126451354222644) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15839396036) (lf 103364831182908) (lf 15839396036) (lf 15839396036)) (lf 17249067199) (lf 1116987273641295900)) (node (node (lf 8707709976289488486564) (lf 1135033558256894016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2089119) (lf 3350935) (lf 138546787385372))))))
set_option maxRecDepth 524288 in
private def p23490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32322f6c5ed0bc319242f04cf982b22aa262acbfb064515762a8855c981706fc605466f8ab6315433746118c92184267bc603064917ce27c85468b37166c2f94cf58cda16641904c8d8aa232342ad4cf38a2a093c678c4f909c933be33d8c8a8c5f098c31786490bd933b613484e499d705b45564cdd99ba0112674c04519ba01f231bcc1b0c01183e31b86590c1d339e127828299cb192431745a18ca216840224ce3905e0bfc4244ce18c5a19643344219843206522e1c65f0b851be61c583cb0df1337e33088b7058e22ba330c2cb05ba25322ddc6610b7533762d5859e99b700e401d828a91670b4416a88b28c9f196432784d68c2f194430b45b38cbe16ca2d5c6610b5533660a7828699af00e401d82868e230fbc2a446198e221c4c03145a3808a168c30c4cd58212056a2e8c6510ba1334e059806299a32fec1904ccf821a018a666c28b0506033407f80ea999702f40ac805f0765332616c8b7e991312fc6444cc78a2e12dc2c24cc58176056230ac6590c29330e30585fc8c73192431c466f8cde17cc2b9c5530ae613541504cc19836198a65fc4c9045a088a65ec13702a932ee2b384dd056d32e6333861e992b32543324cb7897e1222630c41518c1327617d8c9c996b14242568570996702c404c4cb1867a10da657c4dd04aa0ef4199801c995b05545c04cab889a1322654c1b50539329e1ed828a994b12d42bb4ca386e2018a650c5a3008917c630d85f0993f129c2b84c9d8aa2142c2ba45958b2a19922cdc59b0cc6156a64dc33706fd09160e282449933127c5fa4c97851a0ca22bbc5530aed32562ca861f081d324e1a18156992312cc2bb4625864a199433386028b2f165c3124c5d89fa0f02122c24f18b9090612280590481323e2a98559191b31a4645c5530a1212b42b9443b882a10ea644c30b0b09321e1888584990b106420e819499070b8c24f81fe9903319c33a4c7f8836107400e4c7d8a1615c263dc4c918f31994333864298ef2fe43204c75894230f2639c4a718e3154c2b94c6f846a132a636c41709f6125c2164c6b882e126c61e4c6998aa19ba633c6590c6d31960df821298c706ec118821298c30cf421d4c5f816e091a62ec307056d15c62a9857098b70f842084c5989fa159262bc1bf0466084a62ac6710cc5179632485e4852f0a5c02285ef0b4718fc2d14c5384a61392628c32b068d313e01581a702c205ea042c02703e20212065c0cb09c9313629080ea989700a412980dc82af147c0ab4c4987a61392623cb8506ae2e32622c49908d1310e54f83531541310661f834b06920e54195837e987f0d941b3837e987b07142444c3b807606ac0314c39823a0ad42444c378192041406e4c35838212842444c33872a0eca618c03d06d6018a617cba7098a2e72616c1f1049130ae0fb8a329853032406e4c25855a047260ac0b502a128ce01380848b9f19842e745f5821205622e5c5f50cce172a50dc2fd011204c24bfc49709f6159a4a0c80d12fe22445338a1b05de0c1c18789fb1376250460a83f91465307e0888115003930560df84b5057e154c28585730ce616542fa8c150541306e33885f29437286c4fd4c1782820a2a50dca6712fe2244406811713760afc17a85531832305c2fa85950ce6286a60cc13716f12fce1178bf29823154c17f84b5037e15dc61182a49807104c2798493183510ae20b842a97df14842724a1b8aa60fe41fe8a331436142c25985708c1319ec19285998b3218224bfcc0314c6299c5f7897f180a299230ecbf90c39302612784e4980b13d45fbc49d0ad925fe4bf89bb06023024612497f8aa6307c5fb897f0cc6166c3378577096a30624bfc553182230144bf4c27882e0cdc2184c0d89e212546064bf78aa62fc40e581c5128223a425a85770cde166c3318bf6981b0b742ad4bf798222fda5f8c24f056d2fbe5338c0d1806298c533855317e226ec5f7859b0c02198c6138a6518220ae44bfc55d09e225fa613c12b09ea0b8c40689fb02aa23a45f9822f12820c141278515153613925f7c66f17de299a612cc251019304e2a98c26981f154c609859b0cc6303c2fa85950ce6309e2ba857709a211c42ad4c0f8546134c6074c258aa60fcc609859b0cc6157426884d30aea0a8c611c6731843199c2fa4c138aa617cc33782a309aa15d25f8c553182e17d42ca8bf097df154c5f74c0b849a0a82601ca67182626ec6018c0b183f0bbc1818941183b093c0e582b69817302c4bf4c1b82da109a605ca670a06154c2ba866f0b36180460989bb1806302c532852313f616441488323059e23a424f84fd0acd300e6058a6514ce140c291812b13f616440aa82fb18062e3c60cc3051281305e15c8c169827299c2818553060215d433985950bea304c60bc2a3182b09344bf4c1392fe0b144064c0b981630461f9880c981f0a9423a855a9817299c28185531816198c2cd866f0aea303617d89fa981713a45338553180a1572604c2cd1019301e1b8846c980b203416c89fa9807154c15c82e311d225fc1488bfc98030f8c2838bff89da0a442954bfd845e12d417c83210ae62fee3008bf98ce219ba5fbc4950abe0b844064bf589fa15b25f9c2d506492fc62a9867317df15d42bb850b096628cc1fa8a1a82af106425d8193089105560aa805702ad119e02b805d04911196232806108cd) (q (ReplayFast.packedGroup 6 0xd4c5c2866106c22e3421f8b6102022d1c0838b2b018a04345b9805d0082010c1a783ef08de107c2148b5f04be057c06c81731b7f17542e04dbd80ce022c03b8db98b5616d26dacdb51b720e546234dbb9656010401f837b15ba33fc03380d71afa01da6dcc3ef020e01741a7846f1b6f0cdc27f83c49b6b0fac02b834f1b6a0ecc5c34db5869e0d4c1ac8b851a562e0a6d9c253003936c61f8853d171d36be1a7838706a60d7c5c28b8906560f441a24dad80d202b404c457397f2306c2b94dab8c0618046108bf90ae536a627184df050d369e6388da598460a826d1c1af02f5328e0168ca29b43259446582c3132d367e30d852899c333842094d9d89aa0a826cdc1050539366628f84489b2f2a9c5498435153d19861b286609b2b186c33a41ef83de05e266fc2bd05921e7a45bc8b705760b0c1628770916f337c3b782d1116d337e16d82cf0f6518ce66f863305820b4c4564d9385ae1e7a6c8c2df05a61dc22e5c2fd037e286c2e582a49b1f093c5f74d8d98d2157a6c5c2fb1921362628a8cf0813b02bc04e4d87897212226c2c4b518e1360e17b808915f9360612782849aff13a42ae4d7d8b5e16fa6bdc24d05760a8a6bcc057048d35de28185749aeb127c17185669ae7064c1454d71819a03aa6b7c4bd1adb146c1848584868712e428e8343088535ae0b684f3084935a61818ca49acf0b1c3154c878a3612fc6434d6589ea1522327c5050c9d358e12881949ac307041134d5f838212226aec16d04c5356e248849511c1356615784e49aaf0ab45c74d55889611126a9c2df09e2157226bc4d70cc53546225842c9a9f0ccc1de465d8b2e19720fcc1f9091135362dd859e9a9706f416182a69a930af40de82a49a8f13042444d458c3a10326a1c11b04ad35060e282b69a7f0bec2ba4d3d892213bc2ac4c3988ba30e269dc49505ae156a69cc301037a0a9461185749a6f0f8c2064d3582aa2e3a699c44b0a8934c6634855a9a5f092c6784d2d8976110a695c32b068934a66588c39066e0ddc1f881070789349e2ad8cc10545349625b851706d20ddc2214d23896e145c2248443035a11ba690cb9d172e0e2c5834c4d819a313268fc49709f6159268ec6490a4e346e30586529a330cd41de4d1797422e5c1e58b4e9a2b01b404b4d1389f20fb42a44d118b2a1952687c1b908d13426275844f0a5133a60dc846c999b041406e4cc9849a0a8a04fc06d013d30e624c8c38996f032c06e4be3974e2e842928b76847716942ee823a96a72d4c1e58be299630cdc1de4c9b8932326a657c06d1965318e03680989883126427f8c39866e10aa616c49d0ac9302e05e815297fb0f441f848ef835e05fa338c1b708d1199e1f18526855306fc154466186560d2212bc257195d197e0a48c388cb3007c6744657839632da328c4171a11193666d8ccc8aa7154c5fe46498a1a32c2323c3f3199118fe01e8c408c7b154c477463b882a343a2bcc5530af118ce16b86608c57155460542198076086221bc4ab18c5108e05b8c2c854b155415244138826108a06ac02101a90cc620a843682e3008c0b84173804605ca0b7c02302dd01e600f807880f7007c03d4075803e01d203bc01f00ed01f600f807c81c700c407140e18062038206cc02101b10236017808c811700bc045408f805e023a0c2c0330309061e0198186830700cc0c140db8042036a012c025066105d60118174831300cc0c440d78042035a2bac5530ae910e620a84388b8f199c2e346278cce18aa26bc67109ad182e33886328b9319c42e445d38c7e174a2d7c63f0b5d176e32885da8b7b19442de45e38c16178a2e6c6270b9918b632486468c37196432b45eb8cb217aa306c6590c5917fe2ff860c8bcf186c31d45dd8c36179a2ebc61b0bb9175630d85d48b4f197c2eb44d78c9a135a23dc63d08f501162d380448b4b1694022459f8b3e01122cec59d008932462a98c908543155415042a98aaa0aa2151c55505450a9e2aa82a68ab315442ac455f8aa2157a212c4130849109e2098426996700dc6594c4d80723132042c0b70109314601e8c50990707146414c85896631f261bc029186d30a60148c28985701ac6154195807606521a4c03d06910d3601e834c868f00f41a34345807a0d121a5c03d069505e6015817882d310740b4432d88360cb206ec02901b9026e01b809a813f00dc04f444988321122075c03901d5027601b809c812f00dc04b4099806e0262216c417085910be20b842e888f1064223444588321112221c419088505de015817682ff00ac0bf417b805605ea0bec02b02f930362a88c0c8863105c218400f8056003a573c03b1909075e0eb81d315cd23be1818578915323bc454891b0462232a454c233046a22a2477ca05129208bc4774cd98692106c2724bd399b20a0a5dccbd3086a2ee2687c4ad0871343626d84df0a89342e249816d03b915e625885090af1342620e848702f60802388c4f90e212eee589820d1775340e14d8d028a9f144c27c83e90a9115362a684d90a9d341e085815a9a0b040407f85489a070a640314d0193fe0cf44f1400f8096003c0bd4cff95ba2cac0908b8a99df13e41f685448bfb17f43058cee8b3715442cd4cfd97f218a265cc1bf05fe33f2332ccb90cc933f625a866f8aa219ba14bc0f5052d33ee27784910ab715442ad4c8d85f6) (ReplayFast.packedGroup 6 0x190a618cd9f0ce923ee22c842508c614a232ac4590825118e313865488c312641bf8385085602e4231846100c5170e2e1848d09f230c42ac84ef09e232c447d4c3187e62e0e3c280650f112d86226841295bb18b42644a3599621e422eec41719e1174627882c70ab5170e1f0848d094e170c1f9855909a235142b845c38b861e122e2cc770ae1170e24684f100ca15641f987888b73092c6c445b198ee131a2d3c9411489167612f816e819f033c272453180d202b45198dad012e11462608c34883f07240c884bb044503862ce85c30b4e03840c1812b0412025a11cc5a50bba08e21f5c05d07e10f5e02b83f0872f02e41d9435980ba35e21a8cc8704810d3e12381b5036e1532144c36b06950a06085818500b6056a121c47d0705061608583f082eb113451a41739836180419140e380c201641d940c1816a341a037c0bf076601841234065891a13c4169855a8087147c25d8193088901063168606807f067c011803101e23282007c28909c20a02002c3b509c9000601f804107d601bc5c4800116d2001405f80b1016e2e1c57e8add06a60d640338b85170636bc1db8b2b19fe038c03b85ad0b5216f42d980d70116030c062812b01d62d1a002c00116d20fac1a7800517060d741a88359171a2e145c381b71862009c1d9839707320e142408c45094210fc1158242800b00045b483eb005a00145c3835306c22e145c681b718610016016800116d201bc5c483eb069e00140db8063007200dc5a38afd076e2cac0628dba800b311c0008b69069e00b41f5803d00c606bc5af81a916c2057c0da8b73001e2b745c6806f1712010401f8043076e2cac6da825f02e6036c22885b90b7e169c2d7818500ee0824032806715fa0e6404d400181822e141a98b8700022b741a88004818301bc5c4800115ba003c1f5834f07a236c2007cb8d06c20d745c3800586f62e0a000cdc300022d7c015822d07d60d3c0028017001a030c00781b300c6030457e80b3170e0d645c184291b8207440bc40c1801a0d3c01583eb0366018c0618073010e03040ba8b8506a236ec5c1417580de2e241f5834f01c606cc00b801906920fc422e817a801f0d3c5c68c4706c20d745c38b8301c60e5469540059b8600045af8005001e069c0ba435b87320eca0bacb8d06ba2e0c623834f01c6198469584b90a3e11120aec0c501ad003e6238b8d06ba2e0c1b08b87007a00ac1f5834f001e018a071c06f07a22e22007c0b315fa2cac0378b89069e0ec46dd8d2b018a0f645a3400580022d7c015806f17120fac1a781b3000a14dc27f83b508d62e0c007817f02f6313c219835900c607440ae8b61170e02cc2d8400580022d7c0d9806f17120fac1a78a9b000a2e141a88b830852038c298846b0a3a0fc2002c06f17120fac1a780050a620f5c1f8400580022d7c0d98a9b000a2e0c21480e389ca01e60b2817a800b00045af81b307d600ac6188dc3165601cc1ac8b8701662bf4002817b02ee074467f806700de2e241f58041007e0d3c03a85ad0b5216f42d980d7018a2d1c1ec80eb0256022c1f8838708ba0d2a002c00116be2a6c0b284e4800300046e18b2a800301cc0698cff000205d40ea83eb06b6001420f8b8506a22e0c6518039006e2d1c57e80c500ce038a002c041007e000c0028078883f05d400083eb007a07541ad834f00c6001c004806f1712010420f85bf01ae036c062825f168e2dcc1ec80eb069209cc0a0843316c216c66198afc883f00fc2e2435b8082010c0d681b916c22dcc0af825f01b636fc0b7400182ea0754039806f171200fc5c6835d17060edc67f80010b5a01f2000c07300de2e241ae8b83076e33fc595802d07d60104021834f0b7a176c06b80db0002001412f835b16e6114461d818716c105d60ea8175171a311c1b0835d170e2e0c0598afd00ce01bc5c4834f076e038c59580c5168e0f641d88d2a82eb07542d88b8306b22e1c0598afd1b862cac20f85d117060d445c2805900de2e24021834f02e205d40af825f16c22dcc21f854308d9107e2d88b8306b22e1c0598afd06a22e140ea834f083e3714219843f16c2057c61945d180ce01cc01f85d10b5a33fc03a4dc580b211a26e1c3eb185116c60ea85b100023706039806f1712010401f83b7165633fc06b85bf0b8b16bc03e45b183aa01cc0378b89008200fc54d83b7076a038c5958cff018a01d45a385ad0b7a036c12f8b7304eb09d413684e487b709e4272435b80e601bc5c4803f00860edc0718cff000a01d40b885d50b61038e039806f1712010401f83b7165633fc03cc0751afa035a037c35f170e01bc05c8add01662bf405f8b6900b20d6c5c18355170a0cac1b18b8d069e2a6c1bc83b1068e10cc21e843f09122d8403c8c3302ba057c5af8099885205ea03cc1d103aa2d7c214816302f101be1ed8b4706b62e0c1aa8b85065600f41af8b8706c62e341f5804100860d3c54d8ca3035a06cc0db8b6116be2da40af837b06f22b740ea807915fa0e641a28347078e10cc21e81870912175c03785c5013204ac0714079807e010c106806700f2060a619c03f00860834033818500f301e42d585d887b70d545c2834f06be2e1c1ad8b8306560e541ed834487d70fac5c4835f170e0d3c02b835518662e126dac37b19fd05ce020804302e636fc06d43eb87d636d45c383591706))) (q (ReplayFast.packedGroup 6 0x1f34226848b154a12b4553853d154610242d846d58572106436a89950de2169c4b1824d1bfa217c65a83011c1125862268b1e8b6316c465a46d59c0e1b5429f853d1c151bbe1bd83bc8dab137c26d8aa70daa383c2a586ed89b61b6e61b83c08dab105c0fb86db0daa257a2fec2ff0bfa18aa36ac4170dda136c04086d48db7106426d844d0dde258403586d598fe032439085410781110617182b9082e106424f84410daa1cac36d8d130f96279c4f4899113d611347038e1b03e22a9c4ae84170832136c29e8e111c3a11a2708c41913d2120c24381ad1c220bbc17f8223122938461268c8b1c1319cc61082a29c0f042470846db804e1b6a689ce091c0e344c7088e149c3b0dc41de4e159c363852708c4df09b62bc47084e1b954a2a9c5398b15024230a45444e19890e0804328805900ba06cc0ad8aa69a2738247038d1309be136c05a8e119c22056c58a854a9c2f04e41424e1588321fe43d287b90a1212b4709c2f50b4631c2705cb15082e106426d83c1077a0374063837108d206b46d44e0789be106426d844b1c16152c17a8e071c1a384470781f703e22a4454a8421153a0edc1bd8721154213144b94e1195e2341a707caa514e604846f88a889c1b1fe422687fa9c130ae429f8109154e382c17a8e088db700b41c241098db60424027815a9c17105c20c89ab135211344d64e09851a106419186030c0230845fc8c8b135635ec4b84e07882e10644d4896f1476168c6454e05889a2a9a701c10d00c638060da81b1040137f608a8dfc9bff06c40bd4dfd822231fa390ca971522097c54446db95e2335236ac44105c6136c24f86db0daa26ca36dc44109be120c36d87210b0e05242c247218882136c24f87210ac937ee26d83c09bef03240358c7e8e431c8420c8a4b082e290c528844d1a27136c58fcaa70a7a2c5461483c0962b105c20c805f00ba11a2390c7211623136c584caf11a0e056c08183c095e3016405d80b50ca11cae24f8c588db70ae420b849f0db625e44f88a43110e13cc12682f3054617e4672862d082e290c20c8a4b14a2122c252844d0826131c19783a506fd1b6e22084db093e1b562c385648883110452645a38ce630846bd4441882e28fc20c8a47089a119422085a30832105c2328a47147e11342c88ace8b471064523841b080a100c509834d14520cf456544418832105c2328a47147e11340aa8aa6887f0dd4217c0bf076510ae27d856c87cb18dc19243dd894e140c638427f806209fc57a43db8b460f921ddc47d0902089a13fc03316162a1c01a8b1704fe11041ed8035162e00cc585827f087e2c7c2208a8709ba13fc1398c4f16222c241dd8b1b000a0ee458a8df715e109fe0198b0b006a2c5c01c8a8704fe09e41398b1108560f641ee854f163613fc627842f16120eec58f442b962200cc5858035162e198458a842b09f213fc6278b09085e2c7c1dd842116361b541dc8dfa885f06b436d442b806a2c5c3308b1100662c2c66c806106d20dac6898b1b085e313c6fa849b085510be58f8b15161210bc39546db86d611aa1ddc4ff09f21cac2928b150db60eec6fdc25f15e137e606380dc8e571494210872a9bef097c21086d487bb0f742724df582c205da15bc4fd1859073e12a81cf056d37ce21881b30855002600484dd1a860ccc1e28df1820e30a232ac4eb0ca937be297853509c937b605a83829bd702ec68345c38b861e526bac4f51ae937a628a82849bc734c42b84649882a19226d7ca3307052bee0968afa8ed734ec63c8dc68d03146c60445c38b861e6c340876b0f2e141c3c9c3f70f191dae3408de90f1a13e4280850d1bc61e4a340c5c30f3637ac6f4876b0a1e1a0434184f90232046c63f8c08946b13d42c38c2c8ed71e3c2e1879b07f61e2c1d3878d146a1e5c1f18d1d0f26106463a876b0822123c1d384a90c4618b46d784ca9bd7170c3cd8de907fe0fec3c7878b074e12dc2be878d0f161e4c19e8155172e2e741b3834a9a3b12a420a84551a3937a62e183f70f35379e335862d098d170e2e1878e9bcb14546044de3883230226efc44b098d377622c85269b83096c21245c38b8614243c9850b0f1a140c6ee87968b871e2425385710cee178431686730b2a170c3cc8ddf0f2e13d46e08de1893a2fd26e0c2b905c61dac3c28235091e371c265844b074a12746e081e100e60e0a6efc4a70ae219cc2ca85c30f3219ec2cc86770c5a15bc29187890b22377c15c82e30ed61e1411a82910651377e253897f0f2211646e38bf5093e1daa6eec4191bb713e46c74dd98cea186c2934dd797f232d2613c4ff184d37560ca82829ba711346e8c4a51b8d346e2938d1b0661373e6388477054137362948dcb8c3619126e4c23503b9371e24782350991370e22c84c89b8305ac0b6842d0f2136fe0d9817e946b28d43c74db588ba152a6a2c33d190a19dc308838c946b28d46a28798946b127451a879b1b6a1e5c2c38c589b7718dc1904db589da1e126d8c1bd054135162788784946b28d433984d1193e1e5251ac4e70b2a35143cc8c2d0f0a13b427987970f2228d429e8c409b5f08d43c44d79889608b42644d458b861e52623c44b18813116253850308b216c46384b8385f6182463849198b86123448c855b09e223e248cc2df11f1170e24685c317060fcc2af855905b213a448c4c338c4e) (q (ReplayFast.packedGroup 6 0x34aa628c36518a138fe2608095045538ee15d82331c7533d6169823319ea019271ec30917e138ee1788dbb0bad38e660d82a09c6f11c423a8da6994f055c0c98ca6999f06d466741418282318a71ac06100b6091a719c03101e61682718c4f7085938be059839d028e318a716c4c1074538ae0d28e2981f21682713c0b71c09389612f80da9c4716fc06c4e219a46119270fc47d090a07fa683c0bd1a0d38760388488862b12fc18a85849c370b4c1488cfb1a22342270ccc790995385611984c887af30a41df422980b60f5a110c229090a088210ac4ab0429384622e80428857125c2154e0b8cf615da6fbcdf706fd381e29083de8c3b122c5b04019993e18742084015802a006408e4e0580d628ca700c48d0ba137e62748de29bef1284519838082bb03bc0ae4df580b2054a6d1c12119db019c6764d9b88ca309e24c8c26831308440c44ced814201da21ac12b02a9081e65e8b66831310d40c441fd83fa120410346bd86ee0fc213ec1351ae1022e03380a10115033e06780ea84ef09dc13e84e484e309c467646bb8d7a1aec0314007800e00340314c5b8286316a689c5410b9e341a66bc0dd09f2032a62dc3d5161131160d38df481af008406b4145828a3452588c4fd0ad12c260808d7095e302b451945f1804e02d403145d785760bc431545d589d2156a2b9c2f5037a15ca0f0c1431ae1076e0ed847503c105be0af85d70be217540b78183045e0a5204dc34b069a016c00a809a9477086c0ca8013013528be0368c7e93fb38343fb4205890e08124f9c2f5060220f2102c2050db6080a4b0c4c51541254e22a89f281af32842df80d68e5b02b403480968db7105c20e8da282eb105c20c8a3702ea28ba2f4c10302b5009624f84db004a15b22ecc06901350f461b483d08b9f016402b829c8883017c030829c8757122c6224187882e10640c3413b82760542147c04f15e108e609a8284836311344fe418787561b6c084c45508b2200a022c0fb1bf1009624f8025021201140c38aa70a4617fa0c3c44102a901160848045004a136c24f8187051e2a5a0c3c4170832061c227896f0522279a0c3c971052227a2084c045004a148c20b8419093e042411c8aa70362127c08480250a4608e45538045082e061a11cc417083206e4235805f053908de20b841d1bfd06c651d84591489061e2278455147905c660d85e8808b009429184170832119411b872d06e608e40128523090e127c0e88aa7008a043414e81ab036a06c40cb8a93152a2a44100815f030e17642e7817108420dec54e41878832106c0c38183086a083454f8a8307320d1a022c95312c2136c0224961952e106470786db12c2115414887ce92a7105c20e84db00ba041c0bd83c50e420dec70789608e5b08e411b80250a46136c2ff872d154e14944a983bd090e127c1bd8e01152d254e55385250a46136c1e08d9b152d1cde26d83bc8e5b08e455145ff882e10642324239893e08dc2f385fe846f127c11c8237162117fe683815b020637ea11ccaa90bfe0094171849f04711b6e20b8419101a113c40242398a46105c20c84650db60f4454f803518862a8429181d1154e1cb454b837f034a0edc1c18a8903ee07c401080f50e422a542c884c5015608e42bf896312a60bc454d472d89be138c086829d07e206ac1ea828b0ddf15fc2c846db86de0dfa2ffcaa50bfe2a8a328c417083a06cc0bd45e7809e016405c80bf0ca116962f385a487a3106420d83d106911a16342868700c51b660d682828dab137c2718cd68bff102455045b1805237da220c23715e2056c02e80fd00a7137c2718419083a0a14143830f0329009626d849f0aca0b8c0128053051f2c2411bc04f00a2056a029c591046e0a3c029802b0052014436c829d0e410a3e20b828f0b6217fc22689b90e5a37f42bf8441111917fe4e187411bfa15fc22088968b6310644de87371bfa15fc449844185e62a6a1d5c41708320ea64038815089a203a147c419082e119455342378832105c23289fd13ee3814501402589b6009410fc02d00520f12012c49f0882381c552849f05c6136c2b285870b62381c15c841708321b5410f83a9154200941de836d06f608dc55386711c3108de22586da804b0ea455084190836136c2a0853d07da0fa41f78a97154e0d2454f803506ae0eac54a8237004a383c022c37b0ddd00960d28961051e316c0fb837b15222a740118421008a17fc0124c5b83a2196453943ab83e2344c1db83848753106420d81d107560ea42048aa30a8214f41f683e9152e2a9c1a481a5098a2a7c54a803503e2383c5398961051e196210fce070832106c2d38e0b1536316c1d28409154614f41f683e9154e0d2454f8435152605242418407062e087c1d14e0b85ea0bec42886e51bf9316e7038aa1191619e433d85970b320c8c192828d045a316c26f84db077a152c1bd844b1c31344e0f881ed1c1e2c7e3908961882e10643d587a9089a1e9a36ac41708321b5440987b11016206425284f3089a122c26d8aa70a7a2a8c1de8409065e131c61984128dab1b5422586db07de150470781f703e22a544b083b706f61c8455084c5130d258626d86ef98520f1236dc4df09b61b6c2a546d589b62a9c70d853d154610243778aa08b63381c20b841909b616c44fc8a0112c2281a2d8ce07082e106436a87cf0fa2) (ReplayFast.packedGroup 6 0x194c4d54f21852213b4294495187c62ffa329c3f9134a194c5fc89bb1e4627044a88a351e413c8e2858c9e92a33c84483c2b707fe1642329c9931e42378415c82b70c8218041fc89a50ca60f841f189bd0b0e27044dd84a712a2112c6e388bd004a3c8c4ce8451120e0be43044f239e1e122c791495187c213f479489bb1bc20ae41948235117a00944a84f29851a3c9e28a854a92a314542a5829b19ae0f02329cf21056e194c1fc89a51e4e27042c389bd0a0e2ffc4a84f2793760fe44d2850b07fa26741d380189e4326fc79083ff026e163c5d24f219e4226aa792c5030ae13c8e65889b49e430fcc3de4f1f988226d278ec2b91bc13c6e17d87c483e307c47134f1986de00b401b80b1199d3c5e1718c989e2b040c6144f13882e34a46248cb09def072c6a34ee58c5a17e275bc0c501ad34466888cfa9cfb105c7724dff87ee3ada008c2c11cf9002600880089ad7142c77b443b8a1210ea65dc4931ad519561718cba81c305946ff403380660382231c493089e35ac23186548887145c2214f118c5a3c3a6e5c4591bba372c787c4a9074e131a786c1bf0541355625483a71aa93c2e15f82c1103d3c2615f82bb0f5d3c1e1d384ca9e0b129c2634f03883212ec61a43ab87ba19d430d83ab08123772780c6491bba0cbc1f083bc9bbb13ac6ee4eff8c36373a72fc4eb1cbd3bf61b783c49df70cbc1e24d618982358277cc45503dd102e1d3840a92d312cc4b44ef7896631c277ac1c104493bce25384b310dd3bc671b8d309ddf13046af4e5f88b2074a224ce5f08913bb623e8eec8ab312342ac4eed84860e141b683b29dd7129c2598a10802f005c08e4ee998d232120c8c1c903213b9e2818c9e9dcb10642328ace82e309340de816d054e05c41334da785fe12d40df8da69dc7387408e4ee1849a25e276fc4d9050d3b7625a8df89db712cc2b8443b895a10ea76cc1bf054d135e12684d70ba128ee0d48a3a9daf0bf470a4db384a236ca76ac2f5181d154e14885030aa5177e5fc85de9c9f03ec7274ed185f23612764cec91da13b4e2c885689da3236c16c87769d9f02541104ecd85b20afc4d84ecb816a3352756cead12ee0b443ff4ec985ae0b543ff4c6f891e31ba763c30f1ca13b165fc83dc9d87129c2468d308abb0b642ae4eaf9d5e0b643dc4553859e154a6e7c5f70cea373a760c2f912093afe2538df89d7b0bd4178893c9d77166473b4eb98236046463f4eb787f60d1275ac4bf18693ace1488cf49d5f0aec7574eb18c5624ea757c2bf0f493ab616c82d30f493aae15884889d530bcc1504e2b85c638aa753c24f06120b8c6a04ea58216056226ac29109a9110e25b84429abf127c0128d5e9d4708cc7314ea185e20aec14881730bad3a7e31686229d3b0bc432585991d19336e1198cda9d370a4471d4cdb8956132a26ac2cf09a9193e069826482271054327410f89be093c183811319b6043c63f4d7981fe32a20c8c1911af13a6627b8e529d2f0d842d04e9591ce11344754e938a22110a270c4dd09c2152a748c44b00853a3e01d803d08913a3611983249ce312947384e8b894a115428284389d13115428285289c7b071471e416984a205a2743cc5302393a161878d729d070bc40df82a49cff06fc1788e7e888f147c22348fb83260a0a317c05f00ba11ba26ac48f02da116447d842509aa18ba6aac48b08b2131a619cc33098d084e2f2862d042613240c08d549b7706fc1198dbb0541111625b851708893a0611a83249cff39dc3018c21054939f615f82bd0f01370e2458dc29cf739ec42982f1106d39ee17982f7121939e615c8c1c9cef0bdc192411f823e04845bf4e75913208cc41b4e7385a22112738c455099139be16a882894bb29742278a649cdb0df424448fb891623ea735c2e3048939a624584590c9230cc2644e6788fa0dfa732c32f06fd398e25584c89cc31174659c511088930761828c1c9297252c65988f09cbf00f41a0801c835706ac0ca4e5d8172381272dc48b089a374c6198d6a9cb3182c320494b846a08bc4a54d738a3e35ca72bc45514b13956035838299d302fc1244cb3846622aa36cc223196608aa216c42d08620dc46038ce90db1394e2188df302ed074e672862d084a074c2644e518326147c021828308960a342944d798976088c6bc84449c9f031c07541698392063c0b44573895615ca726c4a10709392e61883dc9c931104723c1b908dd3916167822f1c8706ec6854e419ada121471e4cbf8976010c0c9844b197d38e633184771c7138ae0e28bf0868b055c021836b068932ae1198caa8c1312d411986090aed37366e684c89977127c0e28cba9c4b0b740dd8231181a342c2f1866c9a6334c46384e158ba233046b34db1849a0b141514d87849a0b0c6d8446189ee11820cfc4191b0d05be0cf816e9a3b143468e4cd9807a33621b1c3631c5515ce2468e1483370af42b94189833606226fcc5031bf135162598d449a5313fc6944dbd81ea389251dc0b1147536460508dbc8b3b067c2ce4cdf8586337a684c2dd1b2119562828d08813306cc04c428f88fe0a3a2f3c47f0bcd19262458654840b11fc10241ef895e19220d7c1af03dd30e627b8c389ab712346ad4cb189fe32c231dc5090c7508660d48218884706d421147878b861e1a578c06915e109fe017827e8bb302b42ec4d2b86ca)))) (q (q (ReplayFast.packedGroup 6 0x225c18c831b1b99225e29484e9091a129c28183dd1c9619dc18f8adc8a53123427485290ba9205625d8d5e8c130b44304474185be3bc239fc4f51bc90a5e40a8a03052e270c1228117112e055439f8a6d0b220bec5d28d5707e62c44535473f8e7e1d0414b89c30236046463f89ab13060a5c4e1811702aa164c5d249ab8e7e1d0414b89c30236046463f824507e629ac4c1c2b71bc223b627e857b1ab11ff624f856c852f2054476829714da0fe444b83010ffa19cc6108db1130523b64768a6b09fa0a5c4a3c591185923b647686730b2a26ac67d8d2914b523b614b8a6d146e1ff46428301136a287a14bc297128e0ffc44b83fb143e280c50985ca852f0fec1fb8a37052e15fc50f83ff112e12fc5268d5f140623b41798d49057a17e42fd8c1b0c721734300812f0646037c146800f0302064c4f64a4d8b260a5a4f6ca3f14c50a5e4f682970bf617341ff889707f6286c50f429787fe225c17e81bf056e29ac4d582a484cf093c0c98d73194e0a0c07f81e0834719cc61086750bd619dc2f08ce5092606f412682c31b0e13cc0b68cbb03ba098c0ef826705ea109c1ae81a3052d284e15d898293db321c4a349af896a19ba4bac301110523666eb866291070b3460747fd8aee15d46458c91096a142c5318a1f128e324c51b42459106236452a87fd048a26bc4ba824d058a0a8c661867b188918ee6458c810c7524e63038e8c91b3284c46c8939149a27b41198245135e39fc79e4a138ffa09144d782bf13d9236679d8c1b0c0212fc5268a1314a627b419282351abe236279dc245135e3cec1514f438a1631c2441c88313d928fe2868c609427284c2ab8a3f12723aee2c98c86947f284c79e8a3f048a26bc76b8974947f124451f8a1307ee34a2441c245135e0bcc17a8ebb11053d066c38c231ad5166e2cd82a6937f06fc4df4f3f8bae3b947514da58832105c2354cb985e6291e15e8e809427293452a8245135e12342538a1311b206f416589ed14530bd4337c66f1452134c6d24a2998e213443374a1394aa123412289af12ea380416384f10cd6198c65c862d17f224e40e089ed094e123412289af05ea3b1c645850b148e28a465f8c93061e284c6c588829e7b0ffc4414f3b848a26bc12689749de312342ad442d85ea11da0bcc1b302f1091612288d9022e1ff421682ad13da055416a83051de224e2785c01b069910b63fe824511b2293408b842d13da055411a8b691c4e119c6148cfe9de308bc1208b669af313f46c74c45992215dc2ba8cb5142612d42858a471272324c514442d93da10b452a82fb1e1510b628d8f3b127212fc643824f1de2072c4f682ef048a0bb42b08563085a0a0c1458d79044510b652689750a3623646228193085a291c72d8a3e98c312bc6304ef19e763bc26a8c5631aa2132279dc9ed05ee220c17c8ebb87fe2952650c50b1bc531ae0d6800e848b091451f8c6b14a60b8c4bf8ea70b2131ae4f681171106091451f849b082e31ac17d82f714aa195c49c4c6b822e05546508ebb14aa31ac2be8b8e98d709146358a3e9d77155c2b7858d171d328608b888313da25d416983051272293403282331d7619b2122c24505c6164c12282e319423c2e08b8882994327b4095815519423c2c1848b8e9e170bdc7854ca194a60ae452a8cfb0cc62fe464e8d8b14520fd4509424592ea38f452a89ed048a307449c8c9914a60b4c67d866317f2328279ccbf918e53cde035801c9de3307449c4e398ade164271bc2f51c6e3bc471c855a9e17321c49c49cb9e161f1416c89ca808301041924f3599823c32799c459089e27ea68dc507067a12bc68d4d27859a349a798c66319f5199e28386669e5f0dac1a344b189620cc2796c2cd0fad3c7e02186529d8f0b0417a8d309a37113c68d4529894e140c33586690cc618b430d8bf9099214a418e83dc83bf077c05381dc9bbf139c26e8ec69b3b12cc25a8900994b140c7738d951bb9328625a8d690aee0be44304c4985f23292618c50b0fe127066348576937f0bf415249bd85fe15da4ddc1bd06020a9223bc5770aea11dc6ce4893889a224a4dac3fd112d26ae1668814934b129c2bb48fb889a07ba2f7c4dd09b223ea14acca10bde0a524cec2bf1cfd24ae2818c311dcd213e25484ab12551ef6335862d0ae5169627c854888b7169422d4653909e26744d58653137e26ec3de83f31e5a19cc33c85950b2e34f420689b5117b0f84658484f9356194c4df89bb091a1ef41f983a7081e188c30f862d0b2a3c3c69e844b1e3d1976036811c8ca726ac4dd82b7109e0e9432983f70b0e26944de8d290a0e0f8c4da84110cba3772329c8bd109e0e9415b89bb09fa194c4d589c1080e31241e083e107d2006428189bc9893101c071849d09fa032461b811d00d60e1419a8337076e11a42c889938a26152a45ec84f074a26ec27e89ab07ea3cb41fd89a50cee19e44e0862d0b2e129c20883e107c60f0465889bd186e26d428a854b0916377a427c653056e055424e89bb09fa213c3de837f1caa0cbc19b811d136a034406483c118920fd479683fb134a19dc4e08ce50a1619244de851509ca264c0128b83117931260688653135626741d38aa118a631242bd84069e5b0fd44d283fb1e462702795c2911aed3ca61cd84889aef0bec62a8d769afb35f40ae4b83894e08d416a8b828ca7) (q (ReplayFast.packedGroup 6 0x14e0158053018e024a074c16d1565031e01581ff159e04d414c8d0d018e02bc11a8ac1049202ec55440c783fe105c06381350e661cc407483ed1a0503a61478aa8818f04d411b8ab508fe106422684210e7a1cec4c08ac702da0dbc0578d030bce020c1c14093805607fc02c8acf00a708e466a8aa88057137c271802b162a08e40298a6d05060a1c09d8aa8812306b457340538832105c01584650a7a08e458a86d509b6014c6d481ad0279014e0158419082e119426d853d04722c5436a80df027a014c01581390832105c232858f08fe136c2b68025040a024c32585990c82172415c853d162a07fc26f84e3035a0a0c17780910316021c07480c7046a04ca074c2b9004a3a0446e409180a600ac09c858f004a106420b8465040a024c325859908fe136c2b682b90a7a2c544a580c7110e39dc49e40538056106420b84df09c6014c23481ad17a5014e36a84df09c6106420e805500c2014c0728c7f01d2052c0488dd481d3018402980e900560dac1ba81390832105c232858f08fe136c2b68025040a024c32585990c8a319c15c853d162a112c241848707460e74063894b029e089a1ceca2d149607bc50b4239882e106402dc05b1b8904ce099882a818f137c2718abb157a102454a8325157202f40ac82ef0471024e20c841708ca14f422586d503fe137c27184db08c6122c1ce8ea3005a0dc41e08469035a0a1c0638c7f0bc6292c4a28f0f0316024c50e45e388c6122c751847f094a374c26388ab074a062c034838288c7105c20c88e71ba229621cec47f0832122c1bf83a5098e133c252823511d5081601584170832119429e84db077a07fc20b89f9083200ac232858f13e2009446686f509b614f409c844b0daa137c2718371078211a40d68287018e31fc10286450c1a32ec4b3420588322804252841713f2122c2648f0f0462276448e80930315076e252876a827b328c1de41398832105c015846509be136c0db867100b60ddc1248549004a163a015c1ff09be136c01585471cfa04d620c8134805700ac2c840af882e106474a4059882e10644fc844d140100ae26f84db0a960fbc102802b00b22a9c05784df09c6056409e8e1680b3137c27184db0a960fa420c83ed19b2081401581ff09160f8402c839d074a04e450089f1094a076c263413983fe016426f84db0a96138c1f4841907da3364102802b073a0fbc2318139049206a462d82868273016455f894b154e062c09c815888c702f4553439d950a2b2c241841907462b341c58a1d13b2234c72d896a840b137c27184db0a960fa420c83ed19b20f840ff80590906105c4738a5913f2290c518848f046a0e7410283a314320cf41d38ac8840b07fc20c841714b212941028a42873b11fc02c84db09be152c20b873107de1b54578838314a60e74071442787de30a2102c3a50996076e74f8410805707fc015805909be136c2a58419089a2804475823503b610845558deb1521076e11a848b0832260427982cf02da109c5578631076e178c5458ab103b604844094135826a11642268a68826b105c20c8e5714c1016626f84db004a17b4012802b03fe121c23f858b0e8a2b3c02c820501f604d4074846304023054554446383fe00ac012858b0e8a2b3c02c8205026a03a407d8cc5004a08662c58aa8826b393c09a8aa8840b137c24384e3082e11fc20c841d050a36a410c820115522b0405a810302a208cc187893f089a251202cc41708322b3c55a8ac3151a097c4be402b89be138c20b841d02f6313c0be805900ba0a1c012802b01ca17d42c58cf8805700ac36a8c7f00d600ac36a8c7f083a105c0be8c4f02f61b6c23182048e8b162c20b841913f228042268e7c8beb137c26d85ed8b1e151a231c4e309be0a0c156806d17a6062c18b41398906121c18780530272089a13dcaa712c22a52131c27b044d07fe4c3874503fe271c0878263046e118c2f68aa9051e17d22f6c41714be23c40b68ab488c7098c14684630a8217b2231c41714be106453382970b16118c01288f08bdb1bb4131c74503fe271c08782630b1e105c52f841d004a23c40be816d02aa2a42131c74503fe271c087841709be106426d826308ca2c542a4837708d237d455441ff882e106426f84e309b607fc2f6826308ca2c54536854905060a1c1bb84691552016409d45ed930e163c5038bef053e105c52f841d004a23c40be816d05ca2ab2131c41714be106453384df09b62b720ffc9870bda07fc116828d140e2fbc20b8a5f04c623c410280b7140e2fbc66a8a988bdb07fc116828d140e2fbc14f841714be261c6168263849a13cc0de816d1a1617b413141ff83fe0a7c172829f181d30b64788c0f804a0b9a0ffc1ff140d2fbe15e82c117dd07fe20b8a5f090e11fc11b898703fe0aec67588f097df23c40128a6e973315241bb8670945f03345174add8a8e0a5c2278ace94db137c20b841909b611940d68a6b8a920ddc234418b8906121c0c5822494c70dcc1d94a55882e29524c4c3751b4925f64c4897d089e260252dc813103a115440c4a37946e2cca52ac4ff1b1d294e1b98cd2949b367c334443b996a320421d4a3782422b9250fc233178d284e1768c1c94070b042af49ed9b662fba4e1c4b31e4926d62488cb5089a3c4433b49ab896e145c7474897972a0e2c5cc452989d2123425385030a52) (ReplayFast.packedGroup 6 0x2a3c061803280fb2a8401a8a7301522a24553836100ee2a440d08037005a121c23f827b01d208043618a2f151e02340908aa4806b2a2401a80ed01ea03bc07b8a97151e2a8c1b7854107aa0fc201ac037005a2a8401a80ab152a01f410e8a2f0352137c271828a80fb06a403480ad09be138c04b814d028a0a2a01acaa700ee2a440d0802315420d8401a85a10c26167c2dd8037083610740168069003a030c544841708322a946fd80d701b21c8457885411e32009403e827b14ba0fcc1d7403589b600d40188a9f151e0d9404983c080ef2a9c01b802d082e11fc20c841d083601dc5508361046e2a5c0d28aa501222a2436d802101ea2a5413d8383015602b4034801d0186029c55180db0a4603cc06b873503161c9a079c12315e207dc54c40db86de2a8454a80ab04f62a9c1b0802d083201f41f483ef0cc2018c54f81a7006a365c22d40a7952e2a9c26f84db07c214942a5807c812308dc54b8aa700ee137c20b847f083a136c1db8aa30a96149403e81af070501f613d829680ef08dc20b841d00ee07440be4077952e069420c8077153e0d5c01a837b14e601f41db8a890db6067407a8a95014e196203ec4db02760f0203dc00701222aa2001c3b7151229cc01680db0b7e16bc2e9807d00f6029c0018a950b3a3c6454b40db951200dc243847f083205746de8a8f152e024c0808e031876365c3bd40a386f60db413180a314e62a5405383b703fe2a2454b819d01ea01f42d685bd01b6194439040a3882e10740e8817901d1024610d8a86811f11fc05e8dec80ef0e646284007847203ec0038cbd08320e1c62884df153e0e2c550836d06f629cc00f80a119da16b42de861700ee0edc5518355011e2a3c1ef83cb1c6603cc3f6819707ce115c2918da5154d023e2ed8a730142007c017808703122a9c13181b5152a2a4c106819903060d8c0af8a97046e2a4203bc4db15120f040ae8c5b151d001e07d8239000e01dc54f808f007a136c1e8839d0b620f02047c08f153d01de11c8077017a0dec0478a7d044a3642047c41918a20dec13e407784720a641ce400781f6021c11c8483082e106419c820504de001c03b83a3159a1f7c3ee844d0fc102360778eb680ef04dc046400786720dc403b80a10146001c1bd826314f101de1b8833900ee16b42db8ced000e02f41bd826314f20244047822582560eb2048c209041a024453b400786e2021c241800680ef0dc419c802f010e120c03b812b1b220f64003c3a314fe001c34785f1036e06b41128ab9041a2ada03bc339010e0d4c1b5807700ce0894046c0bd075901de043833906d60d4c017808d0b6a16ac03b822507b30dec2de841706e210642348d0f032e06cc53d8a75004636f41b18a71076e2a021d6c00702a508961b88483090e0e8c53f868f000e1e2c11285f086d70dc4131435386e208240488353156e08341318ab886c70d547144353817a2c540ac426f882e1064550836d06f629cc00f8067014201dc2d685a90b660234104826f01222a4c1068671152909be2de802f154e0d5c0c48aa3076e2a240ae8a8f04de2a5c07a81a50b4109be1398a93042209bc54d418986ae176c0178363152e08dc54881a11c662a3c1378273153606245494299826e001c60a420586720d4c07d8239040a0e9423f8383074a0ce4241808707461a3c2d88298840b120c04383a507460294017841708320eb41b58a8f0fba1f7c34785b1040a2a2406180ef1bf60dbc06b819708a611a455343ad874a0e7623f8382844b06b411240b5816a3a92085c04902b5001e02e80570216001a13ec47f072a0e0a003c4db066a0f04081800701b903f607e827c86d700e40668204833b2a941bd836a81f703ec11c84db033a0f041bd8d0715122a941b5c12114e5067665e819c853304dc26d83c108fe042c14c4263882e1064338419d81f600bc20b847f08322a2455080a504c60f4462d8aa518862a7c54783831caa048c1c580ef1532021454a819d0c260eb413d8aa90a7a11920cec021082e10742d08197033a05ec54842639bf603ee11c802d08fe0edc06480fb06d6098c72a8c7e84c72a845518087090600e401e8263151e0e8c37c8a9e86d711fc0818137053330541c140fb86da03ec14c4349808a0f7a14ccc2902eb015c1d940fb876e0ec41ca83f50bd2137c26d8aa3153e30dc54b8c2901f62c545478aa70a960f2c2928174851f36e403a426389be00e401e83de847332f454e422787fe055210dc13f02a904ee01b813a840b107420d80271e6d06a60d4821b15cd07fe0dc8543131106d6241848704c602420c5c44f089a0a5a0a7c037007608aa0a5c4c918f23bc209ec4df082e106426d8b990a8d04ee014841d083601b4064801c8273290c2268a50826b06d46744133939626647968a0a821f105c20c81b906e211aa074ca73152a075454840c78a0a386a057c4db0789024e20c841b07b20d2202cccbb11b9014e2868438805700ac0ff841700a6163c2c88025046e14fc04989f900b2233407489668127014c2c7802503fe105c20c80931486292c4bc8e5b11b9024e049802b00a6164429f85410b1e00940ff80c702aa2a9c55180af046a2a5405f8aa108122a92063c093009e014c2c7802508fe136c08782e50ad9024e01580530b2214fc14d82990b1e00940ff824902b62a5411a80af154d))) (q (ReplayFast.packedGroup 6 0x129c427439d9c3a197a1ccc4a5195505c62798170871713b426a4371891e37221b6c5031c95035606280d486cb0b8416e87b085330a6417082d905be22ba1abcc091d0d0d562ca8c21049a174423a82a083a7142c71b4159804e3ae203dc037007a0d541b8815907160e8c71684b9073a01ec38b86cb0b4e0c0c2bc86730cf630842ca859903a61d0c5fa82b90d3a26fc37282e30d8a2fcc37841d383a6155c64d839883a70fcc34e407b86aa05641c5803d006e0e741d184b90906128c71683710092011c025804d06ca0d5c36487150c7a19dc3398ce50c5a165403d871d091a156c15c8c9b0c321134212805503a605ac1168e1f0d7d01ee382863d0cee3394285807b0e2610ac36982b901ee1b8c17186930d7e2e0c375407b8092013430e832f09fa31641de83c507e214b4625807a86af0d941aa8159007a00dc1b8836d196a19dc3398ce50b2a0eac1bf832f0c3a0d5c64d872e875715641f9848d06fe0cbc5b083aa86db05641b28355071600f401b83a309721c2479186730b2a0d5c39c855907e61a5a1abc4fd06ad0d961aa8159007a00dc716837106da1b241b2871d09e21b4a1b2c4d309a2139c023800b0ada0ae46d383650dc50db61b684e707160d5c38684ef19361c1a1b6c4d1007a00dc1aa8159193e19e42cb84e707160e741d184831c5a0d5c0248047001a002c0a9811d06da1a8427783ab99361a521b6c4d109ce00f401c83ab07e6326c6f2836c87572e545a583cb08190d5e1aa803d006e0dc41c1800d00162fdc1ab82e302390e7601e8037074612e47168371008e002c35786a50d6e1ad42858f230cee33941bf8383065e0e7435c83ab09ce134c5fb82b91b4e1aa41718a32875700dc01e837107461adc25c86b51e4619dc1bf832f19ca326c30e86b2873b123464d86b3089a13bc209438b87ea0d521c3c4f50ad90dee7738cfd0c910db6366872f0e861d2418183aa86d70fa410f415986aa0fd439281590e9a0dac024804706da054c5d2436d8b1e056601e803706aa0dec1b8837f097205641b6870f0e7a1d1c3928049009601343a58c0707e211541f18bec82b305641bd8037007a0d541b8837f09721cf43a387250092011c025804d08120db43a58c0707e211540a98b9e82b30dec1aa874709821b3c02480470096056437b824704662daa1bdc037007a0e8c1aa437188fa0e8a1b6c047001a002c27a849d17ee0dc41c1436b87e61a8a1aac3550e4a1c0c1bd874d0092011c0a986a307e60daa1b1c5911a3d0d561b1836d007a0e1c1aa840706d610241d6838b17262a7c1ce43ad806e2a0c580839d808e00340058df7023a0ed46c7436b806e0daa1ccc7431a7a1ca21b5c36b16050e1e1bd8049008e054c203835b0b122e721b6cc9b06c61ab437e836d0e020dee023800d001612741c18de106e307c4615811d190628ca1b6c36d0ce6165469e83f30d1d0db601e8d69196a1bfc0ab86c686d70124023803d02b2225a1b2c2e31b5d0d8e37d840706b609142818edb0cea186c1b183e10da62ffc3754363807a00e4703435b807a00e41f4851307bd0d5e023800b14650d56024804702b10d4e1d084888597051c20342999a12364c3b6427d86f60efa13dc51f0a421364137c66106960da41de426398120b9a11cc3310c1e0e3211bc00f1ac60a12112c52f0a6a314a10fc4f90781007e010801f15a50876245850707c6372a10dc50707c63772102c48f037608c40ee4203858606f4126866318360a9a0ffc1bd057a3aa20fecb8f063a2dda0ecc4a1038e020410041b580da051c08e41af855a033414541ad83fa080c0b1817a8353009c0318ccf036e151a0d0c2f716d106763de8064832f08c47214189891a3b5a0c1c12d168105e612f8b5882df164c6b6415f874e0cf45f4414d8a360c246734145978a2ba40ec8baa8277159424f82e4821f12dc6b64101849e0a2a07dc4f31ab901de03b8bcd04c22cea07bc24d1b4d01de12d807681e70bfc0df89ae81db0b2c33740e985fe359a06dcc9f18d2156206ccc1b17f20c0423b408d8cee18b47824055894e1322028c4a71b8d009e06c8026809f00c4046402d8396093c64981930a3e38fc326402997f23b9a013c05500a2013c0148027005a0efc1c083f107ea0eca06cc4f9043d035e246855e81870bcc0088b78815f2d6c1308b70815b0b0478440a789b20f12051c0430326150c0074097891a323a049c36706b5024628a828a811f01f448e82f3121d01f618082fb11fd01ee1dc84e480d31efc03484f90f8101de12f8b3e80d31e743d982910a4613fc27e87bb05ce1f0c2c9845905a62f747248bce806b116425384910a06327c33b8df9125633946e0403388b214a2011c003065e02ba003c003065e1cda001c2390006023c09b83ac800701ec003823909b62a0c00183710276098c019802301460f02019c53f021d008e11c807b000e2a0c09d841700060dc420c8469152e2a5454480f5083600dc016847f083a06b40d98a9315221c841c18069003a030c06c816f0b81000e09d80770046000c55384db15120f040ce8f19163d000e1b680b306f601dc54884db01d204ec54483c1033a000a011c13b154e2a841b08a89006a29cc054807d004603d407b8a971e322a8a011c077152206a4549815f154e0684011802d03522a4c0588037083a106c0368a2f003a) (q (ReplayFast.packedGroup 6 0x14b401185c109f20ffc0358356835b0e5c726412581c60e5c25081ac803f041c213801e805f0fbc66b401f8afa041c1f68deb0b0e150429e84f9024a15f421781d103ca0ffc2d68caf005e007a0f2c02303ce07d42444125804607cc0f2848880eb32642c9401f823e107400f8b7b0bce097403a411f8bd2047c5698125165d047e091811f15c117a656d811f1651041e2bd85e90772041c06e80cb004a164a0f5c1fb03d612222f4c57b0afa008c2c984fd1e2e127c1d4cc531c3a0da61ff811c821304241d441f986d20d2a0f4c1e903f10e0600283808bb3041c65b45c189420e0a2dfc12115ad08de1428469066608da03bc07717522f0412f8b368b5f0c246c044dd8bd2244411888c280ef131403b44cf846615b212dcd0113ad00c60188b23164e096c5944261899e098459e825f175d05e6592817916c9133e130825d04b62cd203bc077176113362468de708a713c47784261975a2ce41308bca87cf0ddc2378e2100ba0f9a0aec15d12a627da010c0e319d1007e010801e883b007c596436186c2223422a888887cf0da45fe43938e5a10142ec436188b2224a11bc4dd078906c628d823682bb11640d840af872605f420e84e4809f0c440074031815e097412f8b5c803f013c00f8aef16422b4c59380311661013e0528aee80430e94017802102ba16fc2d78361009e2b646768af886c32c146768ae280430e94017802115e5072e0e5830b045503561f38b8e80eb2cb456f80d500ea2d22054c0370b81013e1b081a5009d00be01780a9014a2b42017cadf01422bfa010c02f00422b545a68b4b1686368c07a8452806333b41b0803101e2069466e40d580422be457f8af3160a03d401880d5034a0d846a64471899e11c4266414b891a13a40a545f199f613bc67045e9846a08cc45145e796722bac587807516a10a3e25d8e8e81170a3c04545e39a560f1203ac06700e916b621c85930b1e143c2a583ef06d6033a229c5ad034a3a5a0ebc8b70f3a1db415e879e80eb35f403a4145828a075c22945db941a08cc48f44178666007219fc6451e1d0cb6196801c85172e940928ae48507070420b849b091103b60de80ec844714cc070800482c7058c0bb41af89ba0ef20a0cc1d049e072c188851b097e0a0c1458223045606bc07f80b1067e050226bc55109ad074e12682bb09e2074a2b6c2f1057615b22e9c5031a7d17466d88c231e85172602f80dd0b3d170605880628b7b129c4b445b7807200ec00745b5984626921c9c16502f905661d387a0829f120423e814e8023235c00888e50b6e1de40ac86730b2a354c458415982b222ec1c985b511cd16de2db801182b222ec00882ad1bc105661c988e700220bbc47089a50ce630840ac455d8a063c82191c2c501ed05664588db10ef1004600888270ef2231c0ac88bb057e0e4c473830105ca05545bc40118022231a0acc1590646238c27688b08647056428a84e70d8216ca0acc32311c6145412786c102b233c2191c39311ce0c8c2ae88e486470e4c47388c706460bec2de43238ba2229c46385c911620a4415c839311ce140c12783230c0a180430d8bf91ca217022e8c8c70b9222c414882b90726239c28182f918aa3b422e4cbf109022fd22e0cc8b11bd0e4e46b8393118d16de2db88e48727170445383ff104e0bdc1c988e104820554119857f16d117062e088bb0b92170445d81cb06160bb45f845c98d82072c18583930a362fc42b085b28b83170447083fb0b9223420b9c1731af517261d383f711aa141c1f184110c42186c2e445c18726238c2c388e511c2356c1fd88d1074e16dc64a8a02872723844638c87114e08cc1c983091176321c45388c70626209c4ce87788727231c64388a70b82231c64388a705ee0ffc41342a5837e0bfc152401180220e4c1fc88d480230ffc47388e5022e22ec0088ed4872712741c983ff11cd0e4e1fe88d1190a19cc610867709662fd415c811711760bd42e883931822229a2e8c47905490e4e1fe88d117ea13f431c86110a160c3c2e888df18c2351419e8181074a0e4c1c180871c4e08822e8c4190a3e302417245c992a222c22d1c5a30ae9157e20786650abd170610488e10482287a2aec55d0b7b045c413455d8aba235a2ddc4e5077a0cbc00145b58b6a209c1fc88d5190a0ff4468455d8b6a19cc2ca84e90b6e1de42ae88c68b6f0fcc3bc45b5825635a465a88a7005a237a2d9c159181116c62268cba8227141c633861b02260cc41e48526805b12ec0e58305032600b436c806d045516ae16b81bd145116a62878cc714d6151a2d0c58f0a8903960c980e48b3f3bf41e04355858e0d5219fc401080a03aa0e4c0d30781039625c8d99067e0254187822b039a0724234801d01ca3a122cec2ff1b0915e62698ef08adb0c9431b862a8ab308c4731452597722f6226ac48d1b1a3c8a243c06b023911d61788dba88d707bc6408c84804f009c4f64449804e1122234c0271b6511960138c1e88c7009c6fe4461804e118222dc0271a85095e013825688af009c61d401d804e0072031c02700c5114e57681d51765113e15682e688733bec001441b93823bc2206c4bf096e06521f3cb07025a2d3a1ecc2f90c110f462498e5e875f13ac68d43ad89fe3c4a1ccc48b073101f6181807c82e313c43a040ef858605c206ac0ef01a900b6182802c8757) (ReplayFast.packedGroup 6 0x1f545c082c512c909ee13d8ba48c9b12446f146499d5a27bc3e582df12b918f627c83bc8c6f12542d5463385321f5446582db12c904961be81248c630bd417c890d05b21e1a0e1c1c300390c7e2348d88863709d4793431981923b8a142c28506360c645b2428596e60c7c5b4427b974210245ce41af822a04442328077066609ec1df81af07ae0414142462189f2353a30cc58d17b5185e76489ef118a0b843e5461389de378a307cb7d08122dea306c60d1d5e2644163895c8c1b26c44bb82bb13dd182624c8e528bfb140c17a824d1dfe2ffa080c24f02020a122e7ceb112ed031e420885b110a21f4063887e88af26b44f582f514a1040608685cf0882115c08045f1892a17160de859a8b7f330c70545b587e6354a2d7c2f505f220b22d4c2f11e1902d605a893a802f004c00b45818b220ada2a3c84713e620ea0d4c03703510f562468c7b01ad0f4e2338eef06b10ed65dd820b041e2c2a05aca57136225dc2fe8a48811f023c001832f0a8e0fe455480b502f90e06001832f072e05f2111c0450839023e1ea822307f2151c15b83d305da12842e0837f076a023a111c22307a60ee2111c3e907f2151c15b837302aa0ae42c083f707ea0e5c1c0841d01aa088a2c0c547056e113a2accbe516ae04b458e454787d20fdc2c8441b894e106a29bc4910be114762478558889312347874267860a099a21cc0d10c1d069e28d85ae82c3069c0b042138956084a212c4fb1aa108e62578238806b13b401a43f18a3a11220c1cb6903062bda1cec3010739023e2728c530c1d01f6047807d05fa0bdc4cc43e785e63c6a1cec5b5054507f60fe8b6e870302cc531412195aa0484590437795a20484577436f986610921b0c03d003a0cac1e242ab89163cfa138cc7318ee0152121c2430ead08f611f823d00c5090e3b287531d361d52111c7670ed21d940cac48d1d7d0616411885d109203bc41e41679c4e047a0b1c50b01ed051601d816700ed04ee2e284ca826b122c2478010824b18cc6d040bd817a298a070c1251665029e02d84fd05cd016e09d82e68047123470c8ef0803f37c409a801f028e0fec6d6401f803e016c053813500460ddc66384b70a2e03840a283f082b3058c244414589420e72070cc5309fe0f9a053c135014e0dcc07040a780b6008c1148135014e16042c186131c0a12841bf83b502b1029e02d8c41003e0ffc62d8cc7014e0dbc0c280d506c22e9a09ecc87032904d602d81351a520f9a09ac3fb00b608a41408a630b8208a4531825d003e092420b412582462e0202dc24306e6016c070c3fb072d016e121801f0a1e0dcc070805b0b06049202dccc70b0a0fec1d98609066e016a070c24301c2160c287812589f20c2409240e187fe090c00f850f09f2151c07081351c5e316c2c283fb08fa120c2728ccb0c1231641968c410446047c06a8144824b008c1e283790751038607085430486007c09280bf036e04f41234125803e090c1b980e10a8613e41fd83c501c6008c19b82b70b520aac09240e189f210e400f850f04860dcc27c854704e216141fd847d090a120c27283c5085e080419b80e08487143c1218537070216fc0118c53090e143c011860d0c3116fe00f81490486150c30b4381997a1864287801f056e0e042e082b30b7e047c0eb8b808c33090c2a1801f0c2f316c0d8ccc718d606c212ac2550039184e63a8e048c1f01ac157811c8c1b0acc67842438a1e13e40118c5307fe090c60484868487007c287824309f20e0413485468487090c2c2437786ee11b40d98d9a827b04f475a8248828b05143a740a79cce029c2c2460988fa0e121bec37d03ad181645b82d5115917d61bf80b9070917a62c184888bcf13d42b4447f85162e02138c2710a8d0ee61dc85d88363321c0d84443897e357a10ac233042906a605881a8883b28dc5d242ab8a1e33c415582e6882f30bc5b7438180460e020e7cb4b025a2c0a00fc3fb003d00c63a78e5b0ec1007e01881cf003e0fc61148e0486fb0afc16c82d511810cb615782ea84c3010c08441cf8062073c0188592839f12741148a63070500c61f6852d07de00c41db81cf072e07cc66b41cf80620edc1f7852d02fa335a0d6c31d16cd05f623f8384815f0a643c082cf0f5d00c62c3852d0a8213e400f857f0afa10740188e05008e02bc0acc439078a0df41d440af80d6073c21c85e318a601da018c53d003e150429685870afe15f420e8cbd188213e401880af004223bc08f81ac815f13e420e803118b631040ac84f9188202bc65e84390bc6047c62983a9088606d41dd81ad01c606c20acccbd039e05f421c85e3023e314c0d68a63008e046c03bc417065900c665e8c4100ee23bc130803102b1098665e811e80ef32f462083f1023e01da0d6c1ad04c21e7a03bc0af03ae01dc0acc1590f4916fe15682e88b5b0454234440d846608c43b8416182c21032213c2df05a20b144cb441d85ce0fc662d85ae87d70fac15f82d910a50fae42482cd10c50d5e16987c284bb01841f5401f87f6007a0fac10d08820fc2083c2c505be265a00fc1070a7a310400f41ad96ea2e1c18c8b7a805f08cc17882bf1785007e2be801f020e161c1f6802f03ea0edc0d641f587da008c0928c7505cd07965b685bf164900be08381e5076e00bc0f9c47f06fd00be296802e83cf0ffc24341e5820e))))) (q (q (q (ReplayFast.packedGroup 6 0xe2402c82ef012a293c515850b18e619cc610830f0b9d025604a8539144d0256166805905de1234079830f125a24642858f390cc5016604a824509c602d4516871f0e4626cc52b8a510aaa13a424682cd0ab619ac33486390c5a186c02c8a4b08aa129477c8e8b1ce23a240898331098e149c50b8181033208b407c824d067602ac76782950ae624f202cc0b514ae26cc166809514a2068c2948a57048a13a4246855b0cd2186c3358a17095225e43168ce509c6147c0ab8cbf1bbe01640c88d2b0382182452145298e4a03920d1c0b514ae26cc1668095048a13a4528893d037e14ca05ac095048a138c0d180b5149e26b42d384e9095a14a476389ea8a5312446948a3c816b068c04a8245016a26c432984550a52264205ac1a3012a091405a8a2b149211542d841a38346289c5278539935a25cc0e989ea8347025412281a313620e240ca41a3812a091405a83890e3a138c017897709da03dc49d804302ae03942258d2b12560a342f7866f027301141e140b5812a09141668194812b025451689b30a7225e45258a57059a2944229866b0c720ff450b81ef0896310409c4059808632fc22581c100b102562dd81a3005e025452785a7059a32d4339859519f632c451e4095834616e45248a2b08c6129c2b886770c5a18e4672802f0c1a25dc05a8095148213dc2d8844b0b4116c623583fd1429168628a85a0812b113447d848b0b62132450a88db045a02546b045b988c6129c017848d059a378c65885b88347068c2ddc9ad134626c479181718ce616540b8894e8347068c5138a4f059a142c38b897302c613c470880e5147a3bac32641a3894e148c30685bb14561c6438d89770a1603dc2b8893b1c2229040d18f0311b516ee253848d01e616ec70885b90836378c17a850b13b516ee47c892d09e2328226bc4f109ad14e61c4858f0b76144420c802f05360b9c5e883b719ae010c0ab828f01ca14e469583c28b77163c288802f0a920b9c5e885ef076d16e627884ef12dd058e52889ad126e058c4b9459b8a2213dc6da4533891a03cc770859a805f0ffc01744e38a061afa1dbc53309c500be1db802f0b010ede0178245076e20043fd87ff094e12343248df8876f045c017858904520ff4531802f045204dc08a8df7076e0b9c070402f87fe00ba299c5bb1d7a3b02231c50b0a122892230c2e7170100be01787fb022e00bc3dc8801094e1fa428587cb1c261e9222bc2e30ff910be17a8e090aed0e2676689ef059a2642152c2a51ad5098e19b8460805f13e41fe8117005e098c38b8a2714a2115c4d684630a163bac638847b0ce630842dc82a284c700bc08b83fd07da051c0a4813704c61b8c4d98463071226444d1899b190a19dc31c842f120a08cc17c8b68885f13e41dd822118b2060429e852d147e176436a865284c700bc1fe83ed04c60e2621786cd0d29098e27c802f08f6045408883fd028e052409b826313e214cc01584f90776088462c852d071114ce49e8ebd04662da223dc2b905920afc3fe88c484c70ff477581150222045c27c81470292304413183bb0442316401d852d08c60e2667883b90bc60512131c6cb122900be08b802f14a2115c4d68883149d00be08b83fd07da0fbc0a38149026e00bc1168263134626cc4c889b11dd6142c7918ecd091a19dc6f1862d09de015462389a884c7163c1318a5713de1c74766847b182208f449d42638b1e0b3423d8263091a10bc2c786d90e4a285c4f8823d071111ee1748b80871312a4166848d0aaa1b4c75e81bf1d062b145898be119860e2423d402f8b1e045c1fe8149026e00bc4d189b3132226c4775850b1d9a07f424685431bc613bc62089a8805f0ff40178a2b14ae27bc775850b1c2625da017c3fd028e052409b82cd005e098e4ed8ed5145900be27c858f059a00bc24686d3044200ec23186d913e207f42998263186e038236cc2cd1daa3bac2858de309e22572017c117182227c402d802e8553308c15446d58bc634b2369c93d12423ba448c46cd83e23782365c90511f224b4307893c8d8f3614152cc2305491b161278de88b7726444f882ff1229138e49e89f105e226ca09cc139149505760ae89f51e660a5a26dc4db09c616ea010c0211d6a01ba0bac05f02e9197e32f82c105a620ea26fc4db09be152a142c2511bd106b662e821f0b19022e1428b79035a2dc2033c06701151b0e6a7801c839f073c5c546c186f23ca235fc50714591ace278824d0b350aa617f82a88d530c0404640e181c22e9234ac49d070519c640f83650f050a0e2608282811b02344d2466f8326003a330cb89171610245c3465197362e8c2048b9e8267001c099463185a23caa307c50b1c2516ae45b8cdf115d15ae3078b7e83ab07545ae437d85ea2142145c56b070e1642099cde10266163c3248b80835f123425385aa8267163c13d8133022e101c1cd81af18ea0ec47028b81051602ba0d7c58f04f604cc08b840707362e0463a86328267163c5c0865106fa19442c78b810cc20ff409981af0c8e0b0403487b7077a34ac0a18d16835f0ff40a48143171e0bd431889a7035e3c0c7858d168cc319442c78b8104f6101c1ca86610c8e0b043db8ba11a2e0f8c727821f0f8119862c7840708a20c5c73d8b8e8cbf214c15d88448ca3163c3288ba507e62e043d98659858e1e7a328c58f132e) (q (ReplayFast.packedGroup 6 0xb9c16881371701006600c802a820f011c08540b58096012414e85b68033045c00c849d05160b9401280b50e1e127427e8c59020e164205ac49d05160b94012801900e616442b080b50da2041a05ac49d05160b9401280190b22158405a86e1020d02d624e8085051615842c88025057202d43858106816b129c048c24d085d006600c8073814e2c4200cc0b50122164400c80250dba13d40834019810a009424f84f517ee0ae40a2807305ea0062039c50b0aea19cc33c85c70b2e103c1d2869500e604a20a2c4f517ee0ae4012849f003213d401282f5028a1b5c083414589ea2fdc15c850b0aea19ec2cc832507fa142c2ba86730b8e13d45fb82b902d210242628149026e2e2429e8b8c824f319c239833e816b021404880250b2213d40c780b50dce041e08a8111024d02d604285910122063c2c884f517ee009424f83fd0292044408a81b5028605143a38515016a150408341458b22133c0888115029214546c48251028a1b3c05a80770bb2178a0a2c251186a3c0c1328077028a011c2db822108463bb20c7c2d1004a127c0b2801989ea0ff4088811500321b94093c5151b1202d412885d906c201da00cc50b1e4619cc2e3812700320e941d3837f0dbe0ccc18f41658a160bd42d140a3867a2e42048c2e5180a1642042c165010a028c4f08de10122161c05183fd0056378415c8085139a277c1d3816513c2279408b898f05ca30444898f0313ba32d433986790b8e165c093841082cb148c48380a2812313f408b805a810b0ffc0b2808512ce024401580a307fa045c4a684f508f6142c4b18c9f0ce6171c1d38169824e00620b2c0a3022e058a042c117014600ac04883fd1bc20ae41728165190a19dc33986790c72171c2cb8149059604540938411004a0ae41d283a70d2a26541db81eb010a245c25d8221012a27ea093c3e1043e034c61481750d2a01cc09341658146045c0158de105ca0ae40488999140e093425483a70292044408a814302ca1044311861f0c2230841538ed908f224741c68f030aa9059637b84fd07c2087c3618c37050902461ff80a3012213f42b48117014d02462c880a31bc20ff44ec89590a16028c08b898d0646244437482e50ac605247818111022a050c31f807702d2063c0b2809082cf18b40b3425b87c6347211ec4f91a65028e1ff80a312b6028c4b280a307fa00ac1f9896712b2258c64286730b2a34f44af86790b2e22f4205423785fe16fc786416788961122083c5d9046d028e1fe802b0146163411e826f022e0b9c08381670a4a19cc2ca85b51412096c1f18bd503f22f5a137c9e307e6152211ec0a307fa00ac08b82e7020e059c11e89cd13c627841f982aa847b08f44eb8a090676321427686750c36010c2258666847b142c1f984f11aa619a4331861b17f232142b889d5096a199c748891082cf282c1f9861881470ff40158533022e0b9c051826f07e6282c37989ff04b613e40a482cb087604dc08881810266172411083ef1be208f40b3426f820e0b9c2a4828f0a4a19dc33986390b2a354c4eb89ff09f211ac1378a3e8a4b32d464289d0851f152408389d9141628046a9866b0c7207bc51f84f904df112c0c0826f0a49028e2998511051e045c1738149026e050c05181328a6700ac29c85328aab0cf4500454993ca278c4ee88d91aa514e61f989e3022e0cea299c11705ce041c2c78bda8677282c48d833b132d14a628184e901b5149e19b8c2703ee39321b2c94d059a259216dc2db06ca0b7c45a436f89160dba271c4f90a9505367448181051a053226dc2d91afd099e28f8266896312ec74941ed82d2063c0f68c1704410b6e4c582db11e511ee15c82bf0ffa16aa231cdf10839117e247823500a239c42258f1e827313d409c4419857e16aa1dbc9d3054a277a1c4c50d096106360c6845f19650cee2858322842b06fc178821481cb147c14780e48557270c6348d7e854b0bfc152429589ee1512132cc3f069507260e4826484733964263402b87fe045c01587b90f4a20043fd84a70fd2142c70987ca834731043fb417185fe1b1a02cc5df1c8900ae08b802a805f0cf411c402b8056268c371805909fa00bc1fe899b07820adc65881491a9e30dc4d484651366321433b862d0c72264425989ad0b22122c47d86530a2206442a5890508963a8a015c02b00b2058e27e859100b63b4a007c18f001d00ae02c84fd08f600aa09cc05b0bcd00ae02c813900561c9428a84fd005e02d209cc51500b213f401781390297152461b821e8273052c02c851509fa00bc09c817108c6276c17a816282e300bc27e813902e20bd44f4851509fa0ff44e7821f09b611ac065844b199a3c9a0b8c50b005e14540b1c4fd07fa3bac26d84e518e2092c7044139861e14540218157051e14fc072866f1a5604e20a5c059005e145427e814b144e276c496896d1c7603dc14684630b36152c511844b0555052e1db85150a16058c63986770ce618b4610814b02e225c447c895d1e1a0e6412585dd12dd05c62858c730ce6308427e80f71b0e1b2445280250169052e2858c730ce6308428a8419029623e46978f0c829731cc3398c21199102d66a785ad09c902560c08a3e80b3016404a80b481f311540a540b5861e295c528848d13660bbc49e8e1512f1025602c82ef012a26b44d189b1094e142c0b88c70812b) (ReplayFast.packedGroup 6 0x1c3ae43f187d2007a1a0cf350ab5073612782fe83230bd452340e78a4232fc0c98157097606440e6834107e211a40738d72891300ac3ae4483820e2c1a240c24708dd11fe19f824688df2dbc0aa813716dd097e00c840a818b0b1c3d9403f818a00fc12f8e2285ab06ec1188212859f18cc16a82cf05321eba056c46f015a1f5223dc2cd05821a32237c2c10cb111ae1f4899288c712fc2c24461898212ec628445188aa11344dc43cd9a0a033a1e4c3cd07922d52224c403005511061db80068877144c1654371891e08d42f0862d06e1072625280f8831b06341f0824d0576373c2f584ed05220722213c4e90a063b0a212c301058e03641aa86630ce6304a211c9a517f63a02210cc210b2a15e42d4441d8b0e35d220cc51305fd102e3c481658f0a1e1c15d824d08161e6c0b2878d07ea1e2c207c4b3085d05963c3840b02ca1e6a1a4c51307d20d241b5440b881e1e6420585c30f0e1e2416082e70afe0ffc3a88155082f0bcc5bc440f8f26102c3ca87890b0e1e5c3c78787078e0f8c00f857f07fe1d440aa82f31711102e1fb878d08161e541fd878b0f1e28d468f8797043a1e42205c79907fe170c3c38785058e0554230437186e205ac21241c785ae34ec11a86248387071c0e1437986f20b4203fc865107208cc44d407988d201e403f820087d733441ee40839d8a1902017c50d005d000e001808280d7000c0354085800602121f3c0031d5507ae00181ea8207000c0814021800600821edc0030d810ee60018dee876f000c39f43b580063b8a1d8c0030771033e00180ce83d3000c0f443a980060ea21c6c0030bb1089600182248703000c736435380060d4a1bbc0031ded09d6001827486e7000c6c443658006260a013c003004d0d860018d7886bf000c70e434780063ad219fc00308a10cee0018d468647000c63a431f8006335a18dc00318a50c660018c088607000c29840058006001217fc00319e10b8600186568197000c06542d180061222165c00309c90b260018dda856b000c34042b18ae232d428587ec850b0b8414242ab8eca362c3f1428f851e0b64737428f90460b844314285859a2082141c00319e504160018105196d09f664485c2815f02bc319427780060c6a12bc503186108de11b83e706021eca11bc75705ea1d52111c00304ed08660018d8e841b000c6f241fb800635620f9c4a709661f820f8c1f11ce6218a0f8c2df05b220f20ebc2f905fe1eca0e7c2c70d65028625a823680cf0284033419585823b520c6c2bb0bf9042e08581d682fb12ac0be418789760632076c49501d905f61788c56825b0c042e84003997a04b40018007030e2a9a096c0030bfd00961f587670eaa0b043ab4003997a000c197817d032a04b41b9838107622aa40e780251c09073e1fd858e832b000c19781f2825b37ec376812d09bd057617c83030ead04b658a8c28820308345b140ff819a121a06dc2c905c2214a063c887109a0bd442d407590c221641f1885a80d712142408318800f01d40358007004a000c1978e5d03e501d62c9806b00ea031c2418d6c818f00640aa821880d701ac24e807517ea12742c08283056d020e15a85e880d700640aa800700d601d4041859301c230a46f8804900ae38142508257187a35042c181ce810700640aa800700d601d429882b9055a07c417681f70106164c06d812d020209ec61382450b26331c0aa80c701aa0a1407f8df703fa0cbc0ae82aa825b001c03a80190a62036c2c982ed03ee07c415682b902aa040413d8c27003204b4122859302aa06540fe828d0882391c20b8d7714a106564ae828f13dd04060038075003214c406d82ed03f6088c0ba8c2904f9036e2c9800703e201d415682b90032055462d80d5020207f441e886110be13b40ea81550b26035442f886310c2065443283f30a06036a080c1f50a42040213ec27d000d0a161fb81e0825b04b412241cf80ea0ab415980e1185230dc6f8805f00ba012402b813307ea0eb41d9846f04f62f8c12240078032055400381ce84470e6c75541cf8032055403a81cf04462fd458884810b2215fc5f842238b2611fa0e7c0750446160447681ce850715f475541cf8b0200640aa81cf0839088e03a82ad056200640aa8593044610742318c29186e069c02b805f0b260bb415c8155050a09ec12281951a2a318c141862f17c50a3e4f889e7006a27aa003ce0f000d073e61b8045034d065612280d5025b22044428195110d04861478cff025a04840e7428f86ee2c0a03ac07505ca0a3c6f08592851f01d4172810b003232b203ac01902aa01d464c81450b262e0203ac01900ea03246f8800705ce029c24f8ee30afa164203ac01902aa0a3c03a80e0855727bc29b89e6851f0b9c012849f014e15842c8857b0afa0ea2142c3b30d823932137c0c9090d0756047801e836b30fc1a341b3884228f20c7c2ad05c902ce1da8bc7176e0844586401987f2006204cc0990401024e0598092821722dc08541698c660a64459415995b607545b34145884e05a41b2412986be0f6a085c4190c0a2532081c103196d02166df81b30932056200cc3ff010a006401581450216262c16c83f3022e0b9c0944145822e042c042801900560b9c0b48145025105a615f82d912a9051617383f312aa0bd40a48c18825304dc5bf410b822e00642c780850032))) (q (ReplayFast.packedGroup 6 0x1d9c0a5876509d20fdc3ad80e708961d6424681070c8a190c633859503de156c3b084b71ada0092083c0a30ece039c22587570ae6041a0a5c4f90a1e1d8c1f8814a82a7041410f4151993605d4026413389f2153c082836a81cf039c09983c702a21d9427c8545003e1d8a0a8cc410ebe1d64063821d0ec504ce3ac850f0a32145c3b2875b0ec231043af83af07c6031a051c0a30ec5041e643816481cf0fdc3ad40a3814615f409980e7068e0c8c083413381ce1d943ab874f0266146c3a98243071605943af84bf09f6125c1d441338ea61d5c073876507161d7c27d82b481471d5c09980a30e9d04ce0738c871d4e041e121840a81cf13d42c3850f0eae0b2c12580e708fa12fc2b3840b05720754119853908de0a341208475083a1d52073c50f09ea0b2c2c3853d04d2161205ac1bf039d028e11a835108dd002e005825480f7002c27240798016039a03bc00b0385018e0058078809b002c131404b80161b0a024c00b0265011e0058076804f002c013403d801611a201dc00b08c900e6005845a803b002c00e40378016018a006c48f05a9002e05a8019016a00e4005800d0b0e001a006c00d00f5002e006807b001600dc0ad89ab0d6a0fec01e86ac8073002c35c8039007500f600580370d5e1adc006803d02bd00ee05a80370016056c1f986af0d6e0124023804b009a1aec26a82df0d4d00e601b800b02b61adc024804702a61abc006803d13561ad41fd86ad074e028a01bc35b000e02d2006c00b0072011c02683b3001a127401d83770d4a1adc024804b006e1aec05a86a707b21aaa01dc1950073011c02683fd076500de023804d006d0036023804d07660fec023804d076600342c780b5020e002c00c82ed067e054401d86a4801b02d4024800d020e163c06e80e08017011c02681cb001600de1fd83b280170124023812b02a6003400581c1006e072c2c18323033500de0cd81c503960124023812b02a600340058037007203740b88df7070215f406a41cb808e0134095807b07660e6c024800d02a6002c0cd8323038328cc06e8170833704ac0cac00d001604720b8c12b001a002c08e80b5006e00e408f82ad0241056e01580c68277129c09d4151808e012c026847f0765053e27c854482031154495403b807600dc241810108dd01460cd864100a103e61808c90816b053c05a80f9180a1a8205ac68d016a1a7c0a88689060a0c2420586a302b619fc2a9868682b70544344824f029e03e43508049007600e402587fd053a3b7a0a8c68d02a20aec3434151853e02d4006800b02a21a8c189811c82a31a7c14f80b5001a002c0a88683061e04720a8c50302e1053e05a82b9029e05443448313061e1a8c205815b0d3e140c07b868682b7145434e814f02a21a2405a830f081606fc18986a3096a0ae434682ef007600e41198dab06420a34143824b0141054618380b4829f02d4006800b184902d605a80f90d4213d434681510d120124023804b009a1a740a785870d460bd44d28673184235ec342414f8d1a03e435085650902053c341415182a2045c33e41518d3a1a3407c86a11c56011c095804902a200dc01c804b032903e607c86a30d3a056c33e868d05f62694339859500ca1a1a0cac67f049208d40c1415b82b6045c344415b8d1a03e40ca86a281f31a740ad869f13561a5c22a868d01f2102c0ce868681f3056c34f84e913561a5c22a868d03b619fc252803b006e12fc0e08ef5045608b418580f908f61a220adc68d0a1e0c540e5840b0466011c02581cb048e15fc024804702b61a4c4d58697007a00dc01c804d030619f420284030d1e0ecc34883a7067a2f220e5c03b006e12fc0e5800d00160da218ac00d00161204341827d062a0472240c0470096082411984808a9312a4783453d87e214e628785871ac909560688255023914de2818dd907b914ce117877c881b1034205453189420b4211cc239066114961f9840a89cb04cc78a821e89bf03140a287c2818b051406282d305821e72062c145018a05143cf44c5867a2f7a260c0070f590d9e1b38396897730840ff43e7970e15fc5ce40318ebe1d4c01887568487090c3b1407f80fe20e4423856d10a90dc6120846e831b063415b4363851a38ea0c6c1bb01e630140c681bb87f200aa0c6c0f30b0e1fec2b087cb1002031c17d818d134a19dc31684070ce63084253856305720d8c3dc82e307ce0ddc3bb84b90816371c4fe81bb06e10d8e6bd87a4859b0f9c1da418d894e10ec12582b9055e10bc3dc40f3800e031c0798f1709fa09143e587a50f720bcc16688010a060632166c0f30f963c5c3dc82450f4a1fec74d83470f1d03ce00387fb09fa0914003877701e620042818ee70cee19d4672861b1e020d8c3fb40f389fa09141fb83fb003e1f6c3e583bd095208d41978e691a521fda063c75d000e03cc42d84bb076e031c339884d184235ec42040c7859a03cc35880c689770b3444380f311021ac477384bb048a031e28a84f50b66031a25dc2cd110e269444042cd81e61d7451a800681e703cc426824f06e612ea079c885053e220442080f3110e0fdc1fd887710d2216c032866b0cc618e460d85d710660b3443f81ef11f6112c620887c859b00546ff40f389e21d741668881091a1ac42538de301e6106c700850b0a1220cc177866b10ee21fc31680e68977) (q (ReplayFast.packedGroup 6 0x2e02006c7ef001a06843db87c90076102c0ad87f280771fcc3fa87c9068e1dd40b780ec801b06843fa800d0fe2161c3f78c870f92102c119808106e100360d087f50f6e1f243f78523001a1dd4221803a834301fc3f7417b80b21fd2040c7c90412020401d40e3897a0c8a040c0810f4500ee3f8840b0f4615bc01d8e9b1d4e1eda040c01f083a14e41b187b680771fd401d87b701c6148c75d87f480771fcc01d86690c3613a429183090f460a4474487ed0b26331a006c0810019038e2058e9b0f45003628d840b05e2074415e80230afa038c3f6800d1271038e15e848f04663a7473840bf812205540d040818102038c6e380bf0c9614142cc87ed04ce1edc65c80ed87fe028a071c4a907f61f6205fc0811b8e191430d8f210f450206225845500861fb203fc7e900b301dc33985950cee01643f9803b0f9101de4d2807708160be43e44077808e129c1588c9f01ca010c26882570fb2112c22e83a70fd61e8c1b78f0302da1dd202cc62d0ade009c3ba804700b20ff43ec4059894e0e9c63787c8808f02443e482fb008e016433d85990ade1274013877505160ae474087c880c70c0407640478fe602443e482fb134a011c33940598122129c15889a51ad20c0417d840b005a1eca023c595007701943d14031896a0bdc3f7877d0f56201402c8f428043008429180070815008612f8020804708d41b840219216008448781cb004624046ce8031192219dc31688ff120a24241d38c6f004e2282018c0231202008448781cb105a0c5c48289090b1e0e9c1218ccb17c1008e010890f07ea240c47f81cb0042243c28589050aea19ec2cc86730b2a13e4011890d1212009c5fb88a105723a02011c8f50b6a102a010c3ff12120fdc00f80210afe143c17f82690b49008648283fb12020fdc011850f1212007c1d3815511fe0f9c5c780210afa2da411a84f911420ef4310831b00ee0de2011c3f7120a143c1fd890112120e9c254801f0062161c47f890d05fe092c47a84df09e201940118669063a17ac327821e80630bbc484801f1206241428783fb12020e9c2548cc70b0a194c23e833d0a1a316427c890d0a8a12342258238804f01fc013817b1c56127c14582b9007600c426c8515128d00ee20581d704562692018c031022204541fc849f051605ec40a863f0076006c023403b822a00ec01e81ec8063127c03e807f05160ae4013817b1c5608dc0188407002a26941158521011e19e420585cd1e0606d40e1402782f638ac03e807f093e00640aa8007080e13d428a801508762fdc18d80270872023c1da80771caa0e1477680e302ea02fc03180dd03b210a40408277039611841ef417b80fa3c5c0e38019062e127c00a8f03036a05ea0e3cf17038e052418b41c7893e0a2c177807f061e02444d286790b9a01f4781849f1e2e00540da84070a42023c0e1c3df01be04ba0bdc2b70b220d24203411d8ca60bd43e740a18552028203fc07d00fe006403e8f17093e01fc00384f50a2a005c18d8487023a0ed41c183851dda038c05f81d9066e05ea03fc58109ea127c03f841907d20dac1a483bd04a6353c6668c5100ee11ac21e82d080ff378417187c50f621f9c2c0818d0fae127c03f881518721e6c40582330bae122c772854880ff0994203851505fe094c1288115008d01f619f81c300fa01fc1098e6b038d084e03f87b1067e1e6c25587d7046614546f082e30f8a175c17881bf0bf217946328181048e204c25c82131cc2122c4054247867e1e6c17187c50bae17e431683990a4e202a03fc01900fb0cfc03e89f1127a03cc27a897908ae133c4d9407d867e127c03e87d70f361ec426782470f8901f619f807d10ca127c03f824785c60a2a03ec33f02aa0adc2c884f50a2a3c5c18b807d002a020406583b10c7a01dc1ed866084870c5c03e8b8e83873c5c19f858109ea0ff418b81cb0386102c0188d6904560ae45fb41c382aa145427a849f002a020406582ff00ee0b4401e839b1ca9020600a8cff0102070a115c6730cf630842cc8e8d0f6618ac3cf41cb80fa16bc0b841c78fae1e6c3e2881d1d361ec20e1c03d0595070625483a706dd066e021853f0cdd065617d837c82e301f4671886482df0bcc65c81c70c06134c25d4165963202745ce4051894e01420afc5870bcd056e16082f1046633dc1608420829712f40b7413385a6344460041078cce365465a40d981b23cc203cc2ef00f2102a048c0310ece04cc3318c1b17f2028c3b480910eaa1d5c012842c814312d44de409180621d9c05187690266198c5fc8091081631243ab409180621d9c05187690266198c5fc8cb5029500c605180310ed21d4c205875701421d540488f170e9d024605187690eae00c4205875301421d542a9809081ef0b0c07b40a1849a0aec0504091876e1d92018c76300621d5405187690ea61d5c25382bb012100c6018874f05c63072018c757020e074401680310ec5041e27d81070ea61d8c14880a30ed2140c27684a7091e08d46e68455029700b43b041338ec61d5c0328752820f08343b240e78a2604ca004c11b0012002a051c3fb0eb21d5c3a980a30ece039c3a78c0d0cd618b406384950ec608d42a440e7820e039c141876481cf148c07341078eae041c1a3816481cf028c2c980e6820f1d543b182f101461d9c2468e150ea5039e1fd87630146) (ReplayFast.packedGroup 6 0x34a4402803901a603bc15a87be82070fdc694805507f6007c1e083bd1a3230a478a8d2b1a4618bc0ba81090ca101f601c805507ee0fec51a84f902a2143c17f81cd065a049403e801f078230a4081808582ea15aa03ec805102e1efc24981bd039d01ee01382e480731eac05f83f500aa01ec29180390f621e8c1f18ca51a521e9a03dc0bf00721ec403d87af0f3e1eac011807d0ed901ee05f83fd017e13042ab87ab09f200e43d883f50f463c8c33b8ce5091a129c042804d19421e9c15c807b1be20f14197861d08261ea4225851109723a4c18d81cd072a121c2e08124817f02fc0c9c7af029b00e43d8879f0f56008c013876c817f1eac3d080390f62015405f80f10f4e26d43d48141098214440e64141938631dc6aa40f1996237c46db40bf8072014e2ab858f05ce0314072403987ee02fc3cf80530982143c2c387ab0f5e007c17f83ff007202440aa857f0f3a0b9c062841680a71eac02a83f70a461e8c1f183ff017e164c1fb801f0f3e15bc048815501e21e742bf805317121e9c17b849705c2102a078c0bf0122055417986ef171102fe2b787ab01e202fc3ce80a7856e029c05680e481e31eac1fd850f07fe0fdc00f805502aa09ec0ba8080810b13bc27487a70982013602683ef1961004e6208c270a4e021425c8012817f1ec4260851b1ada39041848c8704fa12dc15c87a90f3e03c4119865503921eba029c7b10982014c3cf80bf021f146c13e40bf891611647518645021e0532029c0530f6213040c9866b0c720502029c4c108b213ac3d8840b032e191430d879f04660c243cf840b0982014c2c986671d4e1e8c1208403017d065e24584c108b23a8c3cf414d8f5213ac633861b029a3a2a0c9c48b0f62130460e82b90baa1ebc2b082b4828305040c081931d161ea20c8cb89168e0f2c5c2418d8a1e0a520b7c31719fd04ee13d80c681e30904237807788161034299807681db0bac076403f81e200fa091c2db0ce101fe03f8b8a818b155c062411d803207c201bc3ed07de00da076c12501c9036e06d882881cb32f45c040b98a46001a009c49909fe0cdc6f98c41070a0dfc05c8a3306ea004c74c846c80ff2cac0918b7880ab014c3dc805508161e94126811d09e2063430687fb091a0d0417887ca80ab01fc3bb8347023a1e943fd8055100101fe02987b90f4a093408e807f012230343318c1b03fe1f2a03fc07f0892200203fc0530f7204743fd81af0f95014e03f80530eee03b43fd407f80fe014c3bb87fb01ca102c118818d06121f2c120861705ee0bb45e140ed9002008c3e540e580a606345094053849e063407688010a3604ec13e85930bba1fec0c680ed100204ec20582670ff212940a081810a3609f42c9811d0f961e94032866b0c7227f402980e4827704743e587fb01da20043d280650cd618b471e81d50a3606342b9844b0276164c22480a305ee33d414684e2827704743e587fb01da20043d280650cd618b42b9844b0612331c70681a281db1fec3e5811d00521e92072c2c90fd101fe06383f9091101de20687d080ab00a43e5405180461dfa021c7c70053019463480288057129c63e800c805300a4253809105f615da014cf2302560fe403b84888047008c01480910056008c02c80230052122424782350a1604ec1d380430122045c014809107fa06443da40438c022fe4791802300fd00a617d802902de1802014c02300fe0bec2538f4300520bec11a82d7064900a633b85e50bc2015417d812b004601442258029046a074440d819101da1f0c0728b091e4e13dc17687af059e202460e804281cb093c28a82870d8a060418284370815015617d80e48087065c205402380a2112c01482350ade0fe404882fb008610cc2268c8b0cf616640c8802300aa068408487c109f608620d0c56f046a00a4028844b07f2024417d8043089a322c33d85990046015428984f5064e0a341f4854a80ab206c40484f700aa0a34193402387f2024417d8043191619ec2cc80510046112c014848f046a15bc2ab82d7191a0c84273828d00aa0fd43f1404387f2024401180510896068402182d705f6108a0d0c3f901220bec4d2867b0b32039678e8e8080871f941a188108047010c20580e503a2008c2b7818d0b1d039624782350a9231dc624404380860fe4048404381ca01442258043091e08d42b782fb1b1619dc339867b0c5a16542cc8549031a03b402a84e709ee34ec404844d102103b60e8828d059e0c82072c0510896010c01484a70212039440d863714aa1f02072c0510896010c014880f0a12123c11a813b074e063202ac5130bd90146247823500aa19045fc80511b1602441fc8c8500fd0146076848f046a01543208bf900a2068417d809107f2039408b87b481cb0bec04884a701ca0ac20d0c48f046a0154320816f97f2269208ec18d0ffd03b6247823500aa19045fc8c49081500a6014852303a2112c076811d057205bc4bf82610045047629181d10ade04742c88022823b112c291826101da11542258503091e08d42538c6d02d6068408e8c710cee178431681dd037a117a0d0c44b08aa08d402187a905220fac17d8117012105be2918e38823b010c08e40ed83a20b3c0e8856f0a46162c01184550896123c25380431bf22042014c48f046a0154014864081030c7c10f403b82560bcc0aa8b790afe)))) (q (q (ReplayFast.packedGroup 6 0x3ee27a820d00e503de07b80b901ea161c03940f781ee03e6287858705fe0abc58840f7817203d600387d2817303d41ff80b881eb02e408b80f88173148c079852301ea02e407b84fd020503d607a8107052202e408482bb01f504263df8f170011041e05c87d081ef148c003810901ee148c0aa87d70522041c291815506c207d43fa83e3174230dc0d6410981ee148c08480070f89042607b8109058a0aec3eb410981ea03dc05c87d7052203ea083c59116ed03ee179817281ef03dc07cc52302c503de291800701ed034e3398c2101a60a8a07bc4ed09fa03dc148824f04320b2c3e4851f0f9e041c22a87d081ef140c27680fb0ae219d430d852b07c603dc27e852301f20ae476940fb894e12d42058e790fa203e66bb80f481ef0d843e440f581720242077c2e502160392041c4a70106131a076c0190045036617a82fb1075034e15c8c99021502862548c6e811f00643e840858922201203ec48502c228ec1004079821a150c35e406384da0ee202dc44b08a23c7a023c3f31a6e199426d4037851e0242018c031006e13e428782ff008e161c0af82af00b5011e018803710be0fc4063821f0a1e13e41fd885710c6024403a8c3707e6035c2a581670cd500de01883f70062217c42c886107f6215c063821d008d00c6018885f10ca031c2c7886301220fcc03c852910b2039c43040318b0200dc018885f009a101c1b580d3004e061201bc031010a101a018c06300620a0c4244031806e217c43283f510b23c8c3398c21107a0934050882f1dde00c201bc3f510b2217c063886510c600dc03cc86309aa01d608e809080c7218442f886507ea01d465280479a52217201bc3f3012100c66a588228057001c0484013989a0732007cc41066e126464d838506ea0e5a004c0f1001e004402a801301221df424580090f0600ac1fa8773074e05043bf84f906d60fa42898c370a96073422586a90edd00ae00780090f061df402a80f100221dd479186750c36086c3bf84f9005608343b7402b801e03c4008800900260a7c01582e51bc100ae0488783053e1e0409280d88013003c3be80130122002402a80f100220fec1fb857b0ee61dd410e877f146a073409282e90ee200ec3b74013801e1df400783ff0f060ff43b983f90eea321433b862d0c72045c3b78147022204540a4805501e20044245814111f63c3c2a4877f0ef6112c11684f90a220bfc12580a10816107c25881870776012c69585f5006d002615b8009022e03b2004c00f0efa0154078801100121e0c00983f501ce1dcc0a0877e8027003c3be805500121e0c15b877501da003c07880111e4619d430d821b05061dfa004c00f056e03c400883fb07ee1dcc3ba80ed043a00243bf850f05fd003e03e80f1001e123c0188de1002603942c48047005620243dd81bd039e00e2023c1170012073420c852d197a0122015c373091e092c015881f0f8a13bc2e2402b8496011c0de839d054e024466183f90cf600aa023c4a7091e1f0c0778cfb09de00e4284850b0cd6106c7128653001a18b403c40139bc2049408b800906e6378403e858901ca01f401c8123024a0b7425381170012206c0098ee710120f4433b4031801e01f41728117001200c427e82b7059614542c84031822e002400982b900aa00c4405881f19f619ac334862d0c360a0c40e821b1aaa1fd41fa87e68063045c0048013004600c40e685010f9a008c25382b901de1f52018c023094e045c004801302360ae424780550062011c1fa808f032e0cbc1bd87d2808f129c02382571e4619d430d80ef0436206a018c8091bf2201a009c04d0759003e02a807d1032003c1fe83f501221fbc2858063057203dc3df8013006220140268d288063206407a84b5095a102c133894080270ff404883f5093a0ddc00987d10062102a07bcd391031018e03e8de100c6163c0724063902e0b5c3e8400f80fa20640f987e1001e0fe404880f7102e125403187bf0012106414b8df905ba00e207bc0911032378415c80850f7e03e461189ba810b0adc27e800908761642007c7e100fa20640f984070fde052409b8117022a04440a1850b0f7e021465881970092201419982b9003a0a9420580f518ba30dc00740f5903203bc40b408580fa101c08b87bf0fde1f8440c8085007103be2498612810b06f4285869b0d323d0416180f7049a37c417a82a71b6e17e42fb880519ca17842f5849302da300c65d80ef01f6342c0ef835d034a03d411d407d87f60fdc02a803900fa34a40a884e709fa021400f87ef003e205c0848d251a460ce40c5408587f60fdc02a803900fa34a40a884e709fa05fc042811b032d062e60686690c36185414b850707c6080c29583cf0f7e0a3406f81a6821306840d18c0d0cd6339465d818b021220320d1c7e51036087440b417f865e0cd46958d2302fe19ac0d08c030c52182c60687f310221f9440d8ef9102d06863f588070fba201412d880282ff0cbc6728639180605fc3f5419787ae015c0ba8df6810b054427e83f700fa34a401c805507f601a409282eb001a06f412682a70bf2339431c817f077e0f5c78a808482ff0cbc19a8d2b1806348c3ee8805021207bc401415180fa040c1fb8d2900720fec402816d02a20f042cf85e3045209746918e211c0a298c0bf880d056a1a540c5812505d62ec20a8c10307ee) (q (ReplayFast.packedGroup 6 0xd1c029404d80d20b04095815505e6102c06880ad037e143c17f824b0542330c3368cfb009a2012068c03f048501de083807701a1041e01f80ee80ef03bc01f82ef00d20c44160840b00ee0f946b3803881a3049403483ff012205540614097814e01a602a81070f8a0fec3df81070f8a025c3e0850f00d2002417f83f1094203441e081e7070605d418f40978f6a041c3e28113001a025c3df4113820e0fdc3e24107820e02ae2b78052812f007c10e8cb10f75020e24685510a0a115425284ed07ba18ec04b827101060db429b867503321024055829304b2044c09440ad807204d402580ad01c905be1aa8673058e11dc6608c1282db01d42d4416985ee0bf44ca40bb81760d3a0a4c3f31749036e0a48370815f0a1406d40ad815a041c16987b2800300040574075800201d201bc001006d059e0008a1281b7000406d414b8002052a056c00101590096000802482c700040b44145800205120afc0010cbd0576000863282a3000422740c38002030a0a6c0011ce9052600088a8827300042c641358002164a092c00105d1048e00089428243000443d411d800224c208dc00110e5045600088368223000440d410b80022272084c0010f01041e00087c2820b00043ea41038002204207dc0010fc903e6000881681ef00044c240f580022922079c001113d03b6000881e81bb000442940d98002225206ac0011275034e00088988197000449440bf800228e205cc001144102a6000894881430004537409980022812049c001138901ee0008a6480e70004422406d800220a202dc00111b50166000888e8097000417340498a6a15041e0852f0a6a041201fc0010b1d00f600082ec804f000400c803905ce039405683570f65004671a80a8801712f42984001807a00640058001007e009c02c83f90079002e01e8019000200f41fc87ee800300f400c800b0f56009c000800b0fa200443df84b30c1d00461db805a80030004005803d00321f82005c03d000201b4008800b00321ed2005c0110016016c27a8027007a000422b80ed00321dca008c03d022e00fc005805b09ea01b4013850b193e19e42cb86770c5a00f40008149001e04540888049074e028409a80110a923c3c66d844d082208b4010865307c2107c025406d804e129c285803d0002006405f8e130015016e013856f0b01002e005803d0002006405f403f837600f2013c03f00b60024013881880b70ffc01e403f803200f601e803f0016001c3cf403d807e002c2ab819300b6005424e8387000228d40aa84f5007a101c21d83e908720e0c0ba8c4b19fe04240c7405b807e002c0008039000e28d40838406807f00fc1b2805b007e000420381070b21016e01f8155007a2e3c1568b10807f01cc2ab803f032602e40aa803d00b61f0415d806d0afe15ec2be8b790ac2158c1d4406d8aae00fc0c980b900b61f041268001007a207406982aa80b7000427a8587080e10ec1b580d100d900fe0008007007e101c2c380730002001c01f80f9080d00fe0038c0500f6001c27a843b007a00fc0aa8045087233fa01fc00707d201ec28984f50876016c0aa803f007a00041ef866102ea0d9c0498c4b024101ee00384f508760fdc000809900f60fa417280150211026600384f5056610ea02dc0f309ea127451a8bf70572016c21d851303f6092c06882e5059a009c25189ad085e294202dc00101e628d4203403f807e28d40154041857a12a41d38235008231ba01fc03f180a00aa01fc091000200fc1578407000e13d421d403f85720004172803f004e210c437889b049a103a01fc02710a100f602d803f013200f400580cb05ca0354013819481ab009c44d40cb807e026402d803d00160bcc17d82e5004e271a052c00700a1026651a8007007e000404880bf0172002c17987c0807f016c2ab83b7000e064c04880b900160bec01f881d056a1584643405b80b601ee602800680b7155c02d800b0325016e21580510122053460280b905e600041228c1d00f6110c14b89b9134222fc02d84f302da0702028c091007f0bdc205403d8a8e0264065800b12cd00760ae87d680030fec00e8001029a001c4b18de1004e040a000c01d0aae064c01e801d07f6014409c83fd02aa0fd404c80d505ca158c777831701b20e7c1d0839b15fa2e1c0528001008a37c40c8866112d900060aa8001027233fc59580ff090e07dc5a3822516be00fc5b940d985a207ac0358cfe80a3001c0a6403d803a11040a6401d80a202e414b83b707fa005402880b9052e007401e405187f6009c02883fb05ca035624e828a80a30edc00583fb01721644003881d0e560142065c3011299026606c884705e6255a03dc2fb05e62722038c09f01a901262b78026807b00f41b9400b817203d400580f70fa213d45fb800908ae01ea00ec49d1caa0e6c1af400b80160edc07d80f70a2a00640aa84f5080e007406580dd071a121c66683d300920ef400b806b1e4e158c04c82e4803b006400a8155002e0c6c00e848700e2047c2b1833b02e205ba005c3b7003213d428983f50016032c036c0dd090e05d434a400b81ee13d407d83b70a2610ec1fa8019002a00c40aa831b0016121c036811f0ac60b941f483b5021233fc090817104f2088411f8eec8213144c27a8317044609a440a83df1e5e264a083c4f50431040e27a820d05c9) (ReplayFast.packedGroup 6 0xffc018800f01120592007c585097a05d423180311816021c03840058a1e0014008802700c200bc2878585097a118c00d800e80eb02c41a7401b828e027a007c50f08c6161425e83f7001e006c013806100ea01e407e82730b4901e603c8b1b041e11bc05d8ba080f3058425e848508fa143c03c80bb08de13741008ecb0b4901e60c0808101ea2e5a03ac027001e143c23180b301762c1c5c7821116c5018600883f70a1e161425e8061067a01d405c80ad05fe0394127804a80c3143c2318585097a0fdc007801b17be009c00783f70a1e161425e8463198e006c03e846f01762e5a00dccc701360d341a5801b00c238d409e80b2804f0ffc28781cd198e0fdc2878585097a07e400f8011001e009c03c803100660bc42624079801e0fdc00f81691a69009e4cf8851067a05a45ef40118a1e161425e8cc707ee004400f846300f2009c27c83ef07fe033c0388890804f009c2f94079998e0fdc008801f13f6003c2878585097a118c03c80d508de07f411780bd0182170447440d5887e06dc62f85c104810046007850f08c6035427c85a50a8a06e414d80e308de02ec0088b8f160e041c1088bbd01ea2efa083c50f04d60bfa07ac3cb169e09cc5b140e381aa143c27c85a5001e118c2c2827501fa083c07184bd01ea0f2c57a809d169d03d625e8b1b013a345a071c50f08c61614663807d80fa041a04ec13f0139035600783f70a1e161425e8463198e026c1a6834b0512006c2a681ab1c6a02ca002ccc7000a29141fb801f0a1e08f4002800f198e291407a8971033a27a2065c3ff00d901f625e847d0416083c5de8b17072601f2002c3f70a1e161425e8cc7000a0a2406a4005800a020428784f902a5001600283f70a1e161425e801f14220cf45f580790e2207840d84005801e0fdc2878585097a331c22580cb067a03545ef80e30be6007c28784bd0896035423e853b021a33bc0898bbd04d605840028431176a06cc5f341138416084423781a9162d038e225850f029d0356677834a8197112c508801f089a0634507400f87ee038c00f850f0196118c2c2847d01aa331c49a84bd1242044c0f786350c4e128c2468c670c8a131c1d2811b001e24ca08dc4ef1cca1872089c44b089a063449940cb87ee038c00f850f0b0a128c2318cc701e600840658113005f08f40174113874e048c47e82c7047a1332017c3a7005e049c0f740cb8a1e118c079802107ee038c2c284bd0946331c49280cb11ed03f65a98bde8197007c07e850d082a032c246850f1c02135c335863906620ffc27c83cd079103f6225844d031a248a079c50f0399038e1fb850f0b0a12f4231893701520ffc41a809f08160fcc5d280fd0ab103362788df91bc61424016880e810f0334075817504f5020628785a4804f05541fc82811a260a0c013407593be0cf44e9406d801603ca01bc0a300d9002e08d80810062053403a862d01a6031c0058033074e311c238400b806e0204018814d00ea18b406981150236044c31c85e5097a038c00580dd02fa08540c080871cc20364092844b08e20e941d1840106720e240904125893238c40f181e902be081a01bc11b010201d431680d3022a126408985e100da14742258e3102d600dc102411b810200c40a680750c5a17942f080d3022a12ac02c848b0732132426580d9089611140c0817d01ba031c1d3803301c601b4722807282270204018814d00ea18b406981150956042c0788dc300b101d603a80c681df07340034075810203bc06e851b00e6181c0188075029a0ca414881cd021503be2fc8081022a03bc28782ff049605b401840ef8216196c06983f70242086c6948058815f0fec019408181020fdc0904081868e059c1a38091015e01b406983c7003e00c40aa80ef024a08d45b3813508ce143c04040ab85ea00c2019c03309f2083405540338066044c018403387ee046c055886f10ea04a44388a5510d600cc0184129859202aa089c8710236219c09480c6815700c408d80c70226219c0558871025320fc0998d2910d502ae425811b015620c40ad886e815702ac43a811309f2143c08d8311190e21bc17f804907e2138441f844b09e204a44368dff02ae066c1958e4f078504a608d81db068e2092089c0ab07ee21d2055c0ab0235028e0518112818704a406188dd05f602b401f80e5031e34d2094c129018620aa094c56f022702b401f80d0820f145427c831901dd030e1ff80a38146030c0aa81250c8e0102051c0c302aa00f405180ad01ca15fc5bc82f7183a191c20540a3818600f40aa86470145030e061810706120fec45280c702aa233c04f8d82820f02b406188a5018e22e44df85fb0b9a0fec50d88ce8187031c0aa831102ce22e409280c281d3006402040d1807a0392056c2d305b200e2006c00d015a102c0348041020a025c3eb850b0b3a19cc61080e9007102b604b803f015a0cfc07740ad80821f4404b87d7020a01a43e38c850ce616547008038812f01043e8809707fe0244020810500d2102c0c48038812f0d1c0044085820a010604b8085190e010409a409788160134020811100d23a8401c4085808204e404b4041812e00fc0268069012e0ffc04882f300aa03e4287857d07f603ec020810909f212841d44077891a0212026c04d00d201dc0ad840a809b013404883ff00a50136026807780ee))) (q (ReplayFast.packedGroup 6 0xe4410b808d0672060422584468033010c07d4017838a00541fa80030272004c18282ef000e00e4205805502f600744d280170cea126c30d8353033e09fc00c81050fa61a2c3e78083084d007640e87d71d6603b200bc9a50cea186c00b8019805230040884017820a1f4c01a87cc8027001c00181c517e20ae408b80130032102c00b8d34803300e40168015003220743eb80ed1026296c276829108a61414526401980320414088810309da0a440804019894e123406640178412014400e4013800604e2007c01302aa004c00c804b001e0514005801716f201140648b450cba2bea00bc00b023e01fc07f830315f62d12007c0130032012c007826f002e00fc070401780320514025801e801f012c00c811f001e004c614805700be01ac6f88019000e0ecc1ed863c801f004c00c8145009630a402e8df1002e15ac2e0817708ce00640a2804b00260564007401f8afe039200cc041020a010401c8013001601a421280970fad004e1ff801900d200fc053400180020342008c10900460412005c01500560a0c0058031015a004c0088025004200c400f8347006d007e00880c7001600c441d80650cd618b42468235003d00960088031001620ec032866b0c5a031c119848d003f15240574011812200c40aa829f009601bc005c06d0022002c08585030ae2002c085801f0896005422c8c4100b1007e33a861b0016042c03680730aba00c2008c01100da12d425984ad022a00cc64980d88023004433a861b0242002c085807300623004063401180da002c08585030022037465a857101b212d40168114802301b4005810b0a0602ac2ba400b8016004414f80250027012c01f80e480230a0c06e4003800603cc09a8007021d003e02d80c311890016141813480070ffc002820900060d6409a8013001d0016113830900220054002820907fe007c08c83f701d6393c71e8057081a381408f401f800615f4191803c8023000c09a80490d8900160018209000a04ac008857f086a060c1fd809e8023000c2bf857d000a04ac0aa801100c6007c71e808b02ba2d9a00fc045003e00f401c81eb03c9007e022803d03d205e2008c13500050016001800507fe0054255851b026a13e4063809107e6005409a80110062055400f81d516cd007e056802f07aa19b42258599192e152a002c56f0195000e002800280370e9c1c7400586120012001c003061a08246b78143003604dc5838b8f041e11bc1ac8ca9034d000e0138d6f007600541fb801f041200ac0aa827b02ea12840f0800300e100ee10480db05320342000c163000100be05680d6804f001c02a4015805e00ec1fb802700a60052013c047002a0b2452a8219052e139c0138963130e25ec05683f505f6140c24885bd1a61009e00a8027015a0b7c3e840278432139c164829714aa00540268a0713ea140c2488de31dba12cc256802713f501361648297008e0a440038d771031011e00a8031108602b41fb889b008e0b2452a8297111612446fc83f51de5011e00a8851032a05ba017c02f002a277c513804700c21fbc0aa803f0291011e4ef811701d100be017803b822e03a4047402f805e011c01d804d1136271c1798041009e03c452f404f802a12442778d27049a261a026c015009a00540568067193a19cc2ca8cfb01e2013a033c01510a2074c4214047802a00ec1278373052e019c0488047018d019e1278373002a00ec056829700ce174c33985950baa33ec03a863101e201da03ac0f112f5019e1278373052e005440c804714a100ee01f89eb002a1f440aa8148805f0054030803112c6019c09a83730496093c4ca80c5002a13c407889f50be2124401780b50075019e4b18015190e245c07889f50922019c76b899480cf146c07787d080c3055400a80ad00c2012c02080e50afe00540568b7900ce0bcc037c647018d019e00a864713590186127830906e604d464380a51a69013e00a89b712ea222a01dc347122d00be00a80a31191009e1fa802d124d005601380d3002a00bc05083f5017203dc04c803f05f6362c3398679184217346bd81310126022405483051a6900be1fb8015805e024c00a809901f20afc02780a1080a034c025803a809f03e400c802f0126026417a856f01f20afc01f8d3502a20392017c099022e03e4069802f0612028414182970c6203da017c099022e034c01780a905ee093c1b981351a6900be08b80d3002a02641828283026a052c05082fb1a69005600a824f01f20dcc0034015802a009e00c80f8802b024c05c8099017e034c07c8015004e02a41a2802f00f60284257812d01ed00be04c82f3017e321c1888135009203dc6bd85f90bf618e42e6812f01be066c027809500f5009e15f85ca802315bc01880ad00d9003e02481a6800b0fdc2878585097a118c663800f08de38d41ac824100de0d2c002834f017601d405b81d1002204ac5728b071a4200640334011827635c403840058a1e118c007846f06b200141fb8585097a007c27c83ff079a21e46628070801f00141fb850f0b0a12f42318027001e007c00840278bb62732007c00507ee143c2318585097a003c008c92f13be0ffc43c82f701122e3c04e8b12801f00141fb850f08c6003c49683a707ee00142878463023a244c056848d125a14942af400f800a0fdc2878585097a118c11989db074e) (q (ReplayFast.packedGroup 2 0x212000c00100260fd402a80050f8e03c43e680e702821f4a000c00107ee1f5a000c00500820b240004005800a003a000c001001d004e01480388003002c00040038006003a005c015000e000c00b8013060a0eac1778117001600e42058055003a0c8c4d284c30cee179430880190112006c1d3847908e6) (ReplayFast.packedGroup 1 0x40038283001d000600a8001001a093c1b9800b00110006000800301da0014082801100160102002c0010592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23490 : (runProg 6 (evenMask 217) (s23490,get4 s23490 0) p23490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h91 h96 h102 h106 h109 h111 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u109 (R u106 (R u102 Z2379 102) 106) 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u13 := (R u77 Z599 77)
  have good : Claims4 f s23490 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4888 u78 78) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,(R Z5646 u96 96),Z1125,Z1125⟩,(R u111 Z2444 111),Z3614⟩,⟨⟨(R u102 Z264 102),(R (R Z5038 u112 112) u120 120),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u91 Z1388 91),Z6010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u117 Z2741 117),(R Z3982 u78 78)⟩,⟨⟨(R u68 Z581 68),Z5224,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1569,(R Z6941 u16 16),Z1569,Z1569⟩,Z2999,Z4548⟩,⟨⟨Z917,(R Z5411 u90 90),Z917,Z917⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z7452 u16 16) u64 64),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u111 Z3256 111),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4907,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1176,(R Z5748 u120 120),Z1176,Z1176⟩,Z2576,Z3760⟩,⟨⟨(R u4 Z335 4),Z5059,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1469,(R Z6326 u16 16),Z1469,Z1469⟩,(R u117 (R u102 Z2789 102) 117),(R Z4044 u78 78)⟩,⟨⟨Z670,(R Z5261 u112 112),Z670,Z670⟩,⟨(R Z1628 u64 64),(R Z7038 u16 16),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4670 u112 112)⟩,⟨⟨(R u4 Z986 4),Z5539,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u111 Z2023 111),(R (R Z7482 u16 16) u64 64),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3353,(R (R Z4788 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4945 u90 90) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5841 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2659,Z3826⟩,⟨⟨Z384,Z5113,Z384,Z384⟩,⟨Z1504,(R Z6490 u64 64),Z1504,Z1504⟩,(R u117 Z2848 117),Z4168⟩,⟨⟨(R u77 Z742 77),(R Z5303 u120 120),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1805,(R Z7190 u16 16),Z1805,Z1805⟩,Z3097,(R Z4712 u120 120)⟩,⟨⟨(R u117 Z1053 117),Z5580,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z7633,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,Z3418,(R Z4823 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4988 u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1305,Z5861,Z1305,Z1305⟩,Z2706,Z3868⟩,⟨⟨(R Z514 u27 27),(R Z5179 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1520,(R (R Z6789 u16 16) u110 110),Z1520,Z1520⟩,(R u121 Z2938 121),Z4388⟩,⟨⟨(R u65 Z840 65),(R (R Z5347 u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z7414 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3197,(R Z4746 u78 78)⟩,⟨⟨Z1102,(R Z5622 u96 96),Z1102,Z1102⟩,⟨Z2242,(R Z7786 u64 64),Z2242,Z2242⟩,Z3531,(R (R Z4855 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4892 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5650 u96 96),Z1129,Z1129⟩,Z2465,Z3619⟩,⟨⟨Z301,Z5042,Z301,Z301⟩,⟨(R u91 Z1392 91),(R Z6110 u16 16),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z3996 u78 78)⟩,⟨⟨(R u68 Z589 68),(R Z5231 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1592 91),(R Z6958 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z3010 57),Z4604⟩,⟨⟨(R Z942 u27 27),(R Z5416 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1981,(R Z7456 u16 16),Z1981,Z1981⟩,(R (R Z3311 u112 112) u120 120),(R (R Z4771 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4919,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1180,(R Z5799 u112 112),Z1180,Z1180⟩,Z2602,Z3775⟩,⟨⟨(R u4 Z347 4),Z5071,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1473 u13 13),(R (R Z6346 u16 16) u64 64),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u53 Z2809 53),Z4068⟩,⟨⟨(R (R Z676 u13 13) u16 16),Z5266,(R (R Z676 u13 13) u16 16),(R (R Z676 u13 13) u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z7072 u16 16),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R Z3074 u64 64),(R Z4680 u120 120)⟩,⟨⟨(R u68 Z1002 68),(R Z5566 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,Z7502,Z2047,Z2047⟩,Z3372,(R (R Z4794 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4966 u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5845 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2665,Z3830⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5123 u96 96) u120 120),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1508,Z6630,Z1508,Z1508⟩,(R Z2881 u64 64),(R Z4228 u112 112)⟩,⟨⟨(R u111 (R u77 Z747 77) 111),(R Z5308 u120 120),(R u111 (R u77 Z747 77) 111),(R u111 (R u77 Z747 77) 111)⟩,⟨Z1815,(R Z7196 u16 16),Z1815,Z1815⟩,Z3101,Z4724⟩,⟨⟨(R u117 Z1062 117),Z5585,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2191,Z7667,Z2191,Z2191⟩,Z3460,(R (R Z4829 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5005 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1368 91),Z5867,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R Z2715 u120 120),Z3876⟩,⟨⟨(R u91 Z538 91),(R Z5183 u120 120),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6828 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u57 Z2947 57),(R Z4428 u96 96)⟩,⟨⟨Z859,(R (R Z5369 u90 90) u120 120),Z859,Z859⟩,⟨(R u68 Z1853 68),(R Z7425 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z3207 u110 110) u125 125),(R Z4750 u78 78)⟩,⟨⟨Z1107,(R (R Z5633 u96 96) u112 112),Z1107,Z1107⟩,⟨(R u106 Z2271 106),(R Z7822 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3563,(R (R Z4869 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4896 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R (R Z5734 u112 112) u120 120),Z1146,Z1146⟩,(R (R (R Z2479 u16 16) u47 47) u64 64),Z3684⟩,⟨⟨Z321,(R Z5047 u120 120),Z321,Z321⟩,⟨Z1407,(R Z6294 u16 16),Z1407,Z1407⟩,(R u53 Z2758 53),(R Z4016 u78 78)⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z5236 u96 96),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R u91 Z1597 91),(R Z6991 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z3027 121),(R Z4650 u112 112)⟩,⟨⟨Z956,(R (R Z5514 u96 96) u112 112),Z956,Z956⟩,⟨(R Z2002 u47 47),(R Z7468 u16 16),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z4778 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4926,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1186,Z5806,Z1186,Z1186⟩,Z2611,Z3783⟩,⟨⟨(R u68 Z366 68),(R Z5082 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u77 Z1481 77),(R Z6386 u110 110),(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u53 Z2819 53),(R Z4096 u112 112)⟩,⟨⟨(R (R (R Z729 u13 13) u16 16) u47 47),Z5283,(R (R (R Z729 u13 13) u16 16) u47 47),(R (R (R Z729 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z7080 u16 16),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,Z3086,Z4690⟩,⟨⟨(R u68 Z1010 68),(R Z5570 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z2060 102),Z7529,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3378,(R (R Z4798 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4975 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5849 u112 112) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2669,Z3854⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5142,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1512,(R Z6716 u16 16),Z1512,Z1512⟩,(R u57 Z2914 57),(R Z4280 u90 90)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5335 u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1822 4),Z7242,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4734 u78 78)⟩,⟨⟨Z1076,(R Z5603 u96 96),Z1076,Z1076⟩,⟨(R u111 Z2220 111),(R Z7740 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3491,(R (R (R Z4834 u78 78) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z5009,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u91 Z1374 91),Z5958,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u53 Z2721 53),Z3881⟩,⟨⟨(R u4 Z554 4),(R Z5189 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1555,(R Z6900 u64 64),Z1555,Z1555⟩,(R u57 Z2953 57),(R (R Z4456 u96 96) u120 120)⟩,⟨⟨Z887,(R (R Z5398 u90 90) u112 112),Z887,Z887⟩,⟨(R u68 Z1860 68),(R Z7434 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4755 u78 78) u96 96)⟩,⟨⟨Z1116,(R (R Z5637 u96 96) u112 112),Z1116,Z1116⟩,(R Z2293 u112 112),Z3586,(R Z4873 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4900 u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,Z5742,Z1160,Z1160⟩,(R u121 (R u117 Z2544 117) 121),Z3729⟩,⟨⟨Z329,(R Z5052 u120 120),Z329,Z329⟩,⟨(R u91 Z1429 91),(R Z6310 u16 16),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u117 (R u102 Z2785 102) 117),(R (R Z4033 u78 78) u120 120)⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z5244 u96 96),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1607,(R Z7026 u64 64),Z1607,Z1607⟩,(R u121 Z3037 121),(R Z4665 u112 112)⟩,⟨⟨(R u4 Z976 4),(R Z5520 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,(R (R Z7475 u16 16) u110 110),Z2010,Z2010⟩,Z3339,(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4936,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1205,(R Z5812 u120 120),Z1205,Z1205⟩,Z2635,Z3789⟩,⟨⟨(R u68 Z373 68),(R Z5108 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1500,Z6470,Z1500,Z1500⟩,(R u117 Z2844 117),Z4116⟩,⟨⟨Z736,(R Z5295 u112 112),Z736,Z736⟩,⟨Z1765,Z7122,Z1765,Z1765⟩,Z3093,Z4704⟩,⟨⟨(R u68 Z1016 68),Z5574,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2178 106),(R Z7593 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3412,(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4982 u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1289,Z5856,Z1289,Z1289⟩,Z2677,Z3861⟩,⟨⟨(R Z464 u42 42),(R Z5175 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1516,(R Z6782 u16 16),Z1516,Z1516⟩,(R u121 Z2930 121),(R Z4302 u90 90)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5341 u90 90) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1831 4),(R Z7399 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z3179 u64 64),(R Z4740 u78 78)⟩,⟨⟨Z1093,(R Z5607 u96 96),Z1093,Z1093⟩,⟨Z2224,(R Z7764 u110 110),Z2224,Z2224⟩,Z3500,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R Z251 u38 38),(R Z5025 u120 120),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u91 Z1381 91),Z5982,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u53 Z2735 53),Z3885⟩,⟨⟨(R u4 Z566 4),(R (R Z5201 u90 90) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1562,(R Z6935 u16 16),Z1562,Z1562⟩,(R u121 (R u106 Z2975 106) 121),Z4520⟩,⟨⟨Z913,(R (R Z5402 u90 90) u112 112),Z913,Z913⟩,⟨(R u102 Z1962 102),(R Z7444 u16 16),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z3237 u47 47),(R Z4762 u78 78)⟩,⟨⟨Z1120,(R Z5642 u96 96),Z1120,Z1120⟩,(R u111 (R u109 Z2440 109) 111),Z3594,(R (R Z4884 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4889 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1126,(R (R Z5647 u96 96) u120 120),Z1126,Z1126⟩,(R u111 Z2446 111),Z3615⟩,⟨⟨(R u102 Z270 102),(R Z5039 u112 112),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u91 Z1389 91),(R Z6042 u16 16),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u117 Z2742 117),(R Z3984 u78 78)⟩,⟨⟨(R u68 Z583 68),Z5226,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1573,(R (R Z6942 u16 16) u110 110),Z1573,Z1573⟩,(R u57 Z3000 57),Z4552⟩,⟨⟨(R Z938 u27 27),(R (R Z5412 u90 90) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R Z7453 u16 16),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u111 Z3257 111),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4908 u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,(R Z5796 u112 112),Z1177,Z1177⟩,Z2581,Z3761⟩,⟨⟨(R u4 Z340 4),Z5062,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1470 u13 13),(R Z6330 u16 16),(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2806,(R Z4048 u78 78)⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7068 u16 16),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z3052,(R Z4671 u112 112)⟩,⟨⟨(R u4 Z989 4),(R Z5552 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2026 u101 101),(R (R Z7484 u16 16) u110 110),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z3355,(R (R Z4790 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4948 u90 90) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1231 u120 120),(R Z5842 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2660,Z3827⟩,⟨⟨Z387,(R Z5116 u96 96),Z387,Z387⟩,⟨Z1505,(R Z6530 u64 64),Z1505,Z1505⟩,(R Z2857 u120 120),(R Z4175 u120 120)⟩,⟨⟨(R u111 (R u77 Z744 77) 111),Z5305,(R u111 (R u77 Z744 77) 111),(R u111 (R u77 Z744 77) 111)⟩,⟨Z1808,(R Z7191 u16 16),Z1808,Z1808⟩,Z3098,(R Z4716 u120 120)⟩,⟨⟨(R u117 Z1056 117),(R Z5581 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z7643,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3422,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4989 u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1310,(R Z5863 u120 120),Z1310,Z1310⟩,Z2707,Z3873⟩,⟨⟨(R Z518 u27 27),Z5180,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1535,(R Z6791 u16 16),Z1535,Z1535⟩,(R u121 Z2943 121),(R Z4396 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5348 u90 90) u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R (R Z7422 u16 16) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3199,(R (R Z4747 u78 78) u120 120)⟩,⟨⟨Z1103,(R Z5623 u96 96),Z1103,Z1103⟩,⟨Z2248,(R Z7790 u64 64),Z2248,Z2248⟩,Z3534,(R Z4856 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4893 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R Z5652 u96 96),Z1134,Z1134⟩,(R (R Z2475 u47 47) u64 64),Z3620⟩,⟨⟨Z303,(R Z5043 u120 120),Z303,Z303⟩,⟨(R u91 Z1393 91),Z6114,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u53 Z2754 53),(R (R Z3997 u78 78) u96 96)⟩,⟨⟨(R u68 Z590 68),Z5232,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1594,(R Z6970 u64 64),Z1594,Z1594⟩,(R u57 Z3011 57),(R Z4608 u120 120)⟩,⟨⟨(R u91 Z948 91),(R Z5417 u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1984,(R (R Z7457 u16 16) u110 110),Z1984,Z1984⟩,(R (R Z3312 u96 96) u120 120),(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4920,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1181,(R Z5800 u112 112),Z1181,Z1181⟩,Z2607,Z3776⟩,⟨⟨(R u4 Z353 4),Z5072,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1474,Z6354,Z1474,Z1474⟩,(R u53 Z2810 53),(R Z4072 u96 96)⟩,⟨⟨Z705,Z5267,Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z7073 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z3075 u64 64),Z4683⟩,⟨⟨(R u68 Z1004 68),(R Z5567 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,(R Z7511 u64 64),Z2050,Z2050⟩,Z3373,(R (R (R Z4795 u78 78) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4968,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,(R Z5846 u112 112),Z1235,Z1235⟩,Z2666,Z3832⟩,⟨⟨(R u65 Z421 65),(R Z5125 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1509,Z6646,Z1509,Z1509⟩,(R Z2883 u64 64),(R Z4240 u120 120)⟩,⟨⟨Z748,(R Z5309 u120 120),Z748,Z748⟩,⟨Z1816,(R (R Z7198 u16 16) u110 110),Z1816,Z1816⟩,Z3102,Z4728⟩,⟨⟨(R u117 Z1064 117),Z5586,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2198,Z7691,Z2198,Z2198⟩,Z3462,(R (R (R Z4831 u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z5006,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u91 Z1369 91),(R Z5869 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2716,Z3877⟩,⟨⟨Z541,Z5186,Z541,Z541⟩,⟨(R (R Z1551 u78 78) u90 90),Z6833,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,(R u57 Z2948 57),(R (R Z4444 u96 96) u112 112)⟩,⟨⟨Z864,(R Z5372 u90 90),Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z7428 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3208 u110 110) u125 125),(R Z4751 u78 78)⟩,⟨⟨Z1110,(R (R (R Z5634 u96 96) u112 112) u120 120),Z1110,Z1110⟩,⟨(R u106 Z2272 106),(R Z7832 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3566,(R Z4870 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4897 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R Z5735 u112 112),Z1151,Z1151⟩,(R u57 (R u53 Z2512 53) 57),Z3691⟩,⟨⟨Z323,Z5048,Z323,Z323⟩,⟨Z1410,(R Z6298 u16 16),Z1410,Z1410⟩,(R u53 Z2760 53),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u77 Z639 77),(R Z5238 u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u91 Z1598 91),(R Z7008 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z3028 121),(R Z4652 u112 112)⟩,⟨⟨(R u91 Z961 91),(R Z5516 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2003 u47 47),(R Z7469 u16 16),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4930 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1191,(R Z5807 u120 120),Z1191,Z1191⟩,Z2613,Z3784⟩,⟨⟨(R u68 Z367 68),(R Z5086 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u77 Z1485 77),Z6394,(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R u53 Z2820 53),Z4100⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z5292 u112 112),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z7081 u16 16) u64 64),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z3088,Z4692⟩,⟨⟨(R u68 Z1012 68),(R Z5571 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7530 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3382,(R (R Z4813 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4977,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5850 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2670,Z3858⟩,⟨⟨Z440,Z5147,Z440,Z440⟩,⟨Z1513,(R Z6733 u16 16),Z1513,Z1513⟩,(R u57 Z2918 57),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5336 u90 90) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1825 4),(R Z7264 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4735 u78 78) u90 90)⟩,⟨⟨Z1087,(R (R Z5604 u96 96) u120 120),Z1087,Z1087⟩,⟨(R u111 Z2221 111),(R Z7750 u110 110),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3493,(R (R Z4835 u78 78) u96 96)⟩⟩,⟨⟨⟨Z228,Z5010,Z228,Z228⟩,⟨(R u91 Z1375 91),(R Z5970 u16 16),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u53 Z2724 53),Z3882⟩,⟨⟨(R u4 Z555 4),Z5192,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1556,(R Z6902 u16 16),Z1556,Z1556⟩,(R u57 Z2955 57),(R Z4464 u96 96)⟩,⟨⟨Z888,(R (R (R Z5399 u90 90) u112 112) u120 120),Z888,Z888⟩,⟨(R u68 Z1862 68),(R Z7435 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z3233 u64 64),(R Z4757 u78 78)⟩,⟨⟨Z1117,(R Z5638 u96 96),Z1117,Z1117⟩,Z2364,Z3589,(R Z4874 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4901 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1161,(R Z5743 u120 120),Z1161,Z1161⟩,(R u121 (R u117 Z2550 117) 121),Z3756⟩,⟨⟨Z330,(R Z5053 u120 120),Z330,Z330⟩,⟨(R u91 Z1430 91),(R Z6314 u16 16),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u117 Z2786 117),(R (R Z4035 u78 78) u120 120)⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z5245 u96 96),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1608,(R Z7030 u64 64),Z1608,Z1608⟩,(R u121 (R u91 Z3038 91) 121),(R Z4667 u112 112)⟩,⟨⟨(R u4 Z980 4),(R Z5535 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u111 Z2011 111),(R Z7477 u16 16),(R u111 Z2011 111),(R u111 Z2011 111)⟩,Z3341,(R Z4783 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4938 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1207,(R Z5838 u112 112),Z1207,Z1207⟩,Z2639,Z3799⟩,⟨⟨(R u68 Z377 68),Z5109,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1501,Z6474,Z1501,Z1501⟩,(R u117 Z2845 117),Z4118⟩,⟨⟨Z737,(R Z5296 u112 112),Z737,Z737⟩,⟨Z1773,Z7126,Z1773,Z1773⟩,Z3094,Z4706⟩,⟨⟨(R u53 Z1027 53),(R Z5577 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2182 106),(R Z7604 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3413,(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4984 u96 96) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1299,(R Z5857 u120 120),Z1299,Z1299⟩,Z2691,Z3862⟩,⟨⟨(R Z466 u42 42),(R Z5176 u112 112),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1517,(R Z6783 u16 16),Z1517,Z1517⟩,(R u121 Z2932 121),(R Z4303 u90 90)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5343 u90 90) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1833 4),(R Z7400 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z3180 u64 64),(R Z4742 u78 78)⟩,⟨⟨Z1097,(R (R Z5618 u96 96) u112 112),Z1097,Z1097⟩,⟨(R u111 Z2233 111),(R (R Z7765 u64 64) u110 110),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3501,(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z253 u38 38),Z5027,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨(R u91 Z1384 91),Z5986,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u53 Z2736 53),Z3886⟩,⟨⟨(R u68 Z574 68),(R Z5202 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1563,(R Z6936 u16 16),Z1563,Z1563⟩,(R u121 Z2977 121),(R Z4528 u112 112)⟩,⟨⟨(R Z914 u90 90),(R (R Z5404 u90 90) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1963 102),(R Z7447 u16 16),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u111 Z3243 111),(R Z4763 u78 78)⟩,⟨⟨Z1122,(R (R Z5643 u96 96) u120 120),Z1122,Z1122⟩,(R u111 (R u109 Z2441 109) 111),Z3595,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4890 u78 78) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1127,(R (R Z5648 u96 96) u120 120),Z1127,Z1127⟩,(R u111 Z2447 111),Z3616⟩,⟨⟨(R Z275 u78 78),(R Z5040 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1390 91),Z6094,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u117 Z2745 117),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R u68 Z586 68),(R Z5228 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),(R Z6944 u16 16),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z3001 57),(R Z4596 u112 112)⟩,⟨⟨Z940,(R (R Z5413 u90 90) u120 120),Z940,Z940⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z7454 u16 16),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R Z3259 u125 125),(R (R Z4768 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4910,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,(R Z5797 u112 112),Z1178,Z1178⟩,Z2582,Z3762⟩,⟨⟨(R u4 Z341 4),(R Z5066 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1471 u13 13),(R (R Z6334 u16 16) u110 110),(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R u53 Z2807 53),Z4056⟩,⟨⟨Z672,Z5263,Z672,Z672⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7070 u16 16),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z3072,(R Z4672 u112 112)⟩,⟨⟨(R u4 Z990 4),Z5554,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R (R (R Z7485 u16 16) u64 64) u110 110),Z2030,Z2030⟩,Z3357,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4950 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5843 u112 112) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2661,Z3828⟩,⟨⟨(R u1 Z389 1),(R (R Z5120 u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1506,(R Z6597 u64 64),Z1506,Z1506⟩,Z2878,(R Z4176 u120 120)⟩,⟨⟨(R u77 Z745 77),Z5306,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1813,(R Z7192 u16 16),Z1813,Z1813⟩,Z3099,(R Z4718 u120 120)⟩,⟨⟨(R u117 Z1058 117),(R Z5582 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z7651 u64 64),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,Z3428,(R Z4825 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4990 u96 96),Z175,Z175⟩,⟨Z1311,(R Z5864 u120 120),Z1311,Z1311⟩,(R Z2713 u120 120),Z3874⟩,⟨⟨(R u91 Z531 91),Z5181,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z6792 u16 16) u64 64),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4408 u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R Z5350 u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z7423 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z3205 u110 110) u125 125),(R Z4748 u78 78)⟩,⟨⟨Z1104,(R Z5624 u96 96),Z1104,Z1104⟩,⟨(R Z2264 u42 42),(R (R Z7793 u64 64) u110 110),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3540,(R Z4857 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4894 u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z5721 u120 120),Z1135,Z1135⟩,(R (R (R Z2477 u16 16) u47 47) u64 64),Z3641⟩,⟨⟨Z304,Z5044,Z304,Z304⟩,⟨Z1394,(R Z6166 u64 64),Z1394,Z1394⟩,(R u53 Z2755 53),(R (R Z4000 u78 78) u96 96)⟩,⟨⟨(R u68 Z592 68),Z5233,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1595,(R Z6981 u64 64),Z1595,Z1595⟩,(R u57 Z3013 57),Z4616⟩,⟨⟨Z950,(R Z5510 u96 96),Z950,Z950⟩,⟨(R Z1998 u47 47),(R Z7459 u16 16),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R Z3313 u96 96) u112 112),(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4923,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R Z5801 u112 112),Z1182,Z1182⟩,Z2608,Z3778⟩,⟨⟨(R u68 Z361 68),(R Z5074 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u77 Z1476 77),Z6362,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u53 Z2817 53),Z4080⟩,⟨⟨Z722,(R Z5278 u112 112),Z722,Z722⟩,⟨(R (R Z1706 u101 101) u105 105),(R Z7076 u16 16),(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,Z3084,Z4684⟩,⟨⟨(R u68 Z1006 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2053 u38 38),Z7516,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3375,(R (R Z4796 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4972 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),(R (R Z5847 u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2667,Z3833⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5126 u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1510,Z6666,Z1510,Z1510⟩,(R Z2884 u64 64),Z4248⟩,⟨⟨(R u111 Z749 111),(R (R Z5327 u90 90) u96 96),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1817,(R Z7200 u16 16),Z1817,Z1817⟩,Z3103,Z4732⟩,⟨⟨(R u117 Z1065 117),(R Z5599 u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2204,Z7695,Z2204,Z2204⟩,Z3465,(R (R Z4832 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z5007,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u91 Z1370 91),(R Z5870 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2717 u120 120),Z3879⟩,⟨⟨Z546,(R Z5187 u120 120),Z546,Z546⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z6847 u64 64),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u57 Z2950 57),(R Z4448 u96 96)⟩,⟨⟨Z882,(R (R Z5383 u90 90) u112 112),Z882,Z882⟩,⟨(R u68 Z1857 68),(R (R Z7430 u16 16) u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R Z3209 u110 110) u125 125),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨Z1113,(R (R Z5635 u96 96) u112 112),Z1113,Z1113⟩,⟨(R u106 Z2282 106),(R Z7844 u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3568,(R Z4871 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4898 u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1153,(R Z5736 u112 112),Z1153,Z1153⟩,(R u57 (R u53 Z2518 53) 57),Z3719⟩,⟨⟨Z327,Z5049,Z327,Z327⟩,⟨(R Z1415 u27 27),(R Z6302 u16 16),(R Z1415 u27 27),(R Z1415 u27 27)⟩,(R u53 Z2762 53),(R Z4028 u78 78)⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R (R Z5240 u96 96) u112 112),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1599,(R Z7015 u64 64),Z1599,Z1599⟩,(R u121 (R u91 Z3029 91) 121),(R Z4656 u112 112)⟩,⟨⟨Z966,(R (R Z5517 u96 96) u120 120),Z966,Z966⟩,⟨(R u111 Z2008 111),(R (R Z7470 u16 16) u110 110),(R u111 Z2008 111),(R u111 Z2008 111)⟩,Z3331,(R (R Z4780 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4933 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1197,Z5808,Z1197,Z1197⟩,Z2623,Z3786⟩,⟨⟨(R u68 Z371 68),(R Z5087 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u77 Z1487 77),(R Z6398 u64 64),(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u53 Z2821 53),Z4104⟩,⟨⟨(R u77 Z732 77),(R Z5293 u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7089,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z3091,(R Z4695 u120 120)⟩,⟨⟨(R u68 Z1013 68),Z5572,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2176 106),(R Z7551 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3384,(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4978,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1279 121),(R Z5851 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2671,Z3859⟩,⟨⟨Z461,Z5159,Z461,Z461⟩,⟨Z1514,(R Z6749 u16 16),Z1514,Z1514⟩,(R u57 Z2922 57),(R Z4291 u90 90)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5338 u90 90),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1827 4),(R Z7286 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4737 u78 78)⟩,⟨⟨Z1088,(R Z5605 u96 96),Z1088,Z1088⟩,⟨(R u111 Z2222 111),(R Z7753 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3495,(R (R Z4836 u78 78) u96 96)⟩⟩,⟨⟨⟨Z249,Z5011,Z249,Z249⟩,⟨(R u91 Z1377 91),Z5974,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u53 Z2725 53),Z3883⟩,⟨⟨(R u4 Z560 4),(R Z5194 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1557,(R Z6916 u64 64),Z1557,Z1557⟩,(R u121 Z2973 121),(R Z4466 u96 96)⟩,⟨⟨Z890,(R (R Z5400 u90 90) u112 112),Z890,Z890⟩,⟨(R u68 Z1863 68),(R Z7438 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z3234 u47 47) u64 64),(R Z4759 u78 78)⟩,⟨⟨Z1118,(R (R Z5639 u96 96) u120 120),Z1118,Z1118⟩,(R u111 (R u109 Z2438 109) 111),Z3591,(R Z4875 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4902 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,Z5746,Z1163,Z1163⟩,(R u121 (R u117 Z2551 117) 121),Z3758⟩,⟨⟨Z332,Z5054,Z332,Z332⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z6318 u16 16),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,(R u117 (R u102 Z2787 102) 117),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z5246 u96 96),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1611,(R (R Z7033 u64 64) u110 110),Z1611,Z1611⟩,(R u121 Z3039 121),(R Z4668 u112 112)⟩,⟨⟨(R u4 Z982 4),Z5537,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u111 Z2012 111),(R (R Z7478 u16 16) u64 64),(R u111 Z2012 111),(R u111 Z2012 111)⟩,Z3351,(R (R Z4785 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4939 u90 90) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1209,(R (R Z5839 u112 112) u120 120),Z1209,Z1209⟩,Z2645,Z3809⟩,⟨⟨(R u68 Z378 68),Z5110,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1502,(R Z6478 u110 110),Z1502,Z1502⟩,(R u117 Z2846 117),Z4120⟩,⟨⟨Z739,(R Z5297 u112 112),Z739,Z739⟩,⟨Z1782,Z7131,Z1782,Z1782⟩,Z3095,Z4708⟩,⟨⟨(R u53 Z1032 53),Z5578,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z7617 u64 64),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,Z3415,(R Z4821 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4985 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1300,(R Z5858 u120 120),Z1300,Z1300⟩,Z2694,Z3863⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5177 u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1518,(R Z6784 u16 16),Z1518,Z1518⟩,(R u121 Z2934 121),(R Z4312 u90 90)⟩,⟨⟨Z811,(R (R (R Z5345 u90 90) u96 96) u112 112),Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z7401 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z3181 u64 64),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨Z1098,(R Z5620 u96 96),Z1098,Z1098⟩,⟨Z2235,(R Z7768 u64 64),Z2235,Z2235⟩,Z3505,(R Z4853 u78 78)⟩⟩,⟨⟨⟨(R Z254 u38 38),(R Z5036 u112 112),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R u91 Z1386 91),Z6002,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u117 Z2737 117),(R Z3976 u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z5203 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1567,(R Z6937 u16 16),Z1567,Z1567⟩,(R u121 (R u106 Z2978 106) 121),Z4532⟩,⟨⟨(R Z915 u90 90),(R Z5407 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1969 102),(R Z7448 u16 16),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u111 Z3245 111),(R (R Z4764 u78 78) u120 120)⟩,⟨⟨Z1123,(R Z5644 u96 96),Z1123,Z1123⟩,(R u111 (R u109 Z2442 109) 111),Z3596,(R (R Z4886 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4891 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5649 u96 96) u120 120),Z1128,Z1128⟩,(R (R u111 Z2452 111) u112 112),Z3617⟩,⟨⟨Z281,(R Z5041 u112 112),Z281,Z281⟩,⟨(R u91 Z1391 91),(R Z6098 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u117 Z2748 117),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨(R u68 Z587 68),Z5230,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1591 91),(R (R Z6945 u16 16) u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z3002 57),Z4600⟩,⟨⟨(R Z941 u27 27),(R (R Z5414 u90 90) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1977,(R Z7455 u16 16),Z1977,Z1977⟩,Z3291,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4915,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1179,(R (R Z5798 u112 112) u120 120),Z1179,Z1179⟩,Z2585,Z3763⟩,⟨⟨(R u4 Z346 4),Z5067,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1472 u13 13),(R Z6342 u16 16),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u53 Z2808 53),(R Z4060 u90 90)⟩,⟨⟨(R (R Z673 u13 13) u16 16),(R Z5264 u120 120),(R (R Z673 u13 13) u16 16),(R (R Z673 u13 13) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7071 u16 16),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z3073 u64 64),(R Z4679 u120 120)⟩,⟨⟨(R u68 Z999 68),Z5557,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2038,(R (R Z7488 u16 16) u64 64),Z2038,Z2038⟩,Z3359,(R (R Z4793 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4951 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5844 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2663,Z3829⟩,⟨⟨(R u65 Z415 65),(R Z5121 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,(R Z6626 u64 64),Z1507,Z1507⟩,(R Z2880 u64 64),Z4212⟩,⟨⟨(R u111 (R u77 Z746 77) 111),(R Z5307 u120 120),(R u111 (R u77 Z746 77) 111),(R u111 (R u77 Z746 77) 111)⟩,⟨Z1814,(R Z7193 u16 16),Z1814,Z1814⟩,Z3100,(R Z4720 u120 120)⟩,⟨⟨(R u117 Z1059 117),(R Z5583 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2189,(R Z7659 u64 64),Z2189,Z2189⟩,Z3452,(R (R Z4827 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5003,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1313,(R Z5865 u120 120),Z1313,Z1313⟩,(R Z2714 u120 120),Z3875⟩,⟨⟨(R u91 Z535 91),Z5182,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z6805 u64 64),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,Z2946,Z4420⟩,⟨⟨(R u65 Z851 65),(R (R Z5351 u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z7424 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z3206 u125 125),(R Z4749 u78 78)⟩,⟨⟨Z1105,(R (R Z5632 u96 96) u112 112),Z1105,Z1105⟩,⟨(R Z2266 u42 42),(R Z7802 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3550,(R Z4858 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4895 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R Z5732 u112 112),Z1137,Z1137⟩,(R (R (R Z2478 u16 16) u47 47) u64 64),Z3683⟩,⟨⟨Z306,Z5045,Z306,Z306⟩,⟨Z1406,(R Z6174 u16 16),Z1406,Z1406⟩,(R u53 Z2757 53),(R Z4008 u78 78)⟩,⟨⟨(R u77 Z637 77),Z5234,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u91 Z1596 91),Z6986,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z3026 121),Z4620⟩,⟨⟨(R u91 Z954 91),(R Z5512 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2001 u47 47),(R (R Z7460 u16 16) u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4924 u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1184,Z5804,Z1184,Z1184⟩,Z2610,Z3780⟩,⟨⟨(R u68 Z365 68),(R (R Z5075 u90 90) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u77 Z1479 77),Z6370,(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u53 Z2818 53),Z4088⟩,⟨⟨(R (R (R Z728 u13 13) u16 16) u47 47),(R Z5281 u120 120),(R (R (R Z728 u13 13) u16 16) u47 47),(R (R (R Z728 u13 13) u16 16) u47 47)⟩,⟨Z1712,(R (R Z7078 u16 16) u110 110),Z1712,Z1712⟩,Z3085,Z4688⟩,⟨⟨(R u68 Z1008 68),(R Z5569 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2056 u38 38),Z7525,(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3376,(R (R Z4797 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4974,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5848 u112 112) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2668,Z3837⟩,⟨⟨(R u65 Z427 65),(R Z5141 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1511,(R Z6710 u64 64),Z1511,Z1511⟩,(R Z2885 u64 64),Z4252⟩,⟨⟨(R u111 Z750 111),(R (R Z5333 u90 90) u112 112),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1818,(R (R Z7201 u16 16) u64 64),Z1818,Z1818⟩,Z3104,(R Z4733 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5601 u96 96) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2214 u47 47),(R Z7696 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3489,(R (R Z4833 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5008 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1373 91),(R Z5871 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2718 u120 120),Z3880⟩,⟨⟨(R u4 Z548 4),(R Z5188 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R Z6886 u16 16),Z1553,Z1553⟩,(R u57 Z2951 57),(R Z4452 u96 96)⟩,⟨⟨Z885,(R (R Z5397 u90 90) u112 112),Z885,Z885⟩,⟨(R u68 Z1859 68),(R (R Z7433 u16 16) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3211,(R Z4754 u78 78)⟩,⟨⟨Z1114,(R (R Z5636 u96 96) u112 112),Z1114,Z1114⟩,(R u106 Z2284 106),Z3585,(R (R Z4872 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4899 u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,(R Z5737 u112 112),Z1155,Z1155⟩,(R u121 (R u117 Z2538 117) 121),Z3727⟩,⟨⟨Z328,(R Z5051 u120 120),Z328,Z328⟩,⟨(R Z1419 u27 27),(R Z6306 u16 16),(R Z1419 u27 27),(R Z1419 u27 27)⟩,(R u117 Z2784 117),(R Z4032 u78 78)⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R Z5243 u96 96) u120 120),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R Z1603 u96 96),(R Z7021 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z3036 121),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨Z970,(R Z5519 u96 96),Z970,Z970⟩,⟨Z2009,(R (R Z7473 u16 16) u64 64),Z2009,Z2009⟩,Z3337,(R Z4781 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4935,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1202,(R Z5811 u120 120),Z1202,Z1202⟩,Z2634,Z3787⟩,⟨⟨(R u68 Z372 68),(R Z5102 u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1495 u125 125),Z6426,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u117 Z2843 117),(R Z4108 u120 120)⟩,⟨⟨(R u111 (R u77 Z735 77) 111),(R (R Z5294 u112 112) u120 120),(R u111 (R u77 Z735 77) 111),(R u111 (R u77 Z735 77) 111)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7108,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z3092,Z4700⟩,⟨⟨(R u68 Z1015 68),(R Z5573 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2177 106),(R Z7577 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3385,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4980 u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),(R Z5852 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2675,Z3860⟩,⟨⟨(R Z462 u42 42),(R Z5172 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1515,(R Z6781 u16 16),Z1515,Z1515⟩,(R u57 Z2929 57),(R (R Z4300 u90 90) u120 120)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5339 u90 90),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1828 4),(R (R Z7289 u64 64) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3158,(R (R Z4738 u78 78) u96 96)⟩,⟨⟨Z1090,(R Z5606 u96 96),Z1090,Z1090⟩,⟨Z2223,(R Z7762 u64 64),Z2223,Z2223⟩,Z3498,(R (R Z4837 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z250 u38 38),(R Z5022 u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R u91 Z1379 91),Z5978,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u53 Z2729 53),Z3884⟩,⟨⟨(R u4 Z561 4),(R Z5197 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1561,(R Z6934 u16 16),Z1561,Z1561⟩,(R u121 Z2974 121),(R Z4468 u96 96)⟩,⟨⟨(R Z911 u90 90),(R (R Z5401 u90 90) u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1864 68),(R (R Z7443 u16 16) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨Z1119,(R Z5640 u96 96),Z1119,Z1119⟩,(R u111 (R u109 Z2439 109) 111),Z3593,(R (R Z4883 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4903 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,(R Z5747 u120 120),Z1172,Z1172⟩,Z2560,Z3759⟩,⟨⟨Z333,Z5056,Z333,Z333⟩,⟨Z1447,(R Z6322 u16 16),Z1447,Z1447⟩,(R u117 Z2788 117),(R Z4040 u78 78)⟩,⟨⟨Z669,Z5259,Z669,Z669⟩,⟨Z1617,(R Z7036 u64 64),Z1617,Z1617⟩,(R u121 (R u91 Z3040 91) 121),(R Z4669 u112 112)⟩,⟨⟨(R u4 Z984 4),(R Z5538 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u111 Z2020 111),(R Z7481 u16 16),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3352,(R (R (R Z4786 u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4941 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1211,(R Z5840 u112 112),Z1211,Z1211⟩,Z2649,Z3823⟩,⟨⟨(R u68 Z379 68),Z5112,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1503,Z6486,Z1503,Z1503⟩,(R u117 Z2847 117),(R Z4164 u112 112)⟩,⟨⟨(R u111 Z740 111),Z5302,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1803,Z7135,Z1803,Z1803⟩,Z3096,(R Z4710 u120 120)⟩,⟨⟨(R u53 Z1038 53),Z5579,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z7626 u64 64),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,Z3417,(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4987 u96 96) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1302,(R Z5859 u120 120),Z1302,Z1302⟩,Z2701,Z3866⟩,⟨⟨Z493,Z5178,Z493,Z493⟩,⟨Z1519,(R Z6787 u16 16),Z1519,Z1519⟩,(R u121 Z2936 121),Z4380⟩,⟨⟨(R u1 Z814 1),(R (R Z5346 u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z7402 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z3182 u64 64),(R Z4745 u78 78)⟩,⟨⟨Z1101,(R (R Z5621 u96 96) u120 120),Z1101,Z1101⟩,⟨(R Z2239 u105 105),(R Z7781 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3527,(R Z4854 u78 78)⟩⟩,⟨⟨⟨Z257,(R Z5037 u112 112),Z257,Z257⟩,⟨(R u91 Z1387 91),Z6006,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u117 Z2738 117),(R Z3980 u78 78)⟩,⟨⟨(R u68 Z580 68),(R Z5222 u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,(R Z6940 u16 16),Z1568,Z1568⟩,(R u121 (R u106 Z2980 106) 121),Z4536⟩,⟨⟨(R Z916 u90 90),(R (R Z5408 u90 90) u120 120),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R Z7449 u16 16) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u111 Z3247 111),(R Z4765 u78 78)⟩,⟨⟨Z1124,(R Z5645 u96 96),Z1124,Z1124⟩,(R u111 (R u109 Z2443 109) 111),Z3613,(R (R Z4887 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23490 ok23490)
