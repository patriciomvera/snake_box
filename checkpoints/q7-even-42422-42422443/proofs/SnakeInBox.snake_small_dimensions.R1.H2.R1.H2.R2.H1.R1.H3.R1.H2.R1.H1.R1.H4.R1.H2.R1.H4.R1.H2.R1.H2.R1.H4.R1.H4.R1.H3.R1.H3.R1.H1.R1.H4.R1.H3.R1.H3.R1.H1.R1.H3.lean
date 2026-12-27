import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35228 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 7305793440084505690132) (lf 90117)) (node (lf 12013838499) (lf 94566321848348) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 927840487606960180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007727) (lf 1022408385884373028) (lf 1007727) (lf 1007727))) (node (node (lf 1646725) (lf 8926494748) (lf 972862187813453850) (lf 1646725)) (node (lf 12550774955) (lf 8053850140) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 963882478497087564) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 1022435875822960708) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 927840484519739399) (lf 8560118003799113007142) (lf 2214731789)) (node (lf 11879702701) (lf 8412679154799943008286) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 8322482266) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 990879888347234316) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442067) (lf 1035945571099918422) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515701) (lf 94566456492076) (lf 1515701) (lf 1515701)) (node (lf 14967029966) (lf 1022405086275698708) (lf 14967029966) (lf 14967029966)) (node (lf 3309873) (lf 6936714440123032567822) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3449251) (lf 891803990382395414) (lf 1335429)) (node (lf 125906229469349) (lf 927840484519739420) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1026919679140855860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 1022424878693253158) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 86870345056286) (lf 6936768493214165762080) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 7600833264370896437278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 963883575995449422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 124809335472216) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252850316) (lf 98964973010996) (lf 990899681972748336) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 1026907584781385758) (lf 12550840499) (lf 12550840499)) (node (lf 16443482309) (lf 125352782299236) (lf 16443482309) (lf 16443482309)) (node (lf 3244301) (lf 6936804511016068513804) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 125351037239301) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126003273486450842) (lf 7600896323561772761134) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1859747) (lf 137999446966294) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 999913476015652878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3506559) (lf 122059749982230) (lf 303109)) (node (lf 127005338427555) (lf 102262634922012) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 8486430117691059191866) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 138003474677808) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 1026915279751708679) (lf 999906880153747488) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 783713204902936606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945487) (lf 113258020143182) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007269) (lf 5682263784414951669772) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 927853682350473292) (lf 8560172059089269456956) (lf 99516071190675)) (node (lf 93091568025196665124454420) (lf 7896017206044386557996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1022424876948422668) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 990910674673270796) (lf 3211543) (lf 3211543))) (node (node (lf 18144022421519) (lf 126452897906790) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107373) (lf 963865983809404974) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 1130491477735243802) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440975) (lf 6493974571253223391252) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204807) (lf 113258757996572) (lf 8560036932408750424090) (lf 204807)) (node (lf 11879653543) (lf 113258154016796) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 102262635233338) (lf 15638077641) (lf 15638077641)) (node (lf 1958121) (lf 1022431477239513148) (lf 1958121) (lf 1958121))) (node (node (lf 96217938927759) (lf 95663551791109) (lf 828752495550857252) (lf 96217938927759)) (node (lf 131403519221927) (lf 837756400431480862) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 1035945570093285462) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466033208) (lf 122055186104332) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 1035941172919189582) (lf 7674737355146901635140) (lf 3825410069)) (node (lf 12416606375) (lf 918828890439909420) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769417) (lf 1022407284896333838) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 5903651735997144842254) (lf 3227941) (lf 3227941))) (node (node (lf 122056462254222) (lf 1026907583170199580) (lf 122056462254222) (lf 122056462254222)) (node (lf 1548449) (lf 7527109350565335220276) (lf 1548449) (lf 1548449)) (node (lf 66527500754985) (lf 1022408385615937568) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440987) (lf 6789194534027151147028) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3359083) (lf 122060555845652) (lf 155655)) (node (lf 1351717) (lf 918829986595848220) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 963869284357554228) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 1130506871569350692) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 8455946247) (lf 990906277566218266) (lf 1384601)) (node (lf 11745452171) (lf 125352379449372) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 112158508269644) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 1044959921273897028) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 98962086723591) (lf 8560118009296671146032) (lf 5436088337)) (node (lf 11879686313) (lf 963857190132301854) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 125352647884896) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 738667308863750156) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 117656804884566) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 1026915281496997932) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1022420479438716948) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211577) (lf 7674638246268285353998) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335431) (lf 3375485) (lf 122057602236438) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1026919677798285340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1035926878798266420) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 124809335062566) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 86870345105438) (lf 999895885037305888) (lf 11476885643)) (node (lf 103915460059301) (lf 8412490003615593103390) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 963883578008715342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 15235530972) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 102263507599418) (lf 122060556075056) (lf 1812127763)) (node (lf 1466531) (lf 1035914784170360862) (lf 1466531) (lf 1466531)) (node (lf 990910679371776148) (lf 1022395190134030348) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3211535) (lf 999900281741705228) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025429) (lf 9060679776) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 8412553062806469427246) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 124806918242326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 828743699054903316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1351813) (lf 125353386082309) (lf 6789122479731647971354) (lf 1351813)) (node (lf 1384489) (lf 963882476215304220) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 963872581281824826) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 1022420481854636088) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891447050372) (lf 94567060701228) (lf 990906277968871456) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 810734800385507358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 1035945568885227606) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523817079) (lf 6789068428839538032652) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 1026932871938015239) (lf 990910677894496316) (lf 810731505810817156)) (node (lf 103916265447589) (lf 810742499248603180) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 120955675107340) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 6124985643284297842702) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870935) (lf 8926511224) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 963865985822670894) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777063) (lf 1130506870898262042) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293521) (lf 7674566191972782178324) (lf 3293521) (lf 3293521)))) (node (node (node (lf 598033) (lf 9060433948) (lf 990888685379911706) (lf 598033)) (node (lf 12416524453) (lf 1035945568885194780) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1026922978078392378) (lf 6107537483) (lf 6107537483)) (node (lf 1941737) (lf 124809335242812) (lf 1941737) (lf 1941737))) (node (node (lf 113810124955787) (lf 1035923580733145134) (lf 7674692301558441803812) (lf 113810124955787)) (node (lf 792729753094504590) (lf 918821193724297246) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12396576851988690042896) (lf 117656200904790) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 6936669403027247153164) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 113258019799045) (lf 1044956073788506192) (lf 5973155865)) (node (lf 16510288050) (lf 963864884700430380) (lf 16510288050) (lf 16510288050)) (node (lf 12691900407449987383320) (lf 1130506870092955662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162407) (lf 6936669404126758780942) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 86869874556956) (lf 53328528777241) (lf 53328528777241)) (node (lf 1450145) (lf 837768493180338228) (lf 1450145) (lf 1450145)) (node (lf 13282196222757233557544) (lf 1022420480244023328) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3318163) (lf 6936804515414115024916) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 120956614033430) (lf 286731)) (node (lf 88253503491431971867082756) (lf 95663954444316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 1026919677798596660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941731) (lf 1022431475628900388) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 783713205641134110) (lf 6936714450018637217824) (lf 1138699)) (node (lf 1417261) (lf 126452159528988) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 112158239883340) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 124809469542470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 98964972961844) (lf 7674692308155511570480) (lf 11879456911)) (node (lf 1450153) (lf 86869472395294) (lf 1450153) (lf 1450153)) (node (lf 14564352197) (lf 8322482272) (lf 14564352197) (lf 14564352197)) (node (lf 3178761) (lf 990882087370522636) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 126452763508826) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 94566456721452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401054597152) (lf 1022431474555158548) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 990893082621181966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1044938474622779414) (lf 1597579)) (node (lf 10846892702916925472774) (lf 98964502642716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 7896125300132025040954) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 1022420481317765168) (lf 7315693645) (lf 7315693645))) (node (node (lf 24740957921293) (lf 810742499852582956) (lf 7969840204539308245024) (lf 24740957921293)) (node (lf 97318390243469) (lf 6641611579735509680158) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 113257751461966) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224480056518695862450) (lf 639588114377064460) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1035930177802911802) (lf 8560136028093227171896) (lf 12013756563)) (node (lf 1482805) (lf 6862972516317008347180) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 1022405085738827788) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3326223) (lf 7969840193544191967244) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477261) (lf 1035953267681312868) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 837765196658720814) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705812644037) (lf 124808529051670) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211591) (lf 5903651739295679725588) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 94566925828124) (lf 7305631313796454940698) (lf 188423)) (node (lf 7046766631) (lf 112158642372636) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 963872583295090746) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 1022435875017654328) (lf 8523735087) (lf 8523735087))) (node (node (lf 43432789811215) (lf 837765197128482862) (lf 122060555943968) (lf 43432789811215)) (node (lf 34637904994319) (lf 810734802667208734) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 1026938369496318038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 7969660049559096819724) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777031044749778950) (lf 112159112527948) (lf 122058944577598) (lf 10256777031044749778950)) (node (lf 103915996881045) (lf 8412553061706957799468) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568621101266) (lf 1044959917515800588) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3277083) (lf 999880490666328078) (lf 3277083) (lf 3277083))) (node (node (lf 122606352326811) (lf 783713199668314140) (lf 122606352326811) (lf 122606352326811)) (node (lf 1432179320012783646) (lf 95665565417518) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 131407143297191) (lf 1022431474957811738) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 8560009907512451268628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014184452) (lf 125351036682247) (lf 990893083426488346) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 6443188252) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 102262903865402) (lf 13893214411) (lf 13893214411)) (node (lf 1941681) (lf 1044959920737026108) (lf 1941681) (lf 1941681))) (node (node (lf 7600842263877932630150) (lf 95665833492487) (lf 8560136017098110894116) (lf 7600842263877932630150)) (node (lf 1071953480082833550) (lf 927828391100006430) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448525) (lf 8322285658) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065756220) (lf 990876589812301836) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416458905) (lf 113258154016773) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 963864886713696300) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 1022431474152505358) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 999883789201260558) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884619280) (lf 918828887084204060) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 837768495193604148) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 1022425977802244128) (lf 15638241481) (lf 15638241481)) (node (lf 3490145) (lf 8560117993903508357140) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 972865486348091414) (lf 548899)) (node (lf 125905692565667) (lf 95665833492508) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1035926877187604532) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 1044959919126413348) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 86870479028254) (lf 999889287967440928) (lf 1812062219)) (node (lf 33538393350157) (lf 8456732700) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1035940072803582028) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 124809335406672) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 98964972994612) (lf 8560136023695180660784) (lf 14026940557)) (node (lf 3557187619) (lf 1035914782559698974) (lf 3557187619) (lf 3557187619)) (node (lf 14832836757) (lf 1035953266943115364) (lf 14832836757) (lf 14832836757)) (node (lf 3293449) (lf 6936768482219049484300) (lf 3293449) (lf 3293449))) (node (node (lf 102265185853586) (lf 8322236423) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399648939) (lf 810743596881182766) (lf 103916399648939) (lf 103916399648939)) (node (lf 811075) (lf 1044959918052671508) (lf 811075) (lf 811075)) (node (lf 3522875) (lf 120955809021966) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 122058944577558) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 102260621656092) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 918836586887086138) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 1022425978875985968) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 927836090164428844) (lf 120957016981536) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 783713202621235230) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 113257751511118) (lf 122609573945547) (lf 122609573945547)) (node (lf 8121131061) (lf 6789041407241773760524) (lf 8121131061) (lf 8121131061))) (node (node (lf 83417800140907063963435012) (lf 102263507877946) (lf 882808885621538876) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 8412499018511429255212) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 1022418279878557708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277077) (lf 120955674804236) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 125353252077668) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 918829989817319470) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229092) (lf 15235530774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 7674539170375017906196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 98959536390151) (lf 999887088541499418) (lf 1368199)) (node (lf 3825606697) (lf 1026933971449659420) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 102262903619642) (lf 14027399365) (lf 14027399365)) (node (lf 1958063) (lf 1044959920468590648) (lf 1958063) (lf 1958063))) (node (node (lf 81605370651179753903570950) (lf 927837185984806919) (lf 6936768495413189017636) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 837756398552432670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 117656200675414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023639) (lf 693631310174011404) (lf 2023639) (lf 2023639))) (node (node (lf 2214797335) (lf 963883579015348302) (lf 120960775290942) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 7896125292435443646508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1022401787338113038) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 78069486501902) (lf 3244321) (lf 3244321))) (node (node (lf 999887088878043278) (lf 927828389891653660) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685090977) (lf 95665833902126) (lf 12685090977) (lf 12685090977)) (node (lf 9076870067985174806694) (lf 124809469181978) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293529) (lf 7231862348601457147924) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646727) (lf 8926461980) (lf 7969840201240773361690) (lf 1646727)) (node (lf 3959791659) (lf 8322236444) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 927853679867445324) (lf 13893197963) (lf 13893197963)) (node (lf 15638077617) (lf 16846143550) (lf 15638077617) (lf 15638077617))) (node (node (lf 1140973581) (lf 918833288956182580) (lf 6789194543922755797030) (lf 1140973581)) (node (lf 1369121227842879504) (lf 927828392979054622) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432137) (lf 125352782102618) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902529086) (lf 6936696424625011425292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 117656670437462) (lf 1269787) (lf 1269787)) (node (lf 1405189058262892568) (lf 94566322225196) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12765696388194831515674) (lf 124809469083662) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457327) (lf 720654009865863182) (lf 3457327) (lf 3457327))) (node (node (lf 88521290481808) (lf 94564442800156) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 918833288083767348) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 138003474546720) (lf 893027) (lf 893027)) (node (lf 3457381) (lf 999902481301864468) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 990900779605344276) (lf 155653)) (node (lf 11476983971) (lf 94566456066076) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 927840487741177908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 1022413883442593828) (lf 909387) (lf 909387))) (node (node (lf 1253521) (lf 8321728519) (lf 120956614328346) (lf 1253521)) (node (lf 11611234443) (lf 8322285596) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 963882478765523020) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 124809335308356) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 927840488345157684) (lf 6936804530807277813808) (lf 3288473613)) (node (lf 11879702697) (lf 8486466131094915432478) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 8456699994) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 999887087601975308) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397643) (lf 117656670634070) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515689) (lf 8486529189186280128556) (lf 1515689) (lf 1515689)) (node (lf 122609909481630) (lf 1022407285298987028) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424565) (lf 999889286759481358) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3473785) (lf 122056931065878) (lf 1597573)) (node (lf 125906229502117) (lf 963869282075574300) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 1026919679543509044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 1022425978204897318) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 86870479274014) (lf 7674638256163890004000) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 7895981169550786134046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 963883576398102606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 124809469689944) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 98964502642695) (lf 990906279042613296) (lf 1204243)) (node (lf 12148170915) (lf 1026907584915603486) (lf 12148170915) (lf 12148170915)) (node (lf 14832672917) (lf 126452159676518) (lf 14832672917) (lf 14832672917)) (node (lf 3260685) (lf 828739301411323916) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 125353251864672) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126003273486385306) (lf 7896044228741662457902) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876069) (lf 124805575901206) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 990910674807488526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3539327) (lf 14899970070) (lf 565253)) (node (lf 15503515811) (lf 102262903357468) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 927843786141843514) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 124809469362224) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 1035922481221517356) (lf 8560172043696106668064) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 783713205037154334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 113258154360910) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547829) (lf 5903624713299868942348) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 963882479369502796) (lf 990900782289698876) (lf 10268876947)) (node (lf 101716973740197) (lf 810742496966901804) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1022425976460066828) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227927) (lf 122060555780108) (lf 3227927) (lf 3227927))) (node (node (lf 34636831121431) (lf 126452763705446) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 963865984212058158) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 1022407285701640218) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457359) (lf 6789122476433113088020) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335877) (lf 117656670355484) (lf 6789194537325686030362) (lf 335877)) (node (lf 12416524455) (lf 117653784674332) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 102262903668794) (lf 15638143177) (lf 15638143177)) (node (lf 1958097) (lf 1130517868296405052) (lf 1958097) (lf 1958097))) (node (node (lf 113810124972175) (lf 95666437832750) (lf 990893084097576996) (lf 113810124972175)) (node (lf 131403519221903) (lf 837756400565698590) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 1035945570361720918) (lf 53331750395921) (lf 53331750395921)) (node (lf 1024123) (lf 5903651734897633214476) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 1035941170838618119) (lf 990900782826569796) (lf 5972893717)) (node (lf 16577405095) (lf 7896134299634698403884) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769369) (lf 1022408384407977998) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260709) (lf 6125012664882062114830) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 1035914782559158300) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 7600896326860307644468) (lf 12416589985) (lf 12416589985)) (node (lf 66527500738633) (lf 1022413883174158368) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 6936768486617095995412) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286727) (lf 3391851) (lf 720660604922314774) (lf 286727)) (node (lf 29140078338083) (lf 927837185984806940) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 963869284625989684) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 124805576114212) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 9060728860) (lf 990910675612794906) (lf 1646745)) (node (lf 12550758563) (lf 125352647884828) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 112158642487372) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1022431477910601798) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1026919680013271092) (lf 846773491130138672) (lf 5436219409)) (node (lf 11879686289) (lf 86867861782558) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 125352782102624) (lf 1728659) (lf 1728659)) (node (lf 3482023) (lf 7231862344203410636812) (lf 3482023) (lf 3482023))) (node (node (lf 50031738707979) (lf 117656670683222) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638710399003) (lf 1035922480751755308) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556769360) (lf 1130506870495608852) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227961) (lf 990888684574605326) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597575) (lf 3391869) (lf 120958627545110) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1035926877187244060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 98964368982068) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224444023323630321834) (lf 124809469280294) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 86870479323166) (lf 990893083829141536) (lf 13624369291)) (node (lf 95119232770189) (lf 774706005379743774) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 963883578277150798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 16846143708) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 102263641866298) (lf 1044956071641022512) (lf 10403094675)) (node (lf 1466515) (lf 86869741076510) (lf 1466515) (lf 1466515)) (node (lf 1098999269854691476) (lf 1022398488668962828) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3244303) (lf 846753699920838668) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025421) (lf 8926494816) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 8486340039101441851438) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 138001326243862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260741) (lf 846758097832820756) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1613957) (lf 126452897726469) (lf 6936696432321592819738) (lf 1613957)) (node (lf 2751782949) (lf 112156226453532) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 8486466146488078221370) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 1022424879901212728) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828891648401540) (lf 94566926499884) (lf 999913477223612448) (lf 918828891648401540)) (node (lf 1433647) (lf 810734800788160542) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 117655797973078) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147495) (lf 6936642381429482881036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256524826167014998022) (lf 1035940073407561804) (lf 999917877149237308) (lf 10256524826167014998022)) (node (lf 103916265447573) (lf 810742499382820908) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 124809334849548) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 6936642382528994508814) (lf 3162395) (lf 3162395))) (node (node (lf 34636696870927) (lf 8926511228) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 963865986091106350) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288199) (lf 137999044558874) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 7969714097152671875092) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335897) (lf 6442680327) (lf 8560081968405024210970) (lf 335897)) (node (lf 15637749925) (lf 117655797940252) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1035930176930496570) (lf 6107553867) (lf 6107553867)) (node (lf 15906709713) (lf 138003474776124) (lf 15906709713) (lf 15906709713))) (node (node (lf 113811198828687) (lf 95666438078510) (lf 7969840206738331500580) (lf 113811198828687)) (node (lf 1071953480082866342) (lf 918821193858514974) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12396644407632502292496) (lf 125351037239386) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056379) (lf 693631312589963276) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 113258624155726) (lf 122060556402776) (lf 10805780629)) (node (lf 135252279705766) (lf 8412679162496524402732) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564384969) (lf 124804099719182) (lf 14564384969) (lf 14564384969)) (node (lf 3211559) (lf 693632412101591054) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777233) (lf 783720896249823260) (lf 53328528777233) (lf 53328528777233)) (node (lf 103366442483872) (lf 8486340042399976734772) (lf 103366442483872) (lf 103366442483872)) (node (lf 15638257893) (lf 1130506871300915232) (lf 15638257893) (lf 15638257893)) (node (lf 3375457) (lf 828743699457835028) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 122056125661206) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1026916379263352860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 98964100300852) (lf 15369576645) (lf 15369576645)) (node (lf 2056429) (lf 1022435873675477028) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 837756401169678366) (lf 738678303980027936) (lf 1006739467)) (node (lf 33538393350181) (lf 126452293746716) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 112158508318796) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 138003609075782) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 98964099989511) (lf 7969840213335401267248) (lf 14026940559)) (node (lf 1450129) (lf 86869740830750) (lf 1450129) (lf 1450129)) (node (lf 14564352149) (lf 8456700000) (lf 14564352149) (lf 14564352149)) (node (lf 3211529) (lf 999889286625263628) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776331) (lf 8926462042) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550600218) (lf 6862999539014284247086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859683) (lf 1022435872601735188) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 999900281875922958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3506557) (lf 14764458006) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 918836583665713180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 918836585008037946) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 1130506872374657072) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 837764097616855084) (lf 990895282852429856) (lf 42334217805837)) (node (lf 130304007577765) (lf 6862972508620426952734) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758551566) (lf 113258019897422) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007157) (lf 5682236762817187397644) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1035930175722176519) (lf 120958627594296) (lf 14161240211)) (node (lf 33538930286643) (lf 7895990184446622285868) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 990895281510252556) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 125353252028516) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 7896125293534955274286) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 124809065988118) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227975) (lf 6493947549655459119124) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 95666437472284) (lf 7674566195271317061658) (lf 319495)) (node (lf 3288670245) (lf 963883575726948380) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 102261024571450) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 124809335210040) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863553039) (lf 837765192095219719) (lf 1044956070567280672) (lf 43433863553039)) (node (lf 61027123601455) (lf 810734802801426462) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781587041621250719886) (lf 1035945568885276758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986798679) (lf 990873291277369356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 112158508154887) (lf 120959567183934) (lf 10256777031044682629126)) (node (lf 134702322458773) (lf 8486340038001930223660) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 1022398488803180558) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3490077) (lf 693632409685639182) (lf 3490077) (lf 3490077))) (node (node (lf 122606352326799) (lf 810734797835190300) (lf 122606352326799) (lf 122606352326799)) (node (lf 1432213954964701214) (lf 95665833852974) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 135805189808295) (lf 1022435873004388378) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178841) (lf 6493992585651732906004) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1187975) (lf 125353386082332) (lf 846761396502233114) (lf 1187975)) (node (lf 1400875) (lf 125351037190172) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 102263038083130) (lf 13758980291) (lf 13758980291)) (node (lf 15906513073) (lf 124807723647038) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842271574581174406) (lf 95666572329006) (lf 120957285416996) (lf 7600842271574581174406)) (node (lf 1071952929991475342) (lf 8412643126002923978782) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858316945) (lf 8456503386) (lf 114912858316945) (lf 114912858316945)) (node (lf 1711436586065690684) (lf 999883789067042828) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563942553) (lf 113258624172110) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 94564443177004) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558312547387064394) (lf 1022435872199081998) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3375405) (lf 8559982882616152113166) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164750401552) (lf 927836086473162780) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 7600977391653600460852) (lf 13624729795) (lf 13624729795)) (node (lf 15638241449) (lf 1022431475360464928) (lf 15638241449) (lf 15638241449)) (node (lf 3514795) (lf 846758097967349780) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 120957016735766) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 95665967710236) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 98964100350004) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 1022413883576811558) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 86867861291013) (lf 6936723457217891975200) (lf 9597722763)) (node (lf 59927477755949) (lf 6420241643651337650206) (lf 59927477755949) (lf 59927477755949)) (node (lf 121509793800333) (lf 112158508515404) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 124809469624400) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 98964368424967) (lf 120958090723376) (lf 11879587985)) (node (lf 3959840803) (lf 86869472444446) (lf 3959840803) (lf 3959840803)) (node (lf 16443449541) (lf 1035953267077333092) (lf 16443449541) (lf 16443449541)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217))) (node (node (lf 102265185853578) (lf 8456454149) (lf 102265185853578) (lf 102265185853578)) (node (lf 103916399648923) (lf 810743598491795502) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 124804904730646) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 122055320649742) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3408255) (lf 120959567183894) (lf 1089541)) (node (lf 11745435815) (lf 102261024309276) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 918836587021303866) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 1022431476434206768) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017453136398098436) (lf 963864887183458348) (lf 122056528609312) (lf 81000834017453136398098436)) (node (lf 130303739076749) (lf 783713203023888414) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 113258019946574) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566565) (lf 639588117061419020) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182728842672787832836) (lf 102262903357447) (lf 120958896029756) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 783720901484331052) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 1022420478901846028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293461) (lf 122055186432012) (lf 3293461) (lf 3293461))) (node (node (lf 18144022454295) (lf 125353386295396) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 918829989951537198) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003056068993060733092) (lf 16846143510) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375437) (lf 7969687075554907602964) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 6936714446720102334490) (lf 1630343)) (node (lf 7046832169) (lf 1035941170838618140) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 102263037837370) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 138001326260284) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 963865983540641797) (lf 990888686051000356) (lf 81605370723237347941498886)) (node (lf 91277957880799342247591950) (lf 8412553054010376405022) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 1026938370838528086) (lf 1712209) (lf 1712209)) (node (lf 66527500640313) (lf 720652908340887564) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 113258623877198) (lf 122060286918718) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 918828888426643500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1130488178395004942) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 891790796242731022) (lf 3277089) (lf 3277089))) (node (node (lf 122056529404058) (lf 963857187447488540) (lf 122056529404058) (lf 122056529404058)) (node (lf 1548473) (lf 95665834098734) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 138003608715290) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 7969732111551181389844) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1187973) (lf 8053293063) (lf 990895282449776666) (lf 1187973)) (node (lf 3959808043) (lf 8456454172) (lf 3959808043) (lf 3959808043)) (node (lf 927853687049044106) (lf 927853681746493516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1712305) (lf 127558583386174) (lf 1712305) (lf 1712305))) (node (node (lf 2214731791) (lf 918833289090400308) (lf 6936768496512700645414) (lf 2214731791)) (node (lf 1369121227842846736) (lf 927828393113272350) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027432081) (lf 126451891093594) (lf 14027432081) (lf 14027432081)) (node (lf 1720444884832141374) (lf 7231844329804901122060) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 32437673631771) (lf 1026938371710943318) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289616048152) (lf 94566456442924) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 1044959917650018318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178801) (lf 7674566188674247294990) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 1026915279751708700) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 918833288486420532) (lf 55530505150531) (lf 55530505150531)) (node (lf 893003) (lf 124809469231136) (lf 893003) (lf 893003)) (node (lf 3359079) (lf 8560136008302017871892) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 990906277163565076) (lf 548869)) (node (lf 12013854883) (lf 810743593928343580) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 963869282344288308) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909355) (lf 1022418281489170468) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 9060712476) (lf 122056125956122) (lf 1384593)) (node (lf 11745452195) (lf 8456503324) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 963882478899740748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 124809469526084) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 98962086723589) (lf 990893084902883376) (lf 5435957261)) (node (lf 11879702697) (lf 963857189729648670) (lf 11879702697) (lf 11879702697)) (node (lf 6107586579) (lf 8456732762) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 8560009903114404757516) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 117656804851798) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515673) (lf 1026915281094344748) (lf 1515673) (lf 1515673)) (node (lf 14967029918) (lf 1022408384810631188) (lf 14967029918) (lf 14967029918)) (node (lf 3522869) (lf 999890386271125518) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3187075) (lf 846773490995822614) (lf 1138823)) (node (lf 6641602578041397330052) (lf 98962086723612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 1035926878395613236) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056395) (lf 1022431475763118118) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 86870345089054) (lf 7969786161343779700768) (lf 11476787339)) (node (lf 97318390292645) (lf 774706003366477854) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 8412679181188222074958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 138003609223256) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 918836587491065914) (lf 999913478297354288) (lf 1543675923)) (node (lf 12148170899) (lf 1035914783767707678) (lf 12148170899) (lf 12148170899)) (node (lf 16443482261) (lf 126452293927014) (lf 16443482261) (lf 16443482261)) (node (lf 3293453) (lf 7969822179145682452492) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477275) (lf 126452763508832) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224218816401005428890) (lf 837765194242801710) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930430971973) (lf 124805710135318) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178821) (lf 122060555796494) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155205) (lf 95666437472263) (lf 127558247841814) (lf 1155205)) (node (lf 15503581351) (lf 102263037575196) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 927843786276061242) (lf 5436416069) (lf 5436416069)) (node (lf 15906480301) (lf 138003608895536) (lf 15906480301) (lf 15906480301))) (node (node (lf 918813498284261508) (lf 94566926450732) (lf 990900780410650656) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 6862999530218191224862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113813078204559) (lf 113258154393678) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007221) (lf 6051198665889813790732) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 112159112298572) (lf 990906279847919676) (lf 12147925139)) (node (lf 103915996995733) (lf 810742497369554988) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653084887) (lf 1022431474018287628) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277079) (lf 5903624714399380570126) (lf 3277079) (lf 3277079))) (node (node (lf 34636831121423) (lf 8926494840) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685058221) (lf 8412679163596036030510) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798886) (lf 1022408385213284378) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 6936696429023057936404) (lf 3211601) (lf 3211601)))) (node (node (node (lf 204817) (lf 117656804573212) (lf 6936768489915630878746) (lf 204817)) (node (lf 15637749927) (lf 117654187327516) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 102263037886522) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 1022435875286089788) (lf 1958065) (lf 1958065))) (node (node (lf 113811198713999) (lf 95663551791111) (lf 8560118002699601379364) (lf 113811198713999)) (node (lf 96218744414351) (lf 7896125284738862252062) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632502292552) (lf 117656066654294) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1040507) (lf 6493947545257412608012) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 113258624122958) (lf 990910678565584966) (lf 3825475609)) (node (lf 12349489318) (lf 927836089560449068) (lf 12349489318) (lf 12349489318)) (node (lf 12691792317210438467608) (lf 1022413881966198798) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309861) (lf 6493947546356924235790) (lf 3309861) (lf 3309861))) (node (node (lf 18144022470673) (lf 86869471903772) (lf 18144022470673) (lf 18144022470673)) (node (lf 1515697) (lf 7896044232040197341236) (lf 1515697) (lf 1515697)) (node (lf 66527500738601) (lf 1130500274231050272) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 990888684977258516) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3457387) (lf 846761396367736854) (lf 548871)) (node (lf 55528894275619) (lf 963865983540641820) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 963869284760207412) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133264657432618) (lf 1022424878559035428) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 774706006252159006) (lf 122060555894810) (lf 1646761)) (node (lf 12550758539) (lf 125352782102556) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849541) (lf 1026932871938179148) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 1022435875957178438) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 1035926879402246196) (lf 7231970450385677025328) (lf 9731956877)) (node (lf 1450157) (lf 1026907583170691102) (lf 1450157) (lf 1450157)) (node (lf 14430134467) (lf 126451891093600) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 7674584201973245181964) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 8926265434) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 94566322470956) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556769312) (lf 1022424877485293588) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277113) (lf 999895883829346318) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3416479) (lf 120958896013334) (lf 1204363)) (node (lf 8412526040113757855876) (lf 98964099989532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 98964503199796) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941613) (lf 1044959919260631078) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 783720902088310828) (lf 999900283083882528) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 774706005648179230) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 963883578411368526) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 127558584336488) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 846777889176649784) (lf 12013707411)) (node (lf 12550824099) (lf 86869875294238) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070428668052) (lf 124803965173772) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3260687) (lf 7231970430594467725324) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 9060712544) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 837765196256067630) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076771388835266596) (lf 124807723646998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 972858889278242836) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 8926511111) (lf 720660606935629850) (lf 1105927)) (node (lf 3288670247) (lf 112158239719452) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 963872582892437562) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 1022425979412856888) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 810743599364210734) (lf 8560226086891635212320) (lf 1171471)) (node (lf 34637904994343) (lf 8486313008707584557086) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491791) (lf 117656066408534) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 112159112495180) (lf 122060556173372) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 7896044227642150830124) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 138003474382860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 666610814337318926) (lf 3195163) (lf 3195163))) (node (node (lf 34636696838159) (lf 9060728956) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 963865986225324078) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288167) (lf 1022424877887946778) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408215) (lf 990879888884105236) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598041) (lf 9060483100) (lf 6936804518712649908250) (lf 598041)) (node (lf 12416589993) (lf 117656066375708) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 1035930177198932026) (lf 6107521091) (lf 6107521091)) (node (lf 15906709681) (lf 124809469460540) (lf 15906709681) (lf 15906709681))) (node (node (lf 6420178585566483398790) (lf 95665833492485) (lf 990895283120865316) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 7896134291938117009438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632502259728) (lf 126450683084890) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1711436586065756268) (lf 7674539165976971395084) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 113258019799047) (lf 1044956074325377112) (lf 12416393365)) (node (lf 16510288038) (lf 963864886311043116) (lf 16510288038) (lf 16510288038)) (node (lf 14564384921) (lf 1022424877082640398) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 7969687072256372719630) (lf 3227943) (lf 3227943))) (node (node (lf 10625473221738958618640) (lf 810742494416699420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 837768494790950964) (lf 4765294659) (lf 4765294659)) (node (lf 15638257865) (lf 124805307678752) (lf 15638257865) (lf 15638257865)) (node (lf 3408225) (lf 990893083023835156) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 828750296124751894) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1035923578652311580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369609413) (lf 98964368736308) (lf 15369609413) (lf 15369609413)) (node (lf 1941707) (lf 124809335046180) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 963857190602063902) (lf 7969732118148251156512) (lf 1812045835)) (node (lf 26941055082509) (lf 8322482204) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 112158642536524) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 1044959921408114758) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 98965107179572) (lf 990895283926171696) (lf 10805715085)) (node (lf 1466419) (lf 86869875048478) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 8456732768) (lf 14832836805) (lf 14832836805)) (node (lf 3227913) (lf 990883186882166796) (lf 3227913) (lf 3227913))) (node (node (lf 837756402512576650) (lf 8322236421) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178115550791936065562) (lf 7896017207143898185774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 124809334915092) (lf 827491) (lf 827491)) (node (lf 3473723) (lf 7674692289463813898254) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3539325) (lf 14898675734) (lf 1597587)) (node (lf 10847144904496058220550) (lf 927843783054671900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 8486421110491804434490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 124806381420592) (lf 8389501005) (lf 8389501005))) (node (node (lf 80999653353768227677749252) (lf 918828890909671468) (lf 999902482107170848) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 7600842271570151194654) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920480632667160590) (lf 113258154115150) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389599349) (lf 5903597691702104670220) (lf 8389599349) (lf 8389599349))) (node (node (lf 945853788618653843) (lf 1035930177937129530) (lf 990910677626060856) (lf 945853788618653843)) (node (lf 33538930286629) (lf 783720899202629676) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 999902480764993548) (lf 3195157) (lf 3195157))) (node (node (lf 85835946946058649289785356) (lf 125353252061284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 918829987535618094) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474179749) (lf 15235514390) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 6789095454835348815892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 98959536390149) (lf 7969714100451206758426) (lf 581639)) (node (lf 3825541157) (lf 113255738097692) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1035930175722438714) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 124809469427768) (lf 1958119) (lf 1958119))) (node (node (lf 43433863667727) (lf 918829990421299246) (lf 1044957170078908448) (lf 43433863667727)) (node (lf 34637770743823) (lf 7896044219945569435678) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 117655798022230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 999880490532110348) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 112159112544332) (lf 120960238354494) (lf 1253401)) (node (lf 6936804533563976614036) (lf 837764097012875308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621101254) (lf 124804099391502) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178785) (lf 720654007852515342) (lf 3178785) (lf 3178785))) (node (node (lf 122606218076303) (lf 837756396002066460) (lf 122606218076303) (lf 122606218076303)) (node (lf 1432213954964602910) (lf 95665968070702) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 9076870068535266394310) (lf 124809334964250) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227993) (lf 6936714443421567451156) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253511) (lf 126450682527751) (lf 7231970438291049119770) (lf 1253511)) (node (lf 3154485291) (lf 126450683035676) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 102263038115898) (lf 13758980235) (lf 13758980235)) (node (lf 1908945) (lf 124809065988158) (lf 1908945) (lf 1908945))) (node (node (lf 7600842271574514024582) (lf 95666438127662) (lf 122056797044772) (lf 7600842271574514024582)) (node (lf 1450033) (lf 8486430102297896402974) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1035953265466703962) (lf 14027448521) (lf 14027448521)) (node (lf 14020088513050675347516) (lf 6493974566855176880140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 113258154016775) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 1026915279752085548) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558312547387064346) (lf 124809334865934) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3457325) (lf 6125039686479826386958) (lf 3457325) (lf 3457325))) (node (node (lf 10805829785) (lf 963864884028997660) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 918833286070501428) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 1022435873407041568) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375461) (lf 7231970434992514236436) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 122056528363542) (lf 1138821)) (node (lf 99517413531813) (lf 837768490630152220) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 98964368785460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 1022420480646676518) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 1035914784640122910) (lf 990883188224344096) (lf 10403029131)) (node (lf 33538124849165) (lf 6641602572536254922782) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 112158642733132) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 138003609157712) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 98965107212340) (lf 122057602351152) (lf 14027071633)) (node (lf 3959840787) (lf 86869740879902) (lf 3959840787) (lf 3959840787)) (node (lf 14564237461) (lf 125352648048740) (lf 14564237461) (lf 14564237461)) (node (lf 3178765) (lf 990888684440387596) (lf 3178765) (lf 3178765))) (node (node (lf 102264984453258) (lf 8926511194) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 810743598760230958) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 137999044263958) (lf 1892579) (lf 1892579)) (node (lf 3277119) (lf 990900779202691086) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106501) (lf 3441023) (lf 122059078811670) (lf 106501)) (node (lf 15503532199) (lf 1026922976333217820) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 7896134307331279798330) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 1022435874480783408) (lf 1941709) (lf 1941709))) (node (node (lf 112709673787531) (lf 94566926204972) (lf 7305793446681575456800) (lf 112709673787531)) (node (lf 130304812884109) (lf 8486285987109820284958) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 113258154164302) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389566517) (lf 7674485122781442850828) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 102263642095674) (lf 122058407657532) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 6862999537914772619308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713690646) (lf 1130506869958737932) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3326229) (lf 990900779068473356) (lf 3326229) (lf 3326229))) (node (node (lf 18144022454287) (lf 126452763656294) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 7896134300734210031662) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074083391570215076) (lf 127558583386134) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 990876590349172756) (lf 3457357) (lf 3457357)))) (node (node (node (lf 57349) (lf 112159246352412) (lf 990882088310046746) (lf 57349)) (node (lf 7046897705) (lf 113257751363612) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1026922976333529146) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 1022424880169648188) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590043142) (lf 963865986695086126) (lf 999895885305741348) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 8486340030305348829214) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 1026938371106963542) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164312) (lf 828739301008392204) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 113258623926350) (lf 14899970110) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 918828890037256236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1022405085873045518) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178789) (lf 120955808694286) (lf 3178789) (lf 3178789))) (node (node (lf 999887088878043278) (lf 86867458637852) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685025441) (lf 95665968316462) (lf 12685025441) (lf 12685025441)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 990882087907393556) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253509) (lf 9060679708) (lf 999902481704517658) (lf 1253509)) (node (lf 11745468587) (lf 125351037239324) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 963882476483821644) (lf 1679437) (lf 1679437)) (node (lf 1071986469257216176) (lf 1022425980218163268) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3288473615) (lf 927840484519739397) (lf 999895885439959078) (lf 3288473615)) (node (lf 1369121227708629008) (lf 963857187716382750) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 941365585509941392) (lf 126452159529050) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884832075838) (lf 7674566187574735667212) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 50029859676187) (lf 1026938371845161046) (lf 50029859676187) (lf 50029859676187)) (node (lf 1405189058262794264) (lf 94566053838892) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1810636) (lf 124804502044692) (lf 1810636) (lf 1810636)) (node (lf 3211569) (lf 990879888481452046) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 1035922479140667420) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 7896134304032744914996) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 138003608764448) (lf 892971) (lf 892971)) (node (lf 3408231) (lf 120956211675156) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 990910675210141716) (lf 90119)) (node (lf 8338730055520019054755) (lf 837765192095219740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 963869282746941492) (lf 112713432342723) (lf 112713432342723)) (node (lf 811083) (lf 1022420480512458788) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 8926511132) (lf 990900780007997466) (lf 1646737)) (node (lf 12550791339) (lf 1035953265466703900) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 112156629221452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 138003609059396) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 98964972716084) (lf 999900284157624368) (lf 3288604689)) (node (lf 1450159) (lf 963857189998084126) (lf 1450159) (lf 1450159)) (node (lf 1761491) (lf 125352379449440) (lf 1761491) (lf 1761491)) (node (lf 3326211) (lf 6936714439023520940044) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 117656670666838) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 1026915281362780204) (lf 12416622761) (lf 12416622761)) (node (lf 14966964382) (lf 1022418280415428628) (lf 14966964382) (lf 14966964382)) (node (lf 3178809) (lf 6936768483318561112078) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204359) (lf 3219847) (lf 120958090608662) (lf 1204359)) (node (lf 8412490009117514285188) (lf 98962489376796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 1035926878664048692) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056363) (lf 1022435873809694758) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 86870479306782) (lf 990888685782564896) (lf 13624270987)) (node (lf 97318390292621) (lf 774706003769131038) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 8486466157483194499150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 1044959922616074328) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 927843786745823290) (lf 990910677089189936) (lf 1812111379)) (node (lf 1532083) (lf 1035914784036143134) (lf 1532083) (lf 1532083)) (node (lf 1098999269854691524) (lf 8456732792) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3162383) (lf 990893082486964236) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 8926462048) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 837765194645454894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 124806381305878) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 720657306387398676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 102263507337223) (lf 6493974574551758274586) (lf 1220741)) (node (lf 8486285992611741450374) (lf 927853678659469340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 963872580879171642) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 1044959919931719728) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 94566926483500) (lf 8560181050895361425440) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 7600869293167915466782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439694991) (lf 117654187360342) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 1026932874152804428) (lf 999913479102660668) (lf 12147957909)) (node (lf 99517816152213) (lf 810742498980167724) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1022435872064864268) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293463) (lf 6051198666989325418510) (lf 3293463) (lf 3293463))) (node (node (lf 17044242358287) (lf 9060712568) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916332548268) (lf 8486466139891008454702) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563297027211302) (lf 1022420479841370138) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244369) (lf 7231844334202947633172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335889) (lf 8926216220) (lf 7969786158045244817434) (lf 335889)) (node (lf 11879653541) (lf 1026938369496236060) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 8486529196882861523002) (lf 5302231115) (lf 5302231115)) (node (lf 16040730801) (lf 1130522266342981692) (lf 16040730801) (lf 16040730801))) (node (node (lf 96217938911371) (lf 1026916381478387758) (lf 846766894060372004) (lf 96217938911371)) (node (lf 131403384938639) (lf 918821191845249054) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553310987325458780586000) (lf 117656200872022) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 6789095450437302304780) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 113258758340686) (lf 122060556337232) (lf 5972959257)) (node (lf 135252279705766) (lf 963864884297777196) (lf 135252279705766) (lf 135252279705766)) (node (lf 12691900403601495359512) (lf 1022418280012775438) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326245) (lf 6789095451536813932558) (lf 3326245) (lf 3326245))) (node (node (lf 53328528793629) (lf 86869740339228) (lf 53328528793629) (lf 53328528793629)) (node (lf 1515681) (lf 837768492777685044) (lf 1515681) (lf 1515681)) (node (lf 13282128667113555558440) (lf 1022418281220735008) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539291) (lf 999895884231999508) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 84666556301334) (lf 155659)) (node (lf 55528894341157) (lf 95663551791132) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758963909) (lf 98962489688116) (lf 13758963909) (lf 13758963909)) (node (lf 1958125) (lf 1022425978070679588) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 774706006386376734) (lf 6493992592248802672672) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 126451891093532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1035940071327137868) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 124809335324742) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 98964099989509) (lf 7305757426680649449520) (lf 10805715087)) (node (lf 11879686289) (lf 1035914782559649822) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 126452159529056) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 7969732107153134878732) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 125353251864666) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665770) (lf 94566456688684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556703776) (lf 1022425976996937748) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309881) (lf 6936804512115580141582) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3441021) (lf 122058407641110) (lf 1335435)) (node (lf 1368103) (lf 98964368424988) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 98964503232564) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 783720902222528556) (lf 7231970441589584003104) (lf 1155085)) (node (lf 103915728511141) (lf 774706005782396958) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 113256140849230) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 127558584352872) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1035930175722176517) (lf 990895284463042616) (lf 14161191059)) (node (lf 12550824083) (lf 86869875327006) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269451923604) (lf 1022401787203895308) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3293455) (lf 7674692288364302270476) (lf 3293455) (lf 3293455))) (node (node (lf 33537319477269) (lf 1035953267547095140) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 837765196524503086) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 124807857881110) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 120956211347476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 122887) (lf 86870478536732) (lf 7231844337501482516506) (lf 122887)) (node (lf 3825541159) (lf 112158508154908) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 963872583160873018) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 1022431476971077688) (lf 8523735119) (lf 8523735119))) (node (node (lf 25840603766799) (lf 837765192095219717) (lf 990910676015448096) (lf 25840603766799)) (node (lf 26941189316623) (lf 810734802398773278) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 117656200626262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 112158508154885) (lf 120959432949822) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 837764095133827116) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176198) (lf 124809469067276) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244315) (lf 990873291411587086) (lf 3244315) (lf 3244315))) (node (node (lf 88521357615247) (lf 774706000279355420) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 95663954804782) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1022425977399590938) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 999887088138846228) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598057) (lf 125353251864604) (lf 828746997992718362) (lf 598057)) (node (lf 15637815465) (lf 117656200593436) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 1035930177333149754) (lf 6107521035) (lf 6107521035)) (node (lf 1941713) (lf 138003608993852) (lf 1941713) (lf 1941713))) (node (node (lf 7600770206283894702214) (lf 95666438111278) (lf 999902482375606308) (lf 7600770206283894702214)) (node (lf 1071953480082866318) (lf 927828390697353246) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12396644407632368042000) (lf 8053850202) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 14020088513050675347516) (lf 7969687071156861091852) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 113258758373454) (lf 127558248792168) (lf 14563877013)) (node (lf 16510238886) (lf 963864886579478572) (lf 16510238886) (lf 16510238886)) (node (lf 119311374549144) (lf 1022425976594284558) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260711) (lf 990876589946519566) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 837764092583575580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 837768495059386420) (lf 13356277955) (lf 13356277955)) (node (lf 15638257833) (lf 1022424878290599968) (lf 15638257833) (lf 15638257833)) (node (lf 3440993) (lf 999900282278576148) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 87965091233814) (lf 548883)) (node (lf 99517413499043) (lf 95665565057052) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 98964502954036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 124809469263908) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 86870344810526) (lf 990882088712699936) (lf 2885787659)) (node (lf 59926672416805) (lf 8456699932) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301325) (lf 1026932873683042380) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 1022435876628267088) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 98964368424965) (lf 999902483180912688) (lf 11879456909)) (node (lf 3959857203) (lf 1026907583170740254) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 1035953266674679908) (lf 16443482329) (lf 16443482329)) (node (lf 3260681) (lf 6789194529629104635916) (lf 3260681) (lf 3260681))) (node (node (lf 86871821664394) (lf 8926494810) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124557991190806554) (lf 810743596478529582) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 138003608666132) (lf 843875) (lf 843875)) (node (lf 3506491) (lf 990895281644470286) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3359103) (lf 891820483057057814) (lf 1597603)) (node (lf 10847144907794660253702) (lf 963872580610506780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466154191170060422) (lf 918836586618650682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 1022424879364341808) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000833945388945089052676) (lf 918828887084204039) (lf 8560136014899087638560) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 7895990176750040891422) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1035941170838765646) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121131109) (lf 6493893502061884063756) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 102262903357445) (lf 122060556140600) (lf 1220629)) (node (lf 33538930286613) (lf 783720899605282860) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 1022413881831981068) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 8560136003903971360780) (lf 3227925) (lf 3227925))) (node (node (lf 10478020867438799912972) (lf 125353386279012) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 33538661785629) (lf 918829987938271278) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074085041039229124) (lf 16846127126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 6936669407425293664276) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1171591) (lf 98964972404764) (lf 990879889286758426) (lf 1171591)) (node (lf 7046766629) (lf 113256140750876) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 102262635184186) (lf 15638012103) (lf 15638012103)) (node (lf 1958095) (lf 138003608961080) (lf 1958095) (lf 1958095))) (node (node (lf 81604190059559036492267526) (lf 927837189676056622) (lf 6789194542823244169252) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 837756398149779486) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 117656066457686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023655) (lf 8559955859918876213260) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 963883578881130574) (lf 122059749982270) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 837764097147093036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 137998238924814) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211553) (lf 846754799297937422) (lf 3211553) (lf 3211553))) (node (node (lf 87971601793166) (lf 918821190502694940) (lf 87971601793166) (lf 87971601793166)) (node (lf 12685090993) (lf 95665565466670) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394278) (lf 138003474497562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 738671706910261268) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384583) (lf 126452897726492) (lf 7305757414586021543962) (lf 1384583)) (node (lf 3020251171) (lf 8053800988) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 7896134317226884448332) (lf 13893198019) (lf 13893198019)) (node (lf 1908913) (lf 16846127166) (lf 1908913) (lf 1908913))) (node (node (lf 1187857) (lf 837768495663366196) (lf 122060555976740) (lf 1187857)) (node (lf 11215841098488869093392) (lf 927828392710619166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448465) (lf 125352647884890) (lf 14027448465) (lf 14027448465)) (node (lf 1720444884832141422) (lf 6789122472035066576908) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 972878685320454292) (lf 117656670388310) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1405154423310975000) (lf 94566053789740) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1558312547386998810) (lf 138003474399246) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3522861) (lf 6493974567954688507918) (lf 3522861) (lf 3522861))) (node (node (lf 10805829777) (lf 94564040146972) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 918833286473154612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 124809335013408) (lf 909421) (lf 909421)) (node (lf 3424613) (lf 990895282047123476) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 122056796831766) (lf 1204357)) (node (lf 125905692598437) (lf 918833285130780700) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 98964503003188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 124805710331942) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 1035914784774340638) (lf 999890387479085088) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 6862963501421172195358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 112158642765900) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023651) (lf 1044959922079203408) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 98964502642693) (lf 7969876242132420296752) (lf 14027202705)) (node (lf 1482931) (lf 86869875097630) (lf 1482931) (lf 1482931)) (node (lf 16443449493) (lf 125352782266468) (lf 16443449493) (lf 16443449493)) (node (lf 3195149) (lf 999895883695128588) (lf 3195149) (lf 3195149))) (node (node (lf 837756402512576650) (lf 8456454151) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126003273486450858) (lf 7527109347266800336942) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1859779) (lf 124805307432982) (lf 1859779) (lf 1859779)) (node (lf 3309887) (lf 990906276760911886) (lf 3309887) (lf 3309887)))) (node (node (node (lf 172037) (lf 3473791) (lf 120960238354454) (lf 172037)) (node (lf 11745419427) (lf 1035930175722176540) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 927843784262795322) (lf 5436416071) (lf 5436416071)) (node (lf 1941677) (lf 124809335144496) (lf 1941677) (lf 1941677))) (node (node (lf 112711552835723) (lf 1026915281966759980) (lf 990899680899006496) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 783713204634501150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1035941172046774350) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564533) (lf 990869992742436876) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836931263069331460) (lf 102263507894330) (lf 1044938474622795836) (lf 10182836931263069331460)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 124803965501452) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162391) (lf 990906276626694156) (lf 3162391) (lf 3162391))) (node (node (lf 34636831121435) (lf 126452763689062) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 927837188803641390) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 1022405086678351898) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 999883789603913748) (lf 3408207) (lf 3408207)))) (node (node (node (lf 139271) (lf 113258623778844) (lf 747682204699901978) (lf 139271)) (node (lf 11342766245) (lf 113258019799068) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1035930175722487866) (lf 14564335817) (lf 14564335817)) (node (lf 16040714415) (lf 1130511271226540092) (lf 16040714415) (lf 16040714415))) (node (node (lf 96216999387275) (lf 963865983540641799) (lf 8560081973902582349860) (lf 96216999387275)) (node (lf 97318524477583) (lf 837756400163045406) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412305) (lf 1026938371241181270) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466164280) (lf 120955674476556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 1026933973664432206) (lf 127558113624126) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 918828890305691692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1130491476929937422) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 122055320322062) (lf 3195173) (lf 3195173))) (node (node (lf 122056529404046) (lf 86867861291036) (lf 122056529404046) (lf 122056529404046)) (node (lf 1548465) (lf 95665968349230) (lf 1548465) (lf 1548465)) (node (lf 57731273498665) (lf 1022407286104293408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 747678906165018644) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384581) (lf 8321728517) (lf 8560136011600552755226) (lf 1384581)) (node (lf 11611234467) (lf 126450683084828) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 963882476886474828) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 1022431477776384068) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 927840488210939956) (lf 8560081975002093977638) (lf 5435957263)) (node (lf 11879702701) (lf 963857188119035934) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 126452293746778) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 7969714092754625363980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437539397651) (lf 1035945570965700694) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308765289616048152) (lf 94566322274348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976598687) (lf 1022401787740766228) (lf 122609976598687) (lf 122609976598687)) (node (lf 3244337) (lf 999887087736193038) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 94566053412892) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 927840487338524724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 1044959918857977888) (lf 909411) (lf 909411)) (node (lf 3424615) (lf 122055723302932) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p35228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c31b83bd0de6487441486890e1e1f742ba52598dce1b1c36c8c090a021bdc8da857487334964604917f07320b641ec81daa4b3304c61686d124b245fe375917ea4b30a1c5cd865105022d1c92bc6e7075230ac90ec63724394956284850b0071494e5a386370de5155636c836e8a9f1554350854e88ef11e423b8038a4a31b9436786490df1493e2cb85c6a473167432d84310daa1762915c471245548de132825f0b7120266158809182548d62ce85a1048d2026372863710121c3c41486ed0cfe1a0490cd17b0ded20263ee88090ae61a3430647e58e1e202430642978c1a20a441c8808840b304c10282968ef31c343f24297a46e11ac32786e5052e1de491a8c210e1e30ac35d862f053720a437642059826193c3149219040a0a6c37b883710761c3c38488290fbe30ac23586e50dd6490c2bb86f102f20ea41d25219a4322fe4372846b0c5248e42bb8629249b0c9c0bc924b8dd60e9a924c635248d48e637286eb0fba1c3c4148327073e0ea41e08b47185618e437952198c522454488847508e648f490c9237968e30ac31b9246a4330cbc235864f0dca1bac91a92390e1e20ec41487090fbe486491b52478dca490c376924590521c3c3ee88372345490e235864f0dca19fc34186f7236a15ca920c82d0fbd48fe1409198a47b11d42398038a36b46d43ef523b806a065a91ad23502f246ba91bd237074948661d49218a4731bac48a89110dee0a6c1e08039065e0e7a91bc1790aed1c2e385883ca46b1b943ee88370af648ce34486f6a463167c2d08038a45f1bac19383a6a45b1b4437b47bd90261ef2915c64523c148a60be8a2ca44f20ec38487df106e1c3c41486ed0d0615ca912c6e50df14876379921b90521bd638786f4a42703ac405c28705dd1de62cd864323c11bd641b86f685b31b641b442978c1e186430d861f0c8e0a5c132825f18561b8c90d92130ef22fb490e8b4710162e6c13a823d064e30941cf859718260ea437a88290e1e2024306846b05b1202e11d82968ef3202c616829707961de2909c297185a202c615861f0c1e18dc5a390c30cb20f045cd83cb17d9202e3078619052e099412f8c2b101618bc9095223a41620da90ec3c12185202e3078619052e099412f8c2b243630b440586e304c2191c30f86f9106e1c3c41486ef07520b045a383bd1459486e35986bb0b723082909d213184148561b4920f8d5e155a405c6cf047a30923bcc23b17351c2e41087fe852f0a5c32c8b9a8dff106c2e34297985a0a5c16cc65717fd0a6e3679214852f304c23586e7241e08140fe8647045e195461285970d9e486c5a38275052e0a6c5f686e70c8e187c30d83a7185605e431b85770c1a1f8c409880c85370ea490e8a2c852f09d4323922117da0f2c37f883b107e1c24385880b0ef2183416c829b052e439a910c61f0c360e7a90dc655184a191c30f860f2436487e18682c0a4371b3c235921aa43b1b9c13d83cb030a46a68d486fea4370ea437b883710761c3c38488290fbe486661592178dce15cc34186f0a42b090c61252138d8216e237bc6e50ded483e32c920ea42315cc24287bb8fba20e43dd520f922a1954123520d8fba482e41c8828a413204c3bc5207808a47e40a4520586fa01c4901c78d0e2f204438b520186560da28ffc3ef08690b8602c85c905c2091a1afc04904be07f4114435586aa1a6c1af40c3808a0ad406151fd8e6a209c3ab51fb820207b28fcc12f025a1ac2031c06700c6025405a51f786420e7a8fac31f06d147ce023831f065605228bac6d722e914fe29f85450d614336227844b219947c6023816d011d47be2ce85d10c5547b60fe8226a3d70d641aa86c304d617d28f4c6c506b1479e02d83f308e210ca8f2c4b909f9431e02c827d04fe091a861c26104be0b0285ed0bd218e10f486150bd8886112485e51e384060a3a8f0c6eb050218aa8efc17508c6476a8eec04505761264063508f84b6095c84751db80b2098c04751d9825605228ebc25906ed4756095816d02914726129801100020a4c10891c905ed15262a585490d61474e02d8457011d474615c91caa39f04ac1a68148a39b472c06286450581472e02280c2a3931df43afc8270ebd471e1f183d922151ebe41287aea38b1b8c3c887970e1e1c3441487e50aea15dc34185fb0de9470e1ca868f0af147068c6860b090d46fe2ac858ca37b20e43c851bb8a2e1ac28dcc329070608e41b351b790721faa8dac709107546ce26e8467090946c626e858ea35f1bac14083c1074546b607582ee8f271b943c987970e121c3441d87e50dee180c2bb51ab86e20faa8c6c639231946a68c98392a30f165435f8633230d16de2cd85b6a34f1d0c40c872aa34b1b6435851a38dca193c23586f70d1215ca8d0d1770fd5467e111919d8b3610542de519b8d7a18dc1dc86eea3331bac8cbc327073d465637286fb0dfa19fc2fb86eea31f1b940bd918f0e1e20a4378867f0d0a1bec1c89193907646464168792a31f1b943c8883707221a2c37d518d81660a8a8c5c317071d46261938287073d461e10785aca30b13742c551838dca1f743ef870f0e1220a441d86ed0bee1bda8c0c5db0dbd45fe19383a0a2fb1b9432882750df245ee306883b105a202a8bcc6e7030e0e4a8bbc839106d45d62ce865d048a17628b9c3f3087145c6233841b0961) (ReplayFast.packedGroup 6 0x1bac1d143a58dd60e928cdc6e3233516f62cd85bca5cf015c97352c98c7e4b2291ac05924691c06380801aa5eb03b405292f3814e18aa1fac4370b3e0fd435852f19db63e9c0d3900a815b1ac409a80aca5df188c146828b0d624bb6286850f007102b63118621015a48c2975c6490b894b9e08984bb25cd12de25b92e987e610d2973c0a701dd4b9602b805905d94b8e319820f053d4b8619385549a3316542cb8d18a5bf119c26e84b299c71b3c3688ce2a5bb42fc2d39096a5b7141c29652d99e723ff40d690b8a5af115422d83f6a5ab06840d68ef0a5a7195c23884d4a5a34ab4019824706dd4b3e80481ad1e853d167b08eb5034e3d12966c025004e065a3c8c6e30f21482e13d882b8796482a2e3c5c710554b2e0228049075249b494f88f7077222ca936c30d0591482e32888378dc620da8c5c6bb0c5e1bbe37186eea2730c3414082c28eeb204c3ba5093834e36fa823d0471f82069c77a46f18dc61bc2827c27b23153c26023804500923c2241bc6ef241620da825d04b227d1f0e40987c2a097169c89c4fc79dd23be40d3904a9dd306840d68ee89df7011c022804b1f8e3bec0d3904e8f2349b43c845418a821ac2784cfd7212606b478452c9808a0124963c30104fa0b0a962c20f1c0d4b0e1258e2ca56f4adc03843a785ba0e9a05dc071256e02ea3ffc6550bad1f763ee88390fd6162a3e0c7ff10421f023fcc8130ff14b0602780d9079e036a94dc6490b851c5640c871500e14a4e2768dc1a52601c26d0c071253608426cec7f7104220ba6adc54303bd355e6ce8d5b0376355a6cec1c1037a36726afcdc11abe071c6d052bf8fa61cfe412873ea54705c495152bd83de4a9e95387428e6b209c39a52bb96964ae61d78b56a56f1c7c38947d58faa206495ac75903e54ace3c087e90e5d4ac6092814ca55f1e2c3bf52ad80b20dba40ac821102a1a42955c8190fa94aa63aa8727904a1c9a953c8190eb11c7e413871ea54b05cc951c11b011d4a8602c836aa53f0ecc1d788b0a53b0474047529b8ebe1c4a94cc5690e2f01c438b87d6a5274a4c38a52978896059c2c4856909de4a563ea929390321f1a948c05705e54a3e395876190321d824ddc9b91376023a946c113011d066e0ba808e8333066c0168198a5170c4c188808ea4fb0c048e1c65905dd46de0ad81690a7515ee1c991790af514c612982108a5314a434c8530a35b0cbc196923ca2f31e643d187e6984346dc3ee47cf90421f3a406c6e9030a470a400c7a30f3118b64098800840b18b430b860f185a1b941028bed182618f4338863f0c762fe45a38c2b184211a41d982792492165493e8bff106220a44098839101a1e443068651173645e48d68acea2f30f348bc4837906e1e4437cc6e50df21a2c1c75289a37a20a2942c3b514594a0e2808574a4fb1ba431686ed0de61aec1d98c210c862d1a384c5010ae51bfe37481870aed171e41687ec8733165c37f4205a50a2ffc102927d0fbe1c2441d85c717360a1c1cc8915250e4a0c612865d05e60bac08881d5014603ba942d27d0fbe1c2441d85c717360a1c32f9287184a0c1c94252878d9e192437b5285848a0baa93ed27d2507171c5cd9281850e48ba93fc41b0b8549f60bc8c2b182648ce3f89232a4b71a6c1968527081200e292cc639016646ca929c415095148a67fe81af2171488619392208ffb13c426946fd88ba023a2e3cc130b8e2b3c3fe86510dca1bf441d8709185648a4929474b904a1d2a92bc75b10131c5c038478b90321e2a3fec3cf159e171e328925b04e6187c314828105160a345a3927d18121b4460985010b8e304c193925722fe05e492c836e8b8f304c3728399122a24441178205101211a45ff860717f213c492b917f02f206440ea85750072134c3ef8419085a1c2461287fd0b8d49f619383990aaa15fc1028bfea4b70c9c32886eb23320e9c1e08179185628b45a3925b18251e3e3f4878ea4f7140429d52798b9e17d293bc70f0ded49d6406860ca4e7196417552718e1220aa90bc32705b11c3e373883710761c3c38488290fbe485c2fd86f2a4df05e48bf52278dce11a431a9226a4db1c3c41486eea4d71bac14383a2a4d30a1c3155267a47a18aa932c0eb09a9498e20a84a085371b9c3f8829b2465498634d86af0a550a6e3ee86f70e1e19fc14d525f90721f72919c6e70aee15d43019232a4a71b9c3ef882b24bd480e37286fca32f021c04581f8922710c48ba490f8c9e1bf23f8c6e3106e20ec387870910521f7c92f4399983630ac1cc8acf145a079c8cb86e307322b3c60d8913121e49841f083df07b6494c85690a91066480c386c70d0fe149868c48b9b079e30b28c4c6eb2311465e1cc8acf183628b40f386eb21760f8489e83bd168e0a048cb520384b2163c2c6810b089605a4038920306fd497e2bb85750bf61a0c37643998732119492f81790322304c37385770fba1c3c4148c2b0dce18a437589151222494c1cf832d247a11dc6168bf924922ffa929c3a90782494a92fc629245d0e661cc925d851a064c9174399873248bc1cc8915122206449188c2d182628b40bc86e70dd630ac92e925b168e18fc31586570caa2ffc612846b24861b3c8c18576a4bb1bac323864f0ca218ac5ff8b9b242603ac33984d48733304c1408287168e2e6c1cc8179145a30b43288c2b24b7)) (q (ReplayFast.packedGroup 6 0x4f029e4c65b0daa10c42ea53c38d924f0a9e3c20f0d7e16aa9e2c60b072d4f0e1e786faa7830f3490186fb0c0a1a2c1cb53b9879e4ee29dfc381277b0c7c8f453bb875e20629dcc65124054ede1e0935ca76b046c0fc53b38652091a9d8c27d05894ebe13e82eea75b09f431553ab830e0e529d4c3e706d14e9e1cd86b0a74b46d42bb53a388ee18aa985c6c326154e8637692230df54df61da818526f94e7e3b887c8a73b1b0c2db539b8c0e15ca9ccc09b00714e5e31b86eca6531af499453958c6e0ef414f53098c6a4c229c9c6bd2723460c919538f844616e29c6c32107414e2e3f886faa3cb194c8f25389851a0e8a8cfc6c1233d4e1e1439346a70b0eec9c1c6bd0de1495e92b81eca7031ad4980537f8c520b129bed1c507214dee08a84a4a6f3021404481f8a6ef021c20b53758d82114420b53738a5614a43608416a6e3141c295536fa41a15da9b6c4090a4d4dae1908358a6b7193c48784dd26b64b7a9b4c7350e214d9e11186430b794d962fd86eca6c70c5c1ca53618cbe18aa9afd1a10b19209e1e68826a6bb0a041cf535b838a163a9acc3210d614d5e226825d1b83370427453558ef2210437d53538d921ad490d53518c5e1aec376534f85024d1a9a6c28b051a49529a5c09f23954d2610b82c0a68f0efc8fb521ba30615cc2fd860324361bb29a2c7ed0fd64d0e938917726831bb42fb86f6a67f45dc2b986030ded4cf63fc85a8a6771de42ba53398ab21b7299bd2230ddd4cd608982eea6670fbc21952a3a60213749518832a66306ec29d532f8a0e149a06fc28901be0bba996c8330dd94cae9208572a6530eec377532787fe1e840385325a31e134a3f9c7f310354c8e0bc83a08823190420885b6a6430dc41ab46918ef21a4298fc0a301d94c76938881ca6371adc2ee86dea63314e43e787e0a62f05b40a45315850e0e7a989d3090aed03d605180f4a623166c20a852d261f47e40a4530d8e261dc417d530b84460d5a984d20d0ddd30860f3817d18414c1e0a793058e7e1c1a931c64124c54c0e05180ee984315d4610858ca60318d437652ff8c821b0420a85b6a5fb4834378482589ba209297dc6b525f318d494d92f5a41a1bb2975d28907254b4608e81f8a563150c2b752a38e1a162a94dc501252f11a42b952838bb610642e1527f88d615ca184c309011d49d62348576a4db1c4c3b882fca4b7157436e521d84f60e5a908c7cf0a71481e08880f2a3cb09d43fb44d18c3a13428e7c3ef086d4736197925a817700f405d457b8dd215ea8d4c6e72421463e02b92f49abf0cac9684d579aae357a8b8c6e324392036234880ca27305ac903504f808a4732774c109252d20e6369927e904f0ed48c748258c9645c2410c59725d50e9e37583a6903f06bc77448198dd2413a40bc0512561204e2cb929a902318fc936480f8c7e44e2403c26d2545201637292828e131b9c3844531808214c2401c45f23c91fee0b691ce87271ba41c945a98b2a16a209cc03f0271170e2cb85c284270104109421180820842200c04308010ffe02183fe8807010c20140b9807a02e205ac03d016902de01e80b6829f01440a7414d80a205320a9c05102a505460288150829701440a5413d807e04f206bc04f01ad036e02780da81b3013c06c40dd809e0372119c053046508d602982348463014c118413f807e04fa202c043080908560208214846f014c11b413b807e04ea20fc055083d108602a8420883b015420e442380aa108a37dc6e50df517162cb85c48fe720e43fd47ab90221eaa3b7c8110edd1d8e40887628e472044391472d90221cb23dac8110f691c1640c87048f67206440147a990321ea23b6c8190ed91d0e40c87428e6f206439b47a390321eca3c2c7a30f091dde3d187768fa31fcc3e847538fe61d4a3fbc81324e91fa6410881e8f0720843c147ad90421fda3d0c7a10f591f6e3d088068f971e843ed47b98f421f2a3d3c7a10f711e7e3f488048f031fa43cf47718fd21e023b4c7e90ee11d963f487648e07209c381474d904e1e9a38dc8270e991c0641287008e3320943b44691902e1a42306c80f0c1901c638d80708e271c6403847118e2601c2383c71100e1006e383801a8e0b1c1400d47038e06006a416c3cb0ca21b940c2827b23511e663cc87a3108648923efc3cd030e0e4434786e50726182c3458605244a20ec41687df0af1243e372890e871f1ba41c743978dd20e5a1c8c6e907210e5637483948ddb1b8c37646f38dc61bca2bbc6e70aed15ce37385728aeb1b9c2ba45798dce15e22d5c5950b5516b62ca85aca5d3016c97444b780b612da96bc59f25ad1ffe2ce87fea5a713c4969527d84fa49f2170c26105c1030e08b80c2a46f166c91b51ff80b647fa909c65f24254bde327922ca3ef1bac8fb51ed84be47b28eac04723a9476602391d8a3bb04648ee424780b2091a21bc05b086d10e602d8438886b016c21a443380b610ca8b9c05b22e5089e02482268193011406440c5808a0312103c5a1040d0fde2cf83f68293011c0a440f180ae03c207ac05701e917662ce85d881e7015c07940ed80ae03b2077c05701dd031e02280c68197011406545b98b3616e22ddc59b0b75175e2ce85d68bab16742ea422580920892116c049045908a602482288457012411544178096105a1cfc6eb073d0e8637583a08747) (q (ReplayFast.packedGroup 6 0x54fe083926caa7b01540288daeaa7703140168148aa731a7c355859d0b3e154c2a884bd086954de74c85891d4154d62cd85a104d608a2a99c5010ae9216e2ce859f0a8610da42bc85710b6023aa98c4932a5f116420b552d84ca0d9a950c69f0d5a4a82a8dc0472a3554ae34f86ad06d154a603887a10809549e6a581ad1b2954966fb8d4b035a068c6ca94fd1ba9548e08c84fcaa4309a4114551f9bce377c19c8d80aa3b3a4475185351b71546e0959519813a48c2a8bc46b0aed4e3e361938ea4f3115c93c47178e2e1592a8ac60f0c2e0bbaa89c35f2a1a544632185b6aa1f0efc8bf527984ca49e2a86c1fd0449542e08b91caa8371404a0d5509864e1b5c1b45507865a0a2c1cf550582d60522a81c5bd04d616da82dd05b1e0e069c7ea55018c82102c2de54ff8c8a0b1aa7ec16f23b143be79a90ef052a445aa7dc117023e12929bdc11d26f553ce08a84a6880f18f427c84070949537e33d83eaa93b52742c654a1821e4c7a333c6730cce18aa50bc05703c1285628085788deb1bd440d4a1384d208b2504c50727e527ae50d86eb29e62834a508321298a28543679287077e286450b94c5142a1b14a59883b24e24e0450493211426467c9cb89eaa64318bc2ee9320a98b167436a93caa943281450c94df0d361b0450994c5107649c48cd918b07525282a62ca190c5e286c50b86c929e62834a5992870dee28543278a0b276e4f244f585db2336083ca628830a9bf53cc5068507143653ec94394dea9f720ec938919b29a627aaa7cc52d093614aa9e5c507279553cea798a1aa9ef1b44280921aa6134c2494d54f5a66e1bdaa79c6d12966283c280921b143153c628094ee9073165c41c54ef8dda483493f54ed8d9a1574a75c6ed29d34c7436e54e78b861b7420c85590a99537ea6f8a14a9cb10c436a854ca56b1c5495a54e39076538693886eca9bf16749f954dd82f215d2a6dc3f90b51536637894d7905253568bb9286a33b1b048ce54d385020f048cc54d18d86088ca67c3c506ad53362bf854ea9970c7c16c54c98e4202d2a63c71f0ef91fce36e87f30b8553163fc85aaa987500491254c188ba105aa5fc41b25ee20fc3e184b0a97b49fca5dc77910661bcaa5cd20d0ae952de13c838ea96b4a1c50a54b394321ad450b54b18bb64bfaa57c6d70d6152b636486f686170b04163830b0189467e322919ea64320fc41e87f90fd216ac36f8209264152ae3518356a953088c32182c0a94f141c2b7533da67a208aa52c2c9058a085c1418038a9470ed437954a1a47e27aaa4fc6bd075e1bbaa4ed1a10ded4e3e321938ea93700cc0169404a7d30b5c11851e7886e10cc8f393e8a933026c08691cb018a50b4076949788e2197c9d654958f4e1cc2a49c28529230904a47c65d05d55236a3e8706a917049409e44ab8c1e187425244a3895618542515489893e1244315548782720ddc3c7873aa8bf10f41f6813b28be0ffaa42c2e72759520e2e08232a903190c2dc547f8b8208d2a3ec73f0e32052c11881b9059603b2a3dc03d020a1c1aa3cc5cb0a8e10daa3bc101007a014409287110e6a51caa3ac6170c52129aa39c1ad027551c609381a102751f56037806b00ce1f542b2546f88c617d42de863b0be951b6037806b095e073420e815128d71e9c3a444d787da0ffa268c4d109ad40f602a8051207951a6044856ea8cf020c2b754658296005411854638d261a8429554618c1e187425353ad8c8a4eb2a2fc7a10e7951760b9856ea8b7110c38a520f8db2483c2aa45d78dae197412285d68933122c24c862a86db0954020805102b620221b2c36d0d460d92a2cc163024a14d40a745118a22146c3585457897e03c2a2ac131013a0e6c0ce54538e86053aa28c1310d61513e092813aa89b0c7c3584201840208a2a25c34702910d4e135803323f20d4c3b2c5b304511c96036806900de08443b2873b0e4a512609c800f01695116036806900220054a2254478b9617d2a22c0b527ba04eaa21c6d90aa1510609381a7027550fe04e80c4a87b02a40cb475d8e321d72a1dc73f029d50e604980d9016e50de38f8728a86b04e49f5814ca8670cac01c54318126036aa17d40d0e5550b604d810d01dd1be68bb91bd0df150ae356869f06d550a69129427a3260e3aa12c1190189508e1338228a84307040ac94110252507e395874302991bf602586fc802f202403887450f4e053c00b841ca83b19445e7541b8d9a157429c54198d8a495429654178d160e3aa0ac1290295504e07e80fb2145504604c80d8a81f042407f8f76a23f112c222911ea81b1d0c0a544eb807e010c0208fd889cb139403484eaa8171b5c2ec479f88963a7a2f4c79f0bd150268539407a24e16248915405a5da1542a01c6af0aa1473e22891cea8031fa441e53ff83f608429fec2b1044d4fee6cc833b1c314fe601891caa7ef0ef49fac6370de54fce375832723494fc614083a28633021c0fc420b8632082c1a053ef822a032a9f6c10f01e54fae39a8740a7d3196c31553e78146065a9f2c10d01954f8e32892249ef3071c7bc53e184ae20229efc6b50de14f763918738a7b70a1c925448788d2121a9ecc6c90df54f5e36886faa7ab09141b753d38c6a1bca9e8c6890c0615ca9e7c8411066480c37d85f70cfe1bb29e6c6c927414f2e36286b0a7831f9c3bc88011082) (ReplayFast.packedGroup 6 0x38cc36283592c4e53142fa436388c600cc7188e330b6a08a419285110dae17d21a9c157024600cca2c87410e6a0d4c88685b504520cc409e4353a8b21d0439a81572a82522c2d18331045105060ab805100de00b4230845d22224434a3d95c71e3101be019824900de40941b1910304aa097486c91190282115c231845d221e444c88683531fc658ac19882290b4655021a9d02506c6440c12e91190282115c8878463222614d422e910d07da1184888808700de01ac0338123005a04ac832814f22161d1439f81c928da1ed43aa8f87083a12b4077911703a642842c481f082830d8c881825d2232095486c824f21f64094037806b00ce09240918033006a38c471985c9025604bc1a990650d261734a5782cb0db217d421b910b0b4616bc2da910f039244341f6814b0e821d143a6872d08023b0423e8f8705ca57cc78c82c5090208948888141022657b2aa0c3ed28b25504201476582e6572a2e4c3630b920c948f445c9804e007c019802d24aa0d8c881825d2232095486c824f21f609247188e33044a08a43b285af0b6a14b42979637058a0cac35886d90b92519cb1954af8066091c19594aeac6f431c2e6963586561ac2b19c2ab291203122e4c5c90cb2091ab18c5b50be958ae1f6806f00d658aca4585a30e721eac201562b8a6a01bc035948b0e661ce439e87af0f561f2cb158564ac5f1624888911708a612f4219562dab623e1ab11c1ad2bee3c621b1c02d004e007c01980351c6238cc195962321b2092c12b90fb22320d8cb1685cf2c524bb435886c124f158b6887962321b2092c87d836304ae4464195902500de01ac1248123005a009c00f80331c6238ccb1684632c4e14cc976814f0d621d1428d87b5221a0fb421085bf0d8217d2b16d10f2c46436412590fb06c6095c88c832b204a01bc0358123005a009c00f80331c6238cc8898535029e1d043a287490e9a1ed43e592550aca1ac4360962b221a148488a562b80de09241f6841d08420ffc2df84dd0bea11848885623a04a01ac09180352c461b5c1b186d921f6094488c9627222658a48878535029e1d0439a874d2c560cc41a6813d1fc558ae0378249006608a42d185b5221a0fb4201562988ae10dab13c1752c4b118c2b75623865609240198e311c66142c1a186b12c431b04114561f899203bab0ec2252a2208a2b0dc1a71e320454b0cc49b01894a76013801f08b24a72b0bc1150189585608a91caac2703bc7c3561188fa12040628f18ac1f0704812560d820a120405b560b812a02dab04c3e72205581e21f841ca57b05640dd92bd029958162409603a22a580628a910cabff1e3c3a3557982ae56bcabc55fd812657ee07c80d8abf31d5c0f955f79c6238cc0dc81c12beb52647c355f38136043406248ab84d6474a454c8ab1152023aaf8c45f0add57be04e904ea8b70154a2d55ed803e009c047434f803a00940474343869e0d0c35854498e3e5122af5c05102ae5632af4c3f1082d579e22f84bd0a8610caaf2c05507da4c9aaf1c2710be951c60af9470abc304cc0ce55df86964752aeec09f014218aaaedc03f03e61d5c3ac87350e2a002409d550d84be5432aecc4af01b1575e0e39410ab1b00fcac655d5807e058c225958caba728f451483af151557461f685c1083d573e08691caab9b141c2ab55cb808a045404744c38976130c31555c9887a0fb420e83ff0e9a1ec2171c4c5099618aa16ec2dd05c618aaae3c43b010e1e9426b847d0189571629a814cab870a5405c55c188ae173c97447138e2656fe3c78376ab7b014c22185c10e2656ee3b48234a7c301040ae8051089e4f82adcc159025206ec95e814aab6f09541bb55b5806203c2ad9c4c9086556c62649302ab5f4fac09d55ad8f6a2024002841cab5713f431e84a8ab53029416e80f0ab4f010c22388089d83026406b481f903e3b040d28ecaab4b27a44ea83cb13a1371e6e381b1034a34baad1c6230b361684abf80c5010a045c11482c0ab4314d46de559f9a8a16246a3559b9ba616246e85519aada5462abfc6232b353926abf8e051c920cec6c3559d81f635c2acdc2c72b0a0b12accc6ab0d2e0fe42965597866e058409c559582ae55e6092814aaaef55dc74484451d3d4b0eabc92c31c31564e00a8210ab230cec9ff558f82ce057c6c9558d90121ce409d558b821a026c076554faa9e07b26e3cdc7034634eaac4c049008a0b1a1bdc8090db60deaac3c095016956162cd85a12845560e08580fd1ae156060e982f2aaff55fc6c483351b0555fe19b83391c0d0dee3c6837aaafb39842c48e64aaf7125c062557984ae09447005577889a112473f4da183f63682abad575035e06946bf55759b1206846e35573820204246a25571aa9a2a02ab7c7150e221c84a24c7352891558eab18d3b035a3622ab1c1af2ac555b60128073018955ae1a69520aad33a7c2c48ea6aacf014c0278d62aacb026c0785563836234aaab0d5611c8e0934716556184b6094470d485b88aa216aaafcdfb1d361624751555d9b2616246c8555b9be606846e855599b1e14d46be555782b236ca95fc14d257e1592aaac7d70ad1554e8ec80752a35554639380d6aa9f1d5439f814aaa43166c2d09520aa9b166c2ce8a7f0bba29f2aa5ce530db63a82aa4c02d0189551e25f8434aa8b169c6f7554382b20532aa0c7ab0e89)))) (q (q (ReplayFast.packedGroup 6 0x55ea077c02d2c1e445c7c384c1022603ba8ddd0fb046f170411b511f8246052a38cc1a1037607ba2e5d02500aa01bc00c9119088602c47f1803f0632428408487070e7e01bc091814b2c4657aa18cc0b1003244647f1803f00de009c00f8173019e4444226902500a2135c88791170b5e0c64ae5808f1e3203dc087947b1f0e1c9c257809301b216ce0e6910a863305cc18c45af837207440e990651f0e03fc04c84af28b61cac06c44d7a22e11540b992b08423069c04a8105256e5832067c45f23d502c688f8fe280333f8c01385af0032057c0b190a10282444a00cc5af0162033c86c8fe30246009c00f80192226118c0a090a10422023c2b7810d0a663e1cb0795af102e4092108c027028205d481291030672048c09c87330e7e16cc85040198b5e02c47f1806f024604ec39987390e321eac108847d0b96443422384d7080a0ffc88785a30032115c93c85f521f616fc11a42119fc602c410885af2a9201bc09180f70232575488845cb893644522d7cfe30162084478c85af23ce444c0b195c7024604ec39c869300de00d4a12949b0b965634aea95a708824444886910f0b6210cc27884168b97444c080810501f242848888f870b9646ec88755c780de048c21d84612b8e5632a4dc5331e3202c40918fe30b5e479c889816302761ccc39f814f20495096091816302761ce4108806f006a03dcaea95a7222244342d884fb082d479e108806f0246009c00f84630a364434812815702761ccc39f91e7011e15bc07b958d087a443c9ffc543222d479e0ab806f02e6479c850910f087a51da2d7cfe30b5e447e0ab90248b5f3c640588fe3024600d409d85af01ee040408280f9214244447c3846123d6444c8dd910f097e447c2e551bba04a1ccc39f94588b9700b4013801f006a12fc21980ef03a6526a2d7c0b102463f8c108806f005a009c00f8033006a38c4719958d087616bc220910f24aa58d47188e330d46172c21b8549222d16be7f180b10422048c037958d02761ccc39f91132c0610ec21e8445221e44448f590a10b5e409288fc5cb0869084602890248283118c3b240b19fc600b40a09025016242840d081ad20ca3c6488a8133026257dc10891130592447c2258447222244342499424a23f055c02890c7807e2fde03781230ec72024288c74502950b2607b8109287e125c8884211a14257dc0ab8051007e01bc091802d0a2a4434108910f087a0b24062808301ee20243a2856f0a66550a164c43d08fa125caf28109222108467188e33006a51e48dd40b19fc605048128157019e436401f806f1c6238cc88f9065026604c48638f19222a02c4af680f7023a444410891130ade145cb0285150d6244342a384452bca443a108c11d222203dc0ab8051007e01bc091844b10121ce409e83392c1102c67f180cf028240948638f19222a055c02890d9007e01bc091817302e2444c8818355067204f439c87630162084410a93ff0032168c87d82c924f2443a164c4410a2102c603780b101662024ad3844b221a44442498bf70ac22fe215fc2bf0c2e0b22863c15721b201bc091802d004e572c08a91cb02e605c482782912226440c19c813d0e661ce439f876327fe43ec86385cf28b2443a88fd02502ae01bc0168027034e3c6488a95cb022a472c06284972c3605cc0b8829108fa44448869103223e0ce4a4587390ec61eac108801907fd050681284632226058c22e910d08ae443c1f68461222210ec0438123005a14d40a087af0e7e581c1b1d5c5095a12bc1b140cf819e4092a23d5f51e310d4e7c3961f222d033e01a8e311c660d4c8879447221a033c223844522264444b13d5e7222d47ae0b9811d2bd9479e0b990a10b5f115c0918035222e150c1a1d5b31f0e583c0a540cf9c6638c41a9910f288e443422b8fe30066033c2d18343044a47ac2d785a308ae055c028803f00de048c01680351c6238ccb1384050f4a1d3439f87112c560aac06291e70a66053ab15cf19058a041407c827d2222515c7c35627805a11f40628f19090219d488851eb82ae014401f806f0246009c07b870700e2563439f87a1080a589c8f590a0ac4f020cae5811d1e32120488851eb835a3c642d9d5f702950d0e06785b30b463f8c7198e3106a6443ca23910d02ae014401f806f005a007c19883250446522c1ac87390f56202420280f708fa474c06381711e32040485040cf86a6443c22b8fe302ae014401f806f024600cc1148331064a522c39987390e7e1c6440480f7068647ac1ac85bf0b9e1a6487d8135029608dc0dc80cf2c5a445a1a1c01f01ee474c019822908ae00d47188e3302e242842fa810901f6172c8888f87068612fc2878432a83300b4013801f00665062a23c457005a009c00f80330b6a495411483250d8a511c35855c7820a4442068c53502ae014401f806f024600b401983ed0a22522c19882290b46100c3d2874d0f5e1cfc06887108a2314d4028806f024600b439987390f5e1cfc40480d1883a571407b84ad01a20d8e0dc961286a70d4c220843d22260d8c88643539fc6055c028803f00de0d4c889846306c644341f691172b8e01c43d085110b46100a288c0330a2208a2ae3c027003e03dc04781732142040408480fb1e3244447c384c12a4651b624b91148a233f8c1a98511222517360a785c9a8d61082288c32508c6) (ReplayFast.packedGroup 6 0x64042808d28da13f218cc4d7222201440ac81230376550c3a28319019e3e1c3a0871f0032023403780350b5e44340218809087a11248879119097e17bc21a45af803202140469117098213f423e84952c163c6226bc05102b2048c0dd95430e8a0c640378109257a162488991152c021076021844510110c6600c808500de00b401a81a103463f8c78c9115025a04bc86380c5221a125c021911102120c62067c1230376550c3a2815900a20064042806f005a00d407d80cf0342068c7f18f19222a04b409790c7018a443424b804322220c6609d8808819f03eca1084ad024606ecaa187450e5a1d043a6871f02b2014400c8085011a01bc01a92bd222e033c88784330a86444c2c495a72222443488a849309f9033e04c8085011a0d4c88884fd08fa02dc78c8495221a0fb421e83fe8033006406791130a324452067c5b3019e42842d78f8701f600648128159025641940dd805100de048c01a841d221e4454291910d0086111cad387070e8a1c9c18c441d819e42842d78f8701f610748888019204a056409590650376014403781232b8a11043a288092b4e00f48868f190232135a2d9c0cf214216bc7c380fb083a444400c902502b204ac83281bb00a201bc091845308be11648879113221a5714ad387448b5f107488880191c6238cc08984d7221a16cc88985af1e32172c3a0874d0bd2443c1f695f3088e11f41ff45e9822600b401a8453097e57cc21a9565091619749d691ca8b97006420e9111022616cc8899025019e42840ac812b20ca06ec0918035029a5714299910f222e114cad945af8032107488885b32226135c8869025019e42840ac812b20ca06ec028806f024600d408081a30b5e07bcad38745029a5714299962f221d16ce013801f02de117c04745af89ae44340218019204a033c850815900a201bc3ac875b0e2a569c21d911302de57b226bc41d2222006422c81432bd9107620e8043221a00642919114883b00d400c812d025e04ec06790a1021240940ac812b20ca06ec0288bf686c7115404743538132576209dc43b089a10fc88c910f1c6238cc222844b221a0d8c88940cf803204bc0968027006a38c4719816b019e444409d95ed2b963c641a9844d088a112c21f9119221a444c88783638a3651e4358435382564194812810f1f0e071c04a803d01ee01440378353221e576439591150e2a057428c911286a704ac8329025038e00f4028806f024600d426b911302ba1c1c393873f063350440a684ad0a6610ca09dc13b22261154887845b221a010c2319119010e033c888801902d640941f3910302b607e403785af222d04ee21d8087019e444400c902500a204ac832806f024600b401a815d0632443c228910d00860d0c09d8533222e0b243b1413b808640940ae805100de048c0a68745027620221a1c1b9038e0d4a18cc0cf22220d0c88690250a6a057421d808700a201bc016831928f63c6420780c48687409429a815d0876021c091802d07da0d0c3d7873f06c610721a1c043204a0574028806f0e0e04ee2d99116819f00640b59025004e007c067811d253a444c047910d02ba10ec23084532232443c29a83ed06321e9409d4319a04a048ca1d413b803200cc20185a30b4e43640a2822881a3072caec40b18982445a00cc01922320c64889844f01623f8c0378123006a409402880d12b1a04ec2998535222e443c164c5cb08a64444084810501fe428478c8f870992074ca16413b827650ec39940d1a04a014400c91190632444c22780b11fc600fc03781230686443c29a82c92142034488685e901ee4c1a068c3192226006488c844f1fc6034486c85a72a8117a600c91190632444c22780b100de00d43a49111253a11640b891030db6445424984170ace168c2f487d8a37712540624749805a1d2488fcf19218f586488a47498032446418c911300a2113c058806f024650eca3d42c9a232444c22782c8868740940168343010e114c2289111221a584488b8749021216cc85047498632444c7f180510032446422780b1007e01bc01988090e221ce43a6948b080a0cc42d185a7045243622d9ce311c66041407f8f191f0e074ca4c4343a04a014400c91190632444c22780b11fc60d0c29982c90b664282164c03f00de00b40d081ad23d6419478c911522220b242c487168b670d0c299902500a2006488c83192226113c0588fe3007e01bc0918027003e16cc0a687450e9220243e580f7218e023a2d9d0251fc638c471981b90b6641940d381c7288d16ce0dc90250262066498a910b039a52847c34343a04a00d488f8343222e56cc2d98f86a23f00d4028801922320c64889844f01623f8c01f806f0e8a20242e59116a18f05c488186db0acd172e21984bd2b66444407f8f8686874094058911e8633006488c90c72222113418c90a10b96443c22a80b11fc64ffc8128109221e00fc0378123006a0144383873f0686445a863c5cb221e00d4b1345cba04a00b47f183192142172c88891eb08be02c400c911900de048c013801f006638c471980ef218e03dc08080fb011e3c640a58f8702ea1d1c3a091030ed21cd409c8331067243648ee82250556130cab282cb284a0b9c8dd542588be126427e50c7863242842e5911101de3f8c00c91190886015405890c681df06e407751eb835a3c6488a91e78232)) (q (ReplayFast.packedGroup 6 0x58b62de95030449499632f9264ac5711c431e92d32b9e129a306c4690c1a1fdc40087e310194cae9168501265620eab13c09d019152ae34994aaa69309fc9a45623848a1b5c2eb83670bb60dc436f561f8c5e1aec2d5536f88d24dbc9a8561b82fa48cab09c65904fa0c0431f82eb06be0b02b08d6072bab20a430295d4ac1f09f431f862a8af7061c90186fb0c0a180c344857aa9ff466c91193b8a8471914a7f9423058958360178033032d4c4e2349312ac1302cc1db8f068eef1ddc41a5607a66e4892b02d49f25124eeaa5bc317075652daaedc15f2bb5000e0288002ac0715fca0253118d824c428e6c6af2399447e283911eabcf0954adf55e5887a5792adec2512b7956b602a95aca90f0584a4352ef8dd64bba1fac05b07e946a623491a88d871b0caf35447889e511ab00c1592b6d034607f80d0a95f48d4a575541888255021bec6c906f91c660ac8718ab471844ad1547782b251daa5fc64f297d51be138946ea85f113ca17402b88b200aa887c381221d0d4e07f8352ab87040cae155d188925742ae2c15d2b8957de0e881f8ab23092cac8555782ce555aa8cc0452a3151ce0af9472a87303e4a1c548384a2520a98dc6cb263503be13580eea8ff115ca3f544f84d6513aafac1732be150660a29418880f11cc203557f8c2255faad8c1d52b6120e63258838a86303e4a1853fd84ce4ff2a09c0ff2825503e085940e90431b3c410481782ae205a409c6cf10251fee02387faaaa303f417d877baaa21dea503c9eb140d005e0868016ab9f026cae755a9822256a2ab2c10d2ac94d9e3619366a667114499944b788a612da8ffc45123fd47b602491ecabd7197c07582f2a38f0c948e355e784464d9c24d94fea7630c049d855d9900220d437855d5a37a0e3a208c5f10821571e0c28576ab5f45e41ca55a7a36a4892abdc5f70bfa50a2a68c31f070253420cdc26d033555e61338224aa8f046406545bb8d8216ea077c45d2c61005e04d942d0cbe03b2001c0172b5a000c07754cf80a2057438a539d844a4e74113421384a2169c0fd8212a937004c06d548b85120b9c979547f8b9e10d2a3cc113098251b60ea9302a8cf195c33e861509a9514632f84d2a89f16d4114544784ba51160b48714a87718fc33e542f82d21b6c2b4542580861ea438a800d07fd508608b8404a7ff044498f4725a88a1c929f4c119092e50fa9bac1bd1d814d66307861f058100ae0258119092a023c0158416a57b044c078406d823201b294ec0ab015218aa8f5c6c1025d46ee08c91baa38f0c8c01c519d8982044c27e51398cae11c431e862aa23f518c295852926ea154a889c6eb26b1444631e847125a60b74088918e8907119c241510f863e533a886c453086943ee393873f01b2003c0a542f1810e519a174c2f10c3e0ba2863c27d05fe54541624f879086480a1a1c34309412fdea6989f88fb31b642a94763876628ea3a4c8310ff216b22f4c38123e9172e1f4867c89af0454202c09d23950df635a94f4868719148e584a2863319542ea42c9824a55e209dc157289d04be31d85b880df1b6c19c8c0880db12540634019a04a0064044808d00da14cc037815d025d01be0368019011a14cc044806f025f15bc88940b182665142037c06d0a66014400c808d00de048c01a8535221e445c21982c92b6612f47c39111089602c4832812b1fc600fc40487450296006404480850372583c0fc90a0819f024c09d40b180da445c29a910f006a00640468533086656cc7c384ad0592048c0e3942f282101b605890a100da033c881406d825e444c0ae8123029e1d1c3c7812f22260574036806f06fa1b6c33a9118846f19048ce412f86323e1c097910302b602c4850806d00320224042806f024600d47188e3303f206e40a687470e8a1da43c791172bce443c8858377066257c42a286752232110c11b90fb04be43641b6833901f23f8c78c851f227108de16b8236863302c48508019011202142e581f882a704b416c413b81f202da097c0b12142033e8e3801904c643ec13490d903f609c488c806d011a01bc01a80cf0e8e1da411a947f27d216fc88795471f0d033e091814f02a6055c0e48fe302564192036d111019e057488981571fc6056c88180b1214201b4097812b20ca048c0a981c9238d04be00c8271223209a486c8085005a1d043a6851d221a169cb088404819f014400c808500de048c0168035019e3f8c095812d025e419409d84d706320d0c0a687450e7e1074a3d911f22190d0e00c8085005a06e40e396128633135c01a80cf1fc604b4097813b025641940288019010a01bc091802d1c6238cc2568319221a0d0c0a687450e7e1cb440495ad28f6575c020910f1e32472c0628f8721b2132c262849d0b5f0aac3154343895a04ac8328051003202140378123005a0d0c88795ad01dd0c6626b805100de048c20e80ee819f00fc028801900de048c18c84d7019e20243a0844d0e6a446413582710b5d135e07f8f87020a3c6405890a109ae172e0e991168b5f440c86c83390279135e7188e3329310c663a280cf8246053a058c05100de048c01a815901624194099813102563f8c01f80cf2222042409d930681df1d140a740cf816241940958fe302b2048c01680ef23d656bcaa140b1819e3e1c26b9111063202c408085af1e3116ce0fd82308b5f) (q (ReplayFast.packedGroup 6 0xc142bf81df2ef2109436c977d25a630d432384db09ee12dc04787bb02e60bbc339850e860b5df4637864f188203ac2bf92d3186a191c182946709b61eec11d97288f7705e430185f704fa2d4c62a8a3f016615dc3dd9752aefb31bc3278c412ef703ac2bf81e0a8cf0c1407584d528ce18a41329728aef315fca6684d108be05cc27b808eaeef133c26980eb0b0936861258da0a8cb1d0c3b69464aeeb024c06b5773856a5082954c2af2a193b0622d804b00ae04440cd4719838203ec38c92a91d814cf698d85dd26795dc60b591d8aedf11c427884a0aedb00b4bb5c08302915da633295dcaecf157495157658c7a4f6c35691ad2d555c568cd83b9041e5c544175361850e4d82bb1c50124fd5d86b0f8d9d26a15d7e0c29274aebb0614a8b575b824a5632bacc4690fed15ee1e6857aadbf18ccb6f56ab8dd65aaa200c449080111ee0d6847a81a3026406856a78c765a9ab87c3c52e1d5d5e368971ea49f1b3c92756a38c7a5a8ab48c6232d214f1e31993c6a91b014ca4653218d764c82baac2ff2e615d4e2348484aea317ac97f574fad5e04440ef52cfa59e434227ec45f09f95d36ae791cf2d4518263f087e7102a20043048394ae9713c426746c3878a1b0aba4c59d0caa19f4aee830d2a155d1e9208708ae8b1fb42c55743870e47c2a1ac12528695d0613d838eae471b54b91573f9b3a1bb2b9ec5db2c3d5cee1f78416a78b464492093c4aa231b04a8857398e6e04eab99c65709a546068c093c8ac93193cb2454c7a98e0bdab53c6552d4d536e33e84a10bb6536aa80c4db0b154ce636092ff082a176c99c8526a747195c9d152bf82ba4afaa72c6c50a4e14ac2079732a78b4f142bc51c78afe5392361c6c304464d9c141950107ca471ab9bc3f90ab2149ab9ac45b0a5d5ac6b58971eae67051c047573184fa0b02b94c65f2e511f7e26e87deae4f03ac17f865f275d1f7eb9391b28af71f7c8c9857aae5f09f432c830105d5210e40088430f2e1de428092252e5b180c2bc572b8aa21b548ff572981d60bb2b93c1a30b1d5c960c296448c0f061430357238862155ab90c6570c7a13c41ef867cae3f193c91242b3875a2e72152c2a5056618aa214c5ed0daa195421485d4a38f471c985571daaf6581a9b3c22326ce126c15f571b830a2c2ab8cd22326a15c5e3c8838ea89f09fca2757158f060cf22ecd6390bb14f9e0ea93e6ae2710ac1fb571180ae075ab87c2ff29515c360198194a73720bc414881524be4e6ab85c799072d52a613e94a8ac93119cb2457098ca246d640291b524595c1e94e819cad871b9c37b883d2d8620eab43c6d72d0d5c1604e9616ae070c5c1a05701a5da154aa14c3cb0ca209eca1456ffa53a0652b7ec8150fc215ca932d2652df718a417756f9a3da0d92b7bc0cd05e55bd618f838106cd5bce14482f28fcb194c23387e4acf711acb3d56f1860e0ba2953d2a702a14846908883caddf187c16256ed8c6e5bae328837c8b6f18ec2db56e98c6e0df2b73c30d07d55b9632786f6adc7177441056e18c7e0b12b68c30d0c7e49f413e96d0acc7165cb3156df8bba4f1a927c649249d20ae1d982790c6e20aab08c3172af65844a4f56dd87964f8ab6dd1892a0e091ab6cc38306d14bae97586f0adaf0c5cb6ac27b072920661d78818ada709f417f948ea8670ca4a1956d1a85a0b12b67c55708aa4ba2b66c049008e0d72b65c0c92c4e0a3491756c98bd64f22b63c0eb05d15b1613e863f060258c2b61c81524824e6ab60c65709e219f2b5fd35510095af639380dcad771b5c3ff56b989e25a3cb2856b784be091ab5aca832d674d4453e56b1a36a49fab57c1df03b65ab605180f0abb30164375863d0cb24a04143823f03225a449334819abb22062b55c65924d1583e32c960eaccf173c2a9450f8aa2153c35386ab0a1e143402d9666ad530e74315562b89e258aab53c5eb0cf9599eb33862aaca318f42789650ad4b3e6481981c121715a8e27896a188e21292b4fd29d2cb13b8e0d98ee2ad3b043c8c7569b8bb64f22b4cc5970c9611ac3fb56978bd6175ab4ac5db0cf95a4e3c28834ad231a7c193922f03264ab40c89230a5df1b64977568fab9e134ab46d5dd01915a2e04285f4ad133ccc14a90ecad0f196c2ea56858c821292200c5a708015a0e95b80cead03113438a567f834e3c02b3ec32127b559ee32987f6acf3176c2eb56778c520b0a3b7c2310ede1d12b3ac08d048d59ce0bc9280ace307f4123566f8ab21b82b36d2a903dd59ae32085b6acd3319c9c78beaaccf0a241428038accb165c32587f6acc7192c3f256618af2182c1c9565f813a0672b2ec24506cd596e85781ad1fe95966058819cacaf1e043a35655834241c2303c5790c0e2052120c2730fed081e1428241040d594e0bd818714f1594623884a6ac9f1b543ff564d816618e4150564b9fee3ccc0d690b2ac9318e43fb447b836642ca1f8c3f108f51276140832107860e92247c48f093a18aab23d0712156068c7934ed7835e06c476b564588d215e2b21d5dd01895906185809d058d58fe08b80caac7b3e5c85981c1205948ee018923aac77429c7f281a120d158e602d842f007158de1318246ac6b0464202563385d60ba432f9302a64b187c31186292649523e122948ea7ab1b5c9ea5631858a57cc9d7562f80ae077a91bd237048d) (ReplayFast.packedGroup 6 0x15fc4cb57a782f24f244cbc6c10ca2265c31b97a6932f1b944b58997136a11aca8b94610fc55e9e14d837d13252826970921704c648d450457a5a42e0c9c9ed83a107b201ec00e977f23495e8e14691a581e2075a412d43323491f0641287c110715e862809352ae8b5d14bcfd24124e24a5c34193008ffb195c02d805708e21ff2a5fc3db06c9119e23394beaf3b193ca56569387764e14b49834091570124455579b80b6155abccc6d906521ac2bcbc0c5019618fcaee577f8afe076a1b1c05b06c55c4e23884092e253ff689d8f3903663ff2b7bc2592a7d5b9692f9232a93708bcb7b54278dce52f4346967aa78b0efc9df917f233204aca1e5389a3fe153a9b1c0710e2a1e9c395949b083d49961d982790796412e32888369a271de4baf4d11a4be1a3493f4d0d8c6e0ef43774d07845e0d92677d2412a2d32e61dd927699231af497c484381da4c7c9c443978a02210c9e28397107618149124c61a4a21c2c4104c4b88a610da60dc3170d7a5c5a5ebc6d124491b4e1da879510625e44bbf43998da60e62120c2411a212df61d6818526c50a5e2ca862f052e462a3c8c79107292c6e13d9264950316742cd85f484832a041208c611a26312c31a8c910c5e341c31b8b7d233e306c1d796e50ef234345eb8cef0af60614a8b8b1b2e4e32e2686c24118c20ebc18b8c4b0c5e341c31a8c911a2650a436797511a19312e1208c612096344c1208c6118960f2c5eb94271a1a535c3795427ada65a5c36b85d7048a2df468385db2dea462c60d88310ff24f1a625cd13284e1924686865117ae5a5c68386bb1895509e689824118c220dc13d827917ae2df4bcb882922ee4944b698d0c906f20dcbcc8685284d5e66912867f106d5e5e540824129463182bcac3b30c6e09e43cb8833030a1bbc3428394af2718c435d86eeaf231a1437756e590821e5c1208c611a263444b728bd707964f8c345904b2e815b96bc88b7d1a2621041208c612da634343679251079a2c6cb9396e519715e4668888330482318431b83b30de55e3e1358226ae5b0cb4145924aa66f577406152ef864e1b141c083bf06ad33562398c4098974cdc48792030df64a1c65c86510da234345eb891319a926a612295ea934f45dc92f85012e5a48b21ccc64b073109061208c1b064233bc9c38bd7189605e49a386c51352269c9778d132e123352120c2411636344c5408d1129a62df4677919b1052497cb0d424199de344468994d316fa466c414925f106218dc371978f1972193c23595170ae605e43468241245d5e3ea698b7d233620c431686bd2f1e53dc66a578f8db24b84283857f0aae08bcb918419249e3432b8ec6352651575604e8038a6ab4d542bb47998d1e1a241e58799243955eeabd971d2baa1bbabc6c1db0146077abc5c6c50092011c1ad4bab863e2eaa030c7370e0a018409c574b88e25d2a9d5c18727565e263478574af0f4d4410488310ff2587a92dc6cd24b55e1622b8434a8c31654a3053b18c7e4ec2bc1c60f099d5e0604280ecaeff05ec1ca54e78d96539abbec3bf0331596e31484a092c7175c4b14f2dacb63cb2bbcc5dd10255ca61e58ac08fe717743f9565dacba0ddab34c2a302060a7ab2ec5e52b7f0954b0f55a7ab4e163c08381010541569e0858105054153360a5949dab7e1d1aa33c6b30d36588a99fd25f267d518631991e4a82f193c3288ba0a79f1914250538b8ca21bda996c18524654bd63688a6aa54b488c901526587920e4a907c3cb2405412e1da8a8098df480c37d8605282d31b613d967a98d7412c8734c5f850e523a62ac69b0d265972625c3bf0741310631e96aa986b1964183867c97d711343894bab87020b62402d5a710092d4e12c8dc0847308e462a4add86ea28fa497c30d2dc108e611c8add18de31ac3648c6d0d6a460c4974a3fa61a096412d86de926b18d4344867f25ea4a5a499d227279e1bec3bc8689252d24c63f892332716480c3bc867f0bee4cb20cfc0a3033d24beb0d8a3e8473317c11c8c4b125e1574635492f98da317c637823918961b440dc8933125e24c42c5858d021224d440d882926a231ac35a93970dba1b843788b530bb6113412e81652cd20eec92b493598de08e462586d124be45dc37b86030e123152498d3450d6a31aa403c38506d116e623583058c9e4caa11ccc6d18d631bc18286c90dee20ec9388239186a1ad437686370c5e2d4c633919f17d64e1451f423998de08e49248c5489a31b042dc4239988231bc36c857f060a24c449a8239241e155421586af06560ca401c855101d2077c0f18c5f0ab2201a11ccc6f0db215fc1828931126a1344131823905b21abc19585510aae1564215803901d2077c0f18c5f100f31ac3ddc6c92939134649a893102361b642bf8247005e00cc19495cd0db20da449a89310afe109426881df01c60e1404744d18db20da42bf8171011e043c0ce81e082371b642bf865f01d607840ef811b0f7608fc11d84d1280a53342a880a9084a1abc177880706d113460b9808f08aa117c26847bb8afe483c2aa95eb08560a24a19411b81d6197c08e811b24c9143ea30851509550c161828bab0ca231ba182d77d060a11e6017803303390c161828c6f0c9e3104075857f0c8e24c449a86d903be5de4212850f09aa18a423c82ef254a5012287cc6f0c9e310449a893101d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3834067824b0e2a1d6439580d9038a39ca06cc0d909ba07ba1ebc3d70b42166c9fe8e0d23be38840a7875f0e6a397419d95910522542c04e8dcd024e06a409c815f2fd70f8c6f755b1829e1d7c8ef8e212aee1cd402b97ed1c1a0f8c6f7815f2b62011404d923102465fac72e833b035e04e2ad8d1df1c42053c3af95772fda38346a095b12fe70f5c72e57ed84da053c2cd85a12a42089c9fe834906620a446a08e5d03665124b80c1571b5956c614e9590aaef39fc2cd85a1021603fc0828e371ada3504bf593fd2fda397470682912b21477ea2c8e7f04c648d48ef810b01fe38dc16f8d6ca8b310ecabb51dfa3be36b40ab8e732fde00fc40487452b2a070c1f38deea3bf098c91a82cb1ce636b42cd85a123be1d1c3a287710e5a516471b82df1ada0734bba80dd1a8212b425793fd1cfa3834b8082571d11516613192350596166c2d082531c1a089c14882f8a3bf39cc6d68263246a186431197f32b2a38dc17781c30392094c12d8e851bde37347068e89021e56c40248e7d23be5164740414f8c32188c3a083f504c65fcc91a8dad1ce656540a782ef038607247428def1b9a043cafb57f58b3a167c21d957718523a242218e7d086a12f47424c2984e230a2abbc59b0b3a578cabb43f58d3e1ab41b7414f82ae04940a785330d3e1ab4352859d0d2e022c0ba83f51d02516473e57f384da48d416f8e731b5a35b40e69594afe3014c1288710afdf01446d643598d5a1a5c15783592b094aee21d92bb2aed5fb604d950aafd7026c06152b9855e4ae472e8291036202d2bf4c6190c460bbcbc257e781f6041c6b257e384ca30a2a7dd7e3037606f46aa52918c421844a7d84a5069e030a68dcd1b00b2186431192911a371ab468d57e5af162482bf1cd9f038e3572bf0c0470b42167c051812b00715f7ebee8c2f17e20ed451857ddafba0eec1d68c74afbb2a641d78a44afb736946de85c11b5d5f4ebe98df0afb312b48ff479f8f3e113c2268e968f3f1e7c75357d78886110475355318b36167ca9857d59d3e170471257d39bc217046ff47498c5e1aec3a49350afa311242278e80ab1339f42d38e0e9a375edc9ed430f8c22188cac48619011e0c3ca1d8d1b05815516aa28dfeaf6f06440c99230af675ecc5c88a03076a2d5abd9d7b318ea0ef452257b387660ec454c573f822e0d3c8e5557d88c64aea849d0932aa706b40d18d7ea57709bc54052b98b361684b48521f9bc60a4c6f4402baa5600ac13886230b3616741c085f51852548423183db243e466495c92bb2a420f6c703921f0b360f9c6f4957d1a16307c1078b80a57354ac1c08c2f2a42188c2cd921f23325eda015d52b00564ae4aa9838107b65f447385553aa5600ac311955307020f6c73891992575554ea9586230c220e0418683db2a420b0295cd52b07b654ac01586230d5a166c73897b32a42386495c9553074a487c95d973f185d4aeebe992baa43f188c308921eafa70ee41d98bf0a57300aca9595211c3239c431186111aa20b1c14e8b911696466495c57d1aa424fec61757cd8b36167413897ccaf9f53e420b57cd88ba17d298ed2c911954c6e98e931aaf9734c46f182951bbd5f26113834905895f1e1328246af8b4f1c3d6c7ad105e466a849d0931b015f0e2318a80af83098491a57bf810e021454057b7af6e31d2bdece071c620a5469d57bb9c7e385414a8d4aaa5b095412c8e0290170c1c40552c5aa5a2a0268dc0490c461844162821d0232023a24ac495082d31a670085a71c41308e186822697171a7c3568311060e48d41b3402b805654aa4e1c9c30bba2722015d7bb07ca00ac30886230b3616742d0838307020f6c1148c2305822e2c1dc92c497172e3c2ee8b8a80570f94bdd859d0b36346c68f86cb0d6a176c30886190cfa0dc435586230b421a5c1c18381070a0f6c1148c2323320b046348b89075e0c5c8cd8e071c6220bc14a87830fd234ec19f86e1005604dc2ac852caf77166c690859d1a4a17746935545aa8a377abdcd57d1bd15edeb9f8b910756381ab9fcd21041e2e42a43c339290d16a6b9f85a8af6b0f1411357b3870254aabd8c10d011d5eae18b83af06795e161329234ae0316742cf9784855f166c2d082af2d23099c11356399c2a169c741547388b614aa9f9c00f28e54b8619b833921d949762cd97b0985311845404c23985a308c2ee8c28a42f2a5c54685dd1525202e32c880a84874974193921704860f6c1d04243a3025a4497097ab04861b6419392ad25da4fcc90b81912e0258e401c851b07ee18a41ed9198af63141c36093f2af5f154c20c924eaf5b141c2a9528d88be4a32bd5d21725c2098c1ed96daa49f4a1c385924eaf53425c85382951e015c0636c82432c725c02bd3c037048610d2bd2d19b1b3a5b7a3f8c7f1250d46060109189132f0f6c90b402180424b8490b826306e2091ca698bab132e233447188f511d622b447786c90d7218dc8cd9247105e235c3f49180932f2eaca6997a502f2265c45e88cb116223143649393118d265e5d5921725c2098c03e807b0102265c504969b91020edc48c4a0987720ef442b4997a5c2485c4cb8a090042098c12389cb175624848cd88310ff218dc4ce827500fa01ec04086c11376509c107961f2d3625ca4cbd21700424b8413182472f4a05e436c8a090d321b04bd392790aae) (ReplayFast.packedGroup 6 0x11f406d87290e3e02dc33a908eabe314746a355d59d0a07e2847c59b0b3e117420b86190c42188c2698d45093621847428a0b211e572aaaac2cb2f0a555471282cf0cee38eaaaac6792aaa0b2cbc28e1b05a2387aaaac2cf05ae19e471a544588825112a39c59b0b3e37cc22c9531092a105c698847d007a024c07c80b70e421c7439380db059651ccbc28de1059e19e46f154738e6e37fca0f8df50a3a50de6c0813b1b3d507e221804f0d561a5c2ac94470a56379cab58ddf04ae533c6cf4e4b8832177c06686190c42136c2698e4b0b362964a0f85db0b52297aa0fc59d14b6166c52c8dff2583177452e4e4b8c42106430c80cd09b6134c07f80d91c96507c75492c10b023aa2960c69f0d5614cca1b81b903a2154c28e92c0a86f3a146f6541f8a2a148c71b84db0b95392e06c85df0c42106430c80cd09b6134ca0f94370a2a392c34f86ab0a9a547452954378b361884308859f094e3a1420b80872bee3aa2a0fc0d90832188430c80cd09b6134c430804b283e1a7c35586970d5a1a94056541f88321a7c355851d0aa6294c29193999d424dee29a8db4a6ef0ecc37750cd8d56166c2cf869728e6105a847c26505d9177e06c85df2fc236fc9bb8df7092a37cc07f804f0b36167c28a8523093637d471b8d81082e43340b18dff007e06a40438de901960a4415c82b51bc6423c93653779a62424c99ec5231bed36266c481a9034e34ea6c4cd2b03563622983c535257d172e30c86110b953a1602586ab0b36167c045808900ea020c0b98e85082d4b066ea8d951b6a50448d388169d0b53947424e8982d607e2742c6ab0d2e103c295816b2bda0522740c6970d5614aa24ac59b0b3e116424a45df8bbe3aa406680d90c3218842ce953109aa47fc7408e839d3612bc7484e8181b214542ce91ff0d561a7c2a6951d1d0116a635d85a89d031674653859b194a32a435b85dd195616a631785a89cff166c2cf809d09364ddcb0c4dcdaa6237da2efcdcd01b21aac34b85df2a6214ac6fb8e7d83a239ce08e8e5d82e607e22efc5df1c9707446f7c1990c461ab41f0839e9bdb04540fc45df81b2177c28a8df68bbf37cc07f8dcd1b02033406c86190c421aac2cd859d0b3e1a5c6fa81630bbe12b42698451239e105c29994f91b3e00ac6988125012637b496081cd283d177e6f98df5089637346c0816301fe036434f86ab0b3616748ff8df1095e37bc2a98d9f0a6a32946538e371bfe177c0014e378d56166c2cf869708ba5f3a6f7c59d01b247fc6f88df51b9a36042cd859f1a6206cc6f48df71bde105c23e8df3095e112c6c0816301fe00fc027859b0b3a38dc6e082490be938de6f984af089603fc0278dff1be61864308867d1b820abc12b8dde9bdf103c2be4dcd81b2148c6e68df702d647640e893c5033137362918ea89b5b05ac0e892d09b1b50dc05a4d6d8d3e1aac02d855294fb015c9cc47c9a7c255520c0c2d12aa104e60b795f081b33a1406c8d8d1d0614642be8e812baa39fcb8097af0272166c2ce8a7d14fe1f2454186b70c5e4cf209cce831d125ebc09c8e8501b2363430c86210c461ab430885190afa3a04aea8e7f089639f42ae85630b1237bc33b816b07c24dec0fc95f71c6e0f9c72e83a503a6373473982ef1b5a042c725838b1ada060416888cf00a209649834e7d81b2363474185191d023a142be95d50c4218442528e890272166c2ce87c91c96578c03c84572a3637340c280d91b1a546c73e47c981b2363474185191d023a142be95d51cfe112c3108611094a11f474486190b3a167c0b486771c6e042c12c84ef0f8e1f2495587710aca0bf429982910b0258a4b474e899d0603646c685191d125ebc74286190c223a0436d8e4b0afa57541f2867caf5f090474280d91b1a3a0c28c857d1d02575473f97018b125f846f755d589f213c4a9c8580a8b31c2c9434e7d9cfa156434f86ab0c461ab46d685530a6a492c6244d418d3e1aac67dc5530b0104e606c8d8d1d0615f428c8e812e025f846f781672baa07ac2c48e7f092e350401e81b1034639746e695df00563a047259459027203646c695771ada013c742869f0d56167433a867b09e23a2471b858119f65f4498682cf2f5d516636d9458abab166c2ce8ceb19da575467857e18d3e1ab49d4570194f2166c539859d14ea57569a8882922ee4a1c01555b1892e551aac8c6ab0d2e149aabbc0572fc11d261048748989716742cf8c4aa5732da40598c7e81b30364a9551df8b42167c02295d487af09840a7c2df246904e612e82591d1219e471b40d981b20f5c09c8e3707ce37bc0af814f25721d648ef94598cea3a2295cc10703da39cc0e28e8528f235b28efc1391c6e096c1f38def020e057cbf7803f2fea1c52706c25b28b504e609c97eb029f0f5c06c81ad1a824fa4741413987ae053c39a859b0b42477c6a093fd2ee6383472e833b07c637bc0af8139024a36b28efd2b923be053cbf68e0d07c637bc0af9449053a5fca95cc1012fd5477e19895211c1a0cecbf943d79b9a477cb8083d7024e053c39a81a902720cc419d95211c19477e6f78dcd029e388639a947081b3053c3af803f28b2477c710957701b238dc1f38def02be39cc1268053059a4c321ebc3d91cb90366bf595b11ada0f5c6a08093029e1d7c8ef8e212aee014ca2c8e7f0e3e00fc0af92b9035a)) (q (ReplayFast.packedGroup 6 0x1864308867d2a16045c184415581b21254220879f01b654dc02586ab0b3616842cf86970116022403a808302aa105ca72852b02864c5c1148ead2a961f267508e150f9236d2220c59b0b3e036422e841708fa036c24a95370b3a3a840b3844123fe473c25685331d3238de22584e7252a1592220ce8f1d42036422e8e3701b61254a9b908f1502110402a816700ee0924135951b1b86010438b93998a6a366a847cea10882015406d816701b2117471b84952a6e423c0d28e690bbe38540208a8104924e6438b508f8882015406d816701b2117424a944515020924135908f1c215116220805501b6059c2cd859f01b2117420b847d0b3a13bc3e392ab0bea03bc2b282490a6a1c540208da2a11f010495a4353837a0d4a70dc24b1c35037e06d859d01b21164a9c91cf267a555ca9e84951a96036424a908f01b603ec2cd859f08b2105c23e804b0c32168406787210e2a09249618e8500b200e4047811f01bd51062ce80d908b254e48e7933d2a7a166c2cf841708fa1aac34b852b092a036c02585a12ad6423c6ba8057022600e48f88091049209b4a0f9437820e040469b541faaae1c4438f80b71a954cf6beb8e8d089e3a52711c05500a6388a960d3991d1d4afe0b392ad82ca3942847c041007a34ca741c04f01b603642ce81bd1d0607bc16587550eb61c9ca0884ad23fe3a1440480411c220d4c7074e85849248d49614e83837a59b49ba4e81821256726e6c03f0082360a6d0cea72b423a5206dd7e101b5172e6de84431b5d053e09492be81b7036c06c8d5d029e19dcbe68dcd01b2036c6ae933d029e11745408de71be636040b0859f0b36117420b80570096188430885a104ca09ac6f08ddf2a3e172c6fa8515094e026c01c8123027a579c39d45cb80a6378c0858d81007e15642258e370b9636820a7cdcd267a37fc6f9844d1b023a04698810519f6053c0b081631bce3b046fa414f829e377c1eb8de103f6014c6ff82570082012c38887351d0651046df4e8387ae378408880570b42167c05180391b3e048ca4643f587ae0fd2740ce852be5053e6fb814f1b9a33ec725c52306b133ee30c86110cf9053e6ff8dcd1be6166c2d082692a4255ac11383310692360467d8df502c63a040a78e39893657ca0a7c03f1bd20a4422686230c2234c4162810503665124bf8814f1bc133ee02b804b0c42166c308859f08b614540ba84172f62129a611c27123e1177e1a895348b97166c2d082912f1e5f2a137c3c1262908c62d0859f00ae026c1184235897e47fa118c0390d561ab40e7813481b703642ef80db0462167406c84ad23fe1a7c35582351d0609bc28e8cfa84df167425691ff1d0609bc2e58c230b0535061cf81989847167425691ff0d561a7c2a945cb8d5a167425691ff1d060744355869f019a012c35286970b964ab405645cb84de38dc2e548af9d3e12bc74a426f8a2a1884308859b0b3e116c20b84a7022a05cc0258c2304dd08d606c82352a62116408e88af184701641fa48af8d561a5c2958173009609be137808e8edb024caa8426f8d3e1ab4b6c423581b214742cd859f08b2105c23e84950b3a12b48ff869f0d56154c11a8721019e16046a7423581b214742ce84ad23fe116424a804b04de3a446a782351d4509be28e859d23fe350211ac0f9007a05ac08e804f019a18643118611088209bca6794451b5255ac8ed8da31b4a07ec11a867904e20bb46d382c3011e0a5416788ae846b36943b697db046909be0b5811d0b361684124808f00b219d49618c232ac108c62ce84ad23fe166c2cf8df1095e37cc22c9531092a105c698847d019e1c8439b94370a3a37d43b68d3101f200f402780cd283e37fc33c97e91bc63784167824d046251140fd8de72ad6377a06dc5df01b2036c1378df11c72166c2cf8451082e367c7258e85893637da725c47d0c42184469884a7019e148c39097391b0138e66f8859d23fe12f46fd426f81b2166c2cf826f08b254c408e8495082e11f471c8d43211e50e271cc59b0b3e116420b8def8b3a36b627891fe84df033406c804b0d3e186431086ab0d5a1a942ce86971c9609bc02d91ff239e36b426a857f10b638dc6f7426f8c42186406684d30b360364725845d0b3a17d406686190c4609bc1328e391c460bb41678a0a9c97033430c86210b3616747258dad09a6296474a4e4b819a18643108e4b09a63a542cd859d14b3296c9608a589c97012c34f86190c421aac35686a50b3616742cf869700b647fc22891cf09aa105c2bf885b29f237be6f780ac9b5b1864310859d23fe13548e7857f0b36167c22884170c22148ca7995d481b7177c06c8e4b28e6036c2e58dad0b36167c22c841708fa50e40dc968e9b5b125402780cd1aa2110c1f48d3701fa096c74284951a5a36b4695955582ae5d6a6d6c4951a5a116420c86190c4214746a395390a6a294c6d684d89d0b03f424a8d2f1a5a071caeb872b0e6e1d0caaa4d3f839634fa06dc41901b603e407e8e85092a19e469b508f83725752742c59b0b3e117420b80cd0c32188474240db8b36167c22e841708fa106406686190c42036c0dc94390cea3a162698d4509363a1443095cb04de09948478e3b059e3892aaac13b025234acae295f081b7106406695550cee036c049908f2d1f54c408e95d481b7033420c86772aaa166c2cf845d082e) (q (ReplayFast.packedGroup 6 0x14d46d445df81b202eca9885230f92159c18580db257e1e7c2f0804f0bbe17942c48d451c7235c22f0c0bb01b2148ca9880db10e23a5c6c98d47021239fc2f087111c42566a438c0bb01b2148ca9880db03c61b6c12085892aba351424d8e7f2be6556cacd8e811093049cac647c98c3218446e683590cf9177e06c80bb0ace0c2c02785df0bcb351c71c8d728bc302ec06d80d90e2201c439a87cb285e364c6a394711cfe374a2b3c56704b6097412b8e2f1c9638122b3ce5904b209547238e4b1c310c2e18580db0202036405d95310f3e159c2f085232bb636622f0c0db01b206b42918d988acf02ec06d80d90ace17840d685231b0d178618595708acf0c2c06c80bb0ace177c2918d928bbf1b6c12045678616036c0d695708617036c06c80bb2a621e7cab480df2aba0c2c728825d08b351dc6d9430b81b6036405d95312ad2037caae879f0b12393c12e815581b6047ea3b8db081bf036429180bb81b61aac34b81550a5602ec6a581a30362375473495df023e02ec06d80df03d207ac0f386ab0d2e0364295859d007a068c7508ead1ca6375422786db04ba55dc6ba804f0126511c038872b0f9657ec2b384ad23fe4b0206fc0bb0d561a5c29580db01be00f408081a303623a846ea8e6902ce55dcaef8d751ca6013c08f8ead089e1b6c12e9298823f036c05d86ab0d2e036418584590a56068c6ea95771aea024c0d88e692bbe394c080859b0b3e105c23e86792fc6177c71f8e292a5a38541678295298e570a06fc1551a9502ee355869701b20c2c22c852b02aa036c34f86ad0176037c08f8d4b0202178471f826123e20da208fc11f1c7d178606c830b0bca21d406d85e102ce05542ce8d4b007a1f2411a8dad10e2212495b47c981b605542f085e51a9600f443a8167267a388c3e487150e4221c206fc5e50d561a5c185852b004e01d495094412ad6037a438c5e501b617840b3859b0b3e03641858459082e11f40aa859d1a9621c4a9c91ce90eb1aac34b852b258655aca954871807a02dc06780111af6358cade8d6e8f93179406d85e102ce166c2cf80d90616116420b847d0d561a5c29581550096168402b81131a96040443882492586539411440bb8bca036c2f081670b36167c06c830b08b2105c23e86ab0d2e14ac0aa859d020e212c3e48113046a4cf405d8e231a9621c6abb803d0e2a1c1c39080b70122003c00880951b8a51f46cd40bb8bca167406c830b0f9208d499e86ab0d2e116429595771096036c08385e102ce166c2cf841708fa05546a580bb00aa21c443a887b0bba3a5205dc03d0b3602ec38a8291052a1c848f6960b1b851f26355869701b20c2c22c852b0bca212c06d81070bc2059c2cd859f082e11f40aa87c91b5a352c4248e2c9b5b166c2cf8459082e167402a804f1b5a35ba716c03d0b361c5405d872105220a5406791ed1ac1212e12d825304b23864ab58e58909303642ce933d089e47fc25e8eae8f93036c08382f50bca17840b3859b0b3e03641858459082e11f40aa95612ace352c01e87c91c5a358c22796828f93036c0aa830b0b36167c06c8459082e17842f28d4b2ace0bd4ab0810702ce11f46ba803d0b3a033c16787210e3a1c54393933d2fb250c22f0c5e50bc11bf613886fc8bcb19d418545e18d561a5c06c830b08b214ac2cd859f082e11f40aa8d4701b604043e4871f0bc200f475385e5267a389caab97f08f9302dc06780951ae655dc6e945e5861605546a385e1267a3a9c746805501b6040401e859b0b3e036422c841708fa1aac34b852b0bca35ccabb83d71ba638f404a825b283d1796080803d0b3a168406787210e3a1c9c2f2824705965dd40e28e748bcb092413192bf28b5178606c859d23fe12f475145118c32188c2ce85a104c6091c8ed811f26690c2e75080db1d32042406c859b0b3e18440aa8621094e105c228843b219a54dc0b3830b0aca1f5c95587590a2217846a58e8f007a068c0d880551baa39a440495df04ba394a2f0c10903e5144606c859b0b3e184431084a7082e1174756430b81b2166c2cf861102aa1884253841708a20c2a220cd332ad634e2185d37b1d1d055606d80d9092a05540848e9882ab1aac34b81550a550c266ea81a11b29055622080d9092a036c30c862102aa55dca8d805b1ada55b4269847d061235ec6d088af12b10c2602d95570f3e54dc184830b0f721f2c2778e971d1636c429a8564861701342cd830b0bba17844248070861701342cd859d1362212c2f28070861318643cf95370c2219f4aab859b0b424ff43e4415582aa036424a8441061255ac18581490246036caab879f2a6e03647568e831d4238546da93e103761442741c59d1ba6370c6cd804104ae014438b85330a6a473c6e7430b8612036c1a5830b1ab337540d28e6886171844184956b01b21254220879f01b654dc30c867d1ab20c2c0b38ea08617186430880d9092a19f408b826d2ad6036c7418ee925860c2c02b95f3081e47c2185cd610616358a774c3d72b7235526accddd1ba6370c0b3804104ae0c2c6e283d71ab2013c95a430b8082014c95a43098612110406c849501b61864356859b0c22168434b867d27fa0d5c15a963f1d5a11f4aa58e991dd23a82184c44102aa03640a4802d092a012c30c86230b3618442d0867d0612030c9fe950b081e0c2a184c02d004e) (ReplayFast.packedGroup 6 0x433423e84ad03de1f1c2728e9883df184406c80050a2a14748668621094e01ac22d804b0c321aac31186ad03de133c269809b0ade48c42bf81352c6603b20f7c61101b2001428a851d219a1884253804b0c3216748e7885b0a66135404d9231024636d406d80bb02be514a08fc00501b216740f78235023e373a0f7cd6f10b635e208fc59d046a51e474841179bba35eca3c8eae81bf0404a3893dd088101ae30880d9000a145428e90cd0c4201ac33d84a680d7036400285150a3a3654035977301b2001428a80db01be045c6ba8dd51d5251c442d87331d1e1c9c1a9411781b6036424a80df1d02057c03597730b42166c9fe80050a2a38446b88dd1009e3a6c42d86771d1e3a7c12b84430bc1037e035977301b2001428e804b0d561ab402b809b026a48c2035c1170b42166c9fe80d9092a01ac002845b009602ec06f8ec1023e066a0aac0d9000a145474c411f8c42186402d84d300b2013406d8e8102be0364002851d0d2e1ab41ae85150b3a3a3c08f8e111cc235c46d8833b038250d4486841b1205047e06c80050a2a10fc70a8db51c52092caaa40df81b602ec0af80d9000a14742d0859b27fa373403585151c9204fc39c873b0f1e037c08f8e151ca63aa412a885b1d1e015421f8808823f036c05d815f0b42166c9fe80d9000a1474724806b027e1cec3c784951c9e56dc70840df81b2125406d806702120ddc72740bb81b2001428e85151b2901ae06c80050a2a147406d952700d65dcc6ca80d9000a145406d81af1cd101ae06c80050a2a147418480da800b036400297cd28560364002845d04ca2a02002c59b0b3a1684002824900d63a9c08f825b04a238f471393fd03de091a035c0df000a092418580d9017654c43cf80db0c32188c2cd86110b3a16842cf815504ae01ac24d841708a2108c12384e72a42089c9fe83492c61139e6c18e111c16368c7078589024a070c98344238b361684ab093fd258501ae002815504a2037c18580d9017654c406d84231c4a1624035442381be00140aa82570616092412d845900ce108a22cc6230b3618442d08e032f925482211c59d0b42091c16580db07ae07bc6c18d331c16368c6b081c32eea469caca41ef8b36168411382af276101ae03580670492166c2d08d851a6a4b0c6d281ad2a42089c198829128921d5c0f781c31c3d055606f800500d6019c124830b01b202eca9880db0b361684ab48d9902aa5484113833106920a4473881af08463544a2495f88847037c6cc80db01760c2c00280d92a6255a40aa9521069239c40d7859b0b3e126c20b84511b421f520aac06701b603649618e851c320b2c1298e7b1c8e36f40e183d72b2a35ec3a287190e5a3774bba8e7f1aa1047e75382571c25001606c80bb0a4600146c980db2b1e047ca9e80d9017654c474b81090f3e17846e981551cfe351a0aac00501b6036405d95310f3e11646c9411f823e036c06c80bb2a62001474b810906160dc43cf859b0b3a167c8ff8451095a105c291847d0936563c6c984e71a8e108c0d687c710d61c5208fc11f000a351c06c80bb2a621e7c06d80d9017654c429184592ab9047e06d80d9017654c40028e9702121e7c2cd859f0a46126cac7955d082e021c228953d0bc250fcacd400581b202eca9880db0aca036c002858901b202eca98879f02aa54f40b3859b0b3e13b401f87110e3e1cd42b48417010e1784acd811f287e35122b4c0d9017654c406d858908fa126c6a281ad0acf4fcc05b44ed81b6001406c80bb2a62148caae40058616036405d95310f3e0554a9e856701b6059c1b8800508fa148c2b484ed08461c5caac953d02ce0dc421192990e2e55340d68d430a6a34b2276c0bb01b254c43cf8155000a11f429185690bbe54f406d81671cfe57cc276803f0bc21c5c9cc8dce89db363c6bf8d53095e0d4c39887b909d9177ea9e80db02ce0364a9885e51b2200fc38b456981b254c406d8e812be655ca002c0d9017654c406d856501760364a98879f0616159c0aa80052a7a036c0b383710ad2177c21180710f7254c429184ef1b211e8e088946c8bbf0364a988523093636446c784af2be6354a2b4c0bb01b254c43cf81552a7a036c0b3803f00e21ee438b84ef0bc911060d1960a884700fc020803d088234aa002c0db02ce0364a98859b0846177c2f284e70f8e1ee49558569000a148c6c7803f2a7a01c2002c7a328b6001420f85dd1341179606c95311d1614d46d845e1834221222efc0d92a62036c2b2c0f71d0255cc04d96188847059c2b287d30f5e177c08481071d023a2c71d842307ae5f522efc5650fae38dcad68e8a82ab036405d953101b6166c2ce859f23fe11448e784ad082e14cc291847d09360554ab985de82ab02ec06c859b0b3e114420b849b0a4654c406d85892aba05546a245df82ce159471b87cb1a8a364401e81ad10d601c22b3c0db02ce036405d95310b3616742cf8e9f2ad204242b391ff08a2473c25684170a6611f471b45679d2a015406d80d9017654c474f81092ad2059c3cf85231b3200fc2f0430b81b202eca98879f01b6166c2cf92bf0ace0c2c2ef8ea71d3e3544ab481090a46126c6cc8417007e114474a80550bc3368438b45df81b202ec2b3830b01b64afca98879f0b36167c29185df1ca2393c69c8d870b12042424d803f082e114472680550e2e)))) (q (q (ReplayFast.packedGroup 6 0x54ac03780f900d600541eb83e31ab90056a95818b0cf2033c0cd8c4b00d601940348067000a07bc1f18df51bc25f4c6f883ed0a6a10842e687b7002a56ea0f7d52b00d60f8c6cf419b8d3e1aac0cd85528317062c03740cf80de033c0c5c10500d637cc08183e91c75033e037810301f203dc22f81ef0316359408b81730d3e1aaca2e80cf0aad062e0c581ef80de040c035867b1bc5063e00283f92b2101be0378d4300d634c40c78d4f10b6074c69480ff1a8a312c0cdc4532a71063e0378d430b3a167c6a7819b1896063c21c419b80de350c6a7885b00d634c42ce859f232e10d4a9c818f8992351407f8d2882ab5664002406f80d634c46a7806f1a52074c0aa81712a5505560358d3101ee07e2037cd4f02aa34b40358d3101fe03f46a28d37031e066c33c8d511a561ab434b808b02e205cca9c83591a720d6c6a3806f1a65066e0358d3101fa34dc695806501ee57dc1ee8d2f1a76362469f943506620cecac28d32831f03fc6a280fd1a6e19e46a88d4f00d634c46958125000a0fb4032806901ee14d429b8d4702e657dc1ee8d2f1b1234fc04c813b28be1ccc39c874b0f56063c20185a5235105560358d3102aa34a407e8d3703170f8ca95415580d634c407b8d4f02d6033e0e981f880d701a407b8005020203ec03580cf2ae634a433c83d71aa234d408b8d4307da1704696819b1a5e04a40dd815503161084a3595428317045c6a1800507f2188429a8d4f1a8e130422f85192b55055606781011a5a01a4ab980fb1a5201ac1eb8d350cf2354408b8d430b82066c69781bb02aa00141f6805701ee34ac0c585351a8e117c091419ba8f2353a0c5c5c9102d0556002859b0b3a01244d785a71a65033e067806b07ea3a0209fc75f0f120dda067c5a100d6166c9fe80fb000a19e40678d7b1ac2169c09f8155031601646b58d731ade078c002869f0d56166c6aa85530a6a55040e18d531602546c0eb418b81f6033c0aa813f1ade001403586791af616842cd93fd1ac2169c6b185c107ca35cc6bd859b0b3a359c36d8d1682ab03ec067813f1ade001403586791af616842cd93fd1ac2169c02280f70b3a117c0aa8d630b8226c4091415580b2048a09fc0fb019e04f425e8d788247066ca954117897e04f2067c0cf0d2e4fa400283f900ae546c06dc6ab0a5d036600283f92b12170463440cf80ae011404d923100d60f5c33c85a10b364ff402f80f70d5a033c06c80f105960e9c08b813d024600142ce8d9b1b4636946d797db03f60fb4a41823901b61daa09ec59d0b3e443208bc06b019e19e46de40d980ae011404d9231024601ac33c85a10b364ff425684c1097e036206dc0050086166c2ce81fb0b4e1c0c0c58cf481b31ab403583d700be001402186230b3616747158e171bb23a4475781fb07da169c2e095d119ea1ec4381924b0316319a067c0cf037206eca1684c11bb1033e035809b00ae011491883d701ee033c07884ad098212fc715812300ca052c03587450f6a3a4400295d10cf23aba067c5a100d6166c9fe809b00ae011491883d700ce0b2c06c8747019e1da46e285b31b85036609180650295033e03582cb0136030c1eb85a10b364ff403387470f021da406c80cf1c1616cc70f40d99c3a16cc70340cf87160f4205dc76f029501ae08381092fce50dc71d809b23ce38fa002c0d901b601ac0029437092a08d2002c0db01b2001428e8515027a549c30890cd0c42129c05d806b019e04fc08f81170e421cdc09d86751b79047e124825b04ba095c22c8e2e819f04f405d80d9000a145428e90cd08fa036c06780df1a9e216c6a140cf81b60364002851d0a2a04f4a9381550e8218448668621094e02ec23e859d023e07bc092813b03821ce4aa187230a66033c8e78d4283df00146dc885b1b5d04fe06d80d9000a147428a813d2a4e055430890cd0c42129c05d815f007e015420c87110886045c3908737027619d42e5411781b6036400285150a3a433423e80bb0c221884253813f01be549c0678675022d04fe33a8d50827b036424a80db0176057c01f806b000a145409e87391d3238fc6da80511d52216c747843f1012096c12c8ead2f9a394a09ec13f01b602ec0af803f00d6036400285151d3238fc6da8051024a04ec754813d03ce216c1988e8f087e07bc40487452b2907be2cd85a10492094c1148e1482ab036400280bb0e6a145409d8db4827f036c05d815f007e01ac06c80050a2a1474866847d02aa1254a1b9527027e0c240f987570eb207bc69b8e0d1a8507ce06d80d9000a147428a8155092a549c03594370176057c0f9430982aa036400285150a3a37bc866413f81b60364002851d0a2a055424a952700d650dc05d815f06160c24afc80db01b2001428e85152a4e01aca1b80bb02be433423e873503de04fc69c8331067254d4699430981b60364002851d0a2a055424a952700d650dc05d815f219a11f4184430b81b60364002851d0a2a055424a952700d650dc05d815f219a11f461483099aa257e40f7c71f0e6a159a0aac6190c2201ac33e823501b602ec0af803f01b2001428a845b0b3616742fa8077010a0224124826503de47fc71181550e2a0c2421f8e988613036400285151d1d055611a80d9000a145428e90cd08fa1f1c0aa84ef087e3a3a11ac06b01b604240838e3a83df036400285150a3a) (ReplayFast.packedGroup 6 0x260c48989bc8a6f0b8c0f384cb048227144a6935110661c34414917724be1aec318899324924be49199745252e24d49d092870b1e25944c1855909fe26f40df91c71141132e26584b71365132e26584b71345132e25b84ca8a531b24023804b0d6a4e0441788290fd2497c36e925b0ab214b427f8507252e25da265c52903ce01fc0408947099617d44da82e30d6a4e0441788290fd245dc92d979d12f6244c4af45298bb6132e02580490b7626cc0f38947136a4e04414917705c64a1c2eb89ae83cf0b8c0228049009608dc96496a309ca132c29489b503ce263a294c5db008a012cb5192c9009208dc17185dd09de0984b3c8961248e2642277c5d7137d13b632794f483cf0b8c4af81e7248d13964e28049046e26cc3178965248e264a265c04500965a8c024823709960984272895d248e2632272c049046e011402596a30996098435a86c909da1b742ac84e5131e491c4af44ed8d6a538440e44e7af3a256a272c049046e098435a804700961bb4bb0882f10521fa48bb925b2f3a255c45c8507041e14b436288fe89971b24023804b135626d4463896b0d6e5e7441f883d0ff21fa49e386dd24b624642ac89870d8a4b6a25fc07d008e012c04084ca85c70b8c3628921097e272a171c9c9096e26e435b931d008a012c17189552d4625cc4ce846b139612fc4438921272e20a492f85772eba05e4b3e893e899714a4a53852e85c7272c25b89b9133a11a44e486b7008e012c25f892105c601841b883a92f264c24417882913161fa492f85070ae614b4344966e897f12dc4dc931d233620c43fc93c70bb6175c4e144b78092012c36084958c7616f221cc29921b9079e96482608047011c025807d010215bc294807b037207e402280490afa11f411b843903ce008c4c989770aba11667e58eff034e4152011c1b9008a011c0f392f11df6008c040817d209a415482c81cd0b063d1425695b320a214d4ae44439808a012c43c886710de218c35a862f29e25a8c42f44238dfe182c9d544038c6a4c4a200c1c720390fd6357852e87b31abc29643d7a09a3de480b43a79f9a59fc82b4353a5ba434a184cecb1f8a068c7db42e392420c7cbf242618c5e18dc45f42338d6a53b2101c09301f23634bba40e58d6e1fca05cc31f07025e2a030c6c5063e5b3202fc103052a084c3b387610f421c8420080130171002e005863d001640f431d805f04064104029902301ca002c31d91ed203e01847708481116e252414a85a7205219b4822420380a6408c072800b0c7647b480f80611dc240f422986730cd65cec814904520720a542d388c081cb18fc0054061801618fc02795cf1ebd017e81c805d88a25cea005c04f1ebe014c811903d1b7636e4005808700ba0b9417380e5046618aa02ec05f009e3d7c0058113022202140438053204640f46dd8db905c65e9c12385d100b9017e0278f5f00160444089808500a6408c81e861f0406091c02ec5cf0cf9002e1a98053204640f46dd804f1ebe36e4184830b05c6098421685cf099612fc33e903500a6408c81e85d3009e3d7c05283e5009a0da4a849433108a0f2c423400980ba00340058009000e017c19d81b300c253221a9d03d009e3d7c6dd805320460c2418582611b720b8c10183a7085a174c1a980a5009a21340479433100d0e9e0299023047a098681e805320460c246dd804f1ebe0c2c6dc82e30406132c25f824704c2099433e4353811a109c123430b81e200c401780a5014e47bcb3a84348613013c7af8053204640f46dd8db905ca0b7c17382e30c56570433e85d7096d08d60c8832f27b508ceae085d725d108c60898453097e56d421a41f3889a4c320c5c1bb02b2553a091c5130a3e1ac2069ca430316291452086c9024628dc0698a350dee07be94386510472244c503418b907649c436093511479048e5218a450d66036ea7b8a3881a72904522864f0d921bdc41d86c124e228f4033d3511485006e19c8ffa802b01ac00a97e11b3d0056a958067002a006c037c4970af9006e037801b000a0fe435586230c221a5c1ec83e3058255ac297406f803605c4033801501ee00141fc86ab0d2e472caa38025005a125c29785270292117cba1406981b60012033c0670036005402280f7000a0fe435586970a5a05cc0fc823107d201ba033c01b002a019c07b8069005a472c0a283e107d218643118611058254d433e406982d61ab42cd85a10d2e01a40a4806f27fa0f741ab406780360054033806907c601beac18d6501fe38ea033d56b0036005407b8623005a0f641f1904e803701ac34f86ad00de01ac0c58dbf0252006c0358015005a479c6fb401b80d636fc00a804501ee166c2d080691aba03f404c8de327fa19e46ef80670036016c62584530246066a033c5a10b364ff400283f90cf255146df806929f65f0494081d715b627840c28b0c803700140358df107da37fc02f806700863784be981fb00361c0c3d3876b2ba2034c119418b802a01ac00283f90b3616742d0818b1be607bc8ef806900b2016c6ae80fd1bc64ff433c95452fa626c20f7c00500d600540c58df327d204ac06dc3f90d2e036a0c5c06b01fe042c6ae83f51bc5033e25e813c80df37cc07f810b1aba378c1eb836e80d301142d0859f14f9005603780cf002a040c07c8d6500d6378c07b815502d607e40e98e42802b)) (q (ReplayFast.packedGroup 6 0x24641fe802108fe098403080b91232271436482971272220403e8047008a012404083e113563c241e788a507ba46042ae856f1fb63c3c0d6909488ff008405c891904ee11fc1fec20f07f911fe010826100c202e448c89c50d920a5c49c807d009202044d590e7079e22941ee91810aba15bc8754061804209dc1d48061004211fa030c061123111fe198969a87fb12dc4da4297862e50a213bc02104ee01140248811118d09de01088c7138a0084022804904ee203c49c42778d920ea4130802128520c5c1e2891884c3008c01088ee80370cd400d41e78796168a01dc3b90c6a165410787ad230e466c418877507fa1fda010c4b70172139c25f82610046008446688ad11ce0ee48cd88310ff24f1c2ed88e324924c2446b88dd279223acb6f88e8804312fc05c84e7007609840f388bf116209dc8c5882922ee008445d9309117900860118021118a4f0c44641e78172139c130863503ce132c1dc82970d9226ca14bc65129e9079e03e807b00fe020450482750ca20984372807d00f601fc040918b052e20c43fc81e7016611fc8c3885683cf462c418877504c209d432886e5052e11a431a82a3041e241a01dc2610c6a00ec27288b303ce24b2272d29f2415079e2ca86510c6a1b9413a81e7105620c447b87f90eea1fdc1dc820f230e0ff623f82a28077098431a80230076211446688ad11ce234428283b92336083c13c8317106220bc3fc87750f061fa48c393c7053e59a4bd5834107fa09740b08a3f240912fe05c8045009212fc1d48810897f139c2728651097e098431a92a50ddd139625f84e504c1141601186c911d5139601188cd0d7a18fc31a80450092203c18692cb11a20b0c18b82732e2d12fe31f82610c6a008c0228049097e0f2c46683af293e0c3441482c324be46f41398853101a238a25fc023008a012425f880f11a112fe25b84e50c7e1b9402280490ca216ec18692cb058609cc14b84691251098601180450092141405c826111aa23e445a8537079612fa29bc4b7128e18bc01188d5008a0124b0284bf901e2492130c04500965a8c25f88b9096e09842d244bf808a012cb5184bf096e13943178583079616ec29b45838046160a2ddc0450092203a272c023008a012447383cb09c912fe25f85f70c5e132c0228023009212dc47392031076464425884e5901e24b225fc04500965a8c25f88ff248e241a25fc6bd09ca538c25f44e58d9213922d2d2471179168e13d904a8a0b02e4282458391ae491c4714563876620da29bc927248e24a2272c04500962534b5184e48a0b14141dc8637004614dc4a696eb11a914de8cd882922ee011402596a309ca5e741dc863700465bac46b45058c6e008c03e807b00fe020446689110ca228241be44e78d6a1af448844cb896e242a25fc023008a012c9f1922511aa193cb5188d689630f2c9dd448384f60f2c1d78c1a87f746f48bb83cd18dd0f764c3893904862292171d19b1b3a461a13bc3bb10a1079e8cd86ef076623da031c4692655008e1718047009601fc04081e70996168c29b86b70046251413b85db0bea4b2445a89512e325e744a083dd272e5d84417820f0fd223e492d86c500c50f7603e80810b7509de0f3802309960b8c2eb894b250e5c644a84063a5b6250a011c5370996008c03185db0bba175c4c84097af3a488c9c0406380c6008c17185370d92132c964809709ce018c01182e30a6e1b2426592c9012e4a1c37d82e3132215941228929079a12fc44b40978d6e20f4b8c87e924b622f44bb85070b49018e4c68023899614dc01186b705c6018c4ae89ab26025e84414897922ee244c94389a480c749244d5402388d2132c31885370b2a0b8c37282cb0076008c1ee85830ac2158c4b5864f09ba5e7441f883b10821ef43e187f724821c348d98483096212cc04b92970aee46c40d1810107f601549ba85050e561ca438287150e3e09dc031458387ba0b8c29b802312d613be8c291a12f390f761ee8023099614dc35b82e30d92168c023804b00fe020427785db0bea160c36e86df0ab20dc42e48c550a59172617186c90d5e588a2c1c2e30a6e1b24265807d008e012c040882310361fe499f93c709fe160c29685bb922615ba277c3dd05c6008c2dd92970ef2210494384ee8b770b8c29b86c9099613fc2eb85bb0b4a4a1c4df45a5907e20f43fc87e90b4916ee29b84cb0bba26fa2d2c6b7008e012c9e386dd0ab214b42c1c6c5123115a618392128acb0c9c9ea43dd85c614dc364801f003a4b241ee877910824a1c37d88c30aca22cc14392811352065a2b2d2c905c60f344468529848a12fe07596f087bb4b244288469252e15dc27f817902fa061444683dd1165008e17184cb0a6e1adc92492f9244e4a1c01184bf2592230c48988ba897f4b2445c402385c65e7c40e85370d92489c9439249004625842eb94670bb614a2011c4cb05c64dbc0bc979f103a14dc35b9227250e4d4c97c8565004612fc2b483b30af6244c44e456985c64a1c2b3c913047112fe0f3828724961a6c2be84be8047008c44a456589964dbc0bc84ff05c6489c94385370d6e4be4364807d008e012c040977b0ade25fca33852c87bb03ac03e80470096020414393db0746484c34d852d07ba15bc2bf81dc8a6f132c0f382e3048225344e286bb26a220a48bb853709ba25944c992f9250e) (q (ReplayFast.packedGroup 6 0x464492081852b8e15d430583c2924b17ec34185729243210438691b0920f0eb414b4903970e2e244818b51120e27ea486d0e7225a0ce47f94907921a2dd2481c903170a1ad45c34903970a2e1c5c48907120524661e68187126124461e5867286470c8c113439384f60f2c1c9490d876a242e99687791066231a2e3c58f0b8e1bca483c83b24822dd448589071551242e5ba86b5048653dc5b545278d62149c1fc80049207240c554824316d653dc5ba4907ac3627ea481d3b9250e2ce42b28b8291ff07ac38948f9844e0d5a47bc32f03220e8247ac26b04e20d6a477c63529764a6a475d33f105123a62f585b685e7091417948e7ae6a14aa471c4bd0b01237614980fd04a60b4417b91c90ef5235e08081a3031509b61368269057d049e093948691ab00f4081880891a3163c0d197528bcb0ebc2f245a582121b8436e85a526ad17fe30185ff2df9233630a861d09225774b0b48bd8da21b2436788bc91974cec45f47a78cfe1a243d348c78de61bc42fb867f24ed231645f86fb24061de49e841f384ba56fa06bc31f06ad02ee12d81f280230934a32872b01ae003c00880ba85e7196ca05842d01d60bcc144885127a9230e2a1858091833cec14e90f487231a3c1c848bf90824f5c42093d91066494448786fb240619fc2fb86510dda348c6728bdb1226330245ecb2504863382306c1850c1922ee28397229173086c91b48b784be59c245ad78d10a122ce11e85ef2d75201e40388188cbb45d4122865d27aa10bc42880e72de5007e31a83bd003e4632458d29b030a56ba456c1f703ea023a452c6390eea1ef405991c091431b9cbac43f788e60fda44ec1490066089244bc80507ed225601e8041008600fc7ee8ec509363f62446c6bd2d25127635e849c91030104021862f110120e619784768e1720e438592f6910f1af498445d3876a174a24ec041007e0ebcb8143c38d1e0e52111c64305020f0c24e8223233e5902440c6bb0b5921ee0bc857690f307240ad879f2bfe475a43ac12903920632438c12b03aa0652437c107031514460ae81631f5d007600e851090d700749464867803a346a431c01d2f6d0d8e00e8362904b0074412485f803a5d9242bc01d29c9214e00e93a28bb300742ec46c3803a1b0a428c01d2865213600e95d890930074a524847803a4d32422c01d2c0520de00e94049057007497640ad803a02b240cc01d2515203e00e91cc88ef007423b480d803a48f2402c01d24a91fce00e92308faf00748ed47d5803a474a01cc01d0071023e00e808e8fa71bac0cc47cb8ca21e623e4cf1d2246120489047b7853249b23dac29905263c323d8c01d0d520cbc196828127451eb61cc870b2ead046e00e811a8f4f4bf42ba479f82b6052a0c5c129031500ee371803a872f1b441cb47998da220123cbc6e718d91e3e35e97148e2f195c38b47058c4e1c123b7c6eb26c11dae35e97aa8ed318dc9bb47678b425e622d9c6510f31139e09384e680130a74004424b849616ca3b0c59f19a9143628697128eb31b149b5474b8d8a444a39dc6c5221d0d5e362835686bb1b141ae400b80a2002a39bc1cf29411cd6181823b05d11cce31e94da8e5b1b1499047298dce4e6a38cc6d126611c5e23896b88e0b185c99246ff8cae444235fc6e52c9119ce35e88188cdb1b9cb3d466b80865792010c3512551004e24094250e4202dc003801300410f7624083dc8c630ef41dc8a308c1b0ed497545e5a4e2464418b949f0bfa0e3a2efc01d082a142c92a923d017e12a22e9c17b16351736442885d270221f22e5c18727821bfa2e4c60f0c2a134a2ddcf012192120485f45a582ce059437045a38d26154a2c1c1c503863d7a2bcc3e706c914de22e84150be9141626684c70c55139e0d4959686b71b141ad44e5803a50cc2aa44cb803a480493344bf863e1b649e5414d8376053225bc14b2cae0f4223fc6eb06425312220c36527660da21eec10108810d061d58279062e083c35f8633106220bc41487f90eea1e0c8de9187053e59a415197ab06820e542248259034e058442440b9830a0e52040c01d0d5246b4934407f806200d40ce407d8226515a03dc15d02b644d2025c645050602fc16140498f2e20043bc88350af217ec37940478cb2011614382ea8047455479c8481229d00860218481088a4c9a00ec0b90039007e3ba88310de5007600e802307820f741d4802100fa01ec03f8081003e272c465888704ea12dc4dd820f008a2554b8e87772319011601088cb04ea272c31b80451339008e0108023096e26e2011c01f07ba00740108023127d011601089cb008a012cb5189732336509c418402384f60c5c01089cb0c5e1afc1d488870dde20a48de8395030a267200fc021004623d200ec0211392008449086b908fe0124010804b003a466430b85bd1372011402488110042232c10788870042232c4e583b90092011401188f504ea18dc025960912aa1bbcb518831133a509c4b9401d8042011402488111196272c1dc8047003e007444384b71372083c0ce905a88ff0f74010807d00f601fc04083fd08fe12dc4dd447f808a012440880211196272c1dc820f0092011478380471faa00841f39091035a221a1fec69b0d260da21eec021124109de0d681a11dc9006e00d913106763fc2130c6e70c19018619d83391e41008601082770172) (ReplayFast.packedGroup 6 0x3c0485590c920ae42fc862816100aa0842457d2d51f7a068c769481f915e35ea184c81f061226a47718fb09b4709dc7d94d9d9dce06b47da4d9b9dae3cdc0d68ffa9a5f0ed45f6408d811a51a2695d0931a62554c69581a11a5d365e09183451acd36560d88ef09b273c040d590569b233b7c0d68fae9b1f289c54183af1475363654a8a41075e28b26c4d01b2172072482b4d8590b6107a6bfc1ad1e790d0e05f80c1068535e61a882c29ae70afc6bc8d72858f184431182c6856f0a9c15b862a9af3184431182c49ae705bc8fc944b024535c630a937e9adf183cb77447b9ade11ec7e64d6fac9606c40d78ed288f711ec7804d65a16e3f440d98f04967343246b2908882af2ce40ab4941834225026b5c1a71df9359e0b7930e9acb06848024d63813a57826b0c1ad1d7d357618f835a9aab07fc1154d5386d2214420483f49a8b1b04a4045afa1b2440c19c8fe285770aec2d74d438c2a59da69fca9f075e2ab244bc897007134e6224844322c134deb10961c928325048fe94709a5b00bcb864c29807e010c01e8ecc840358741008c28934b0d84358862313492d4e5a98d2c8f5701543d54d35887e111481b415782ae3e9c0ad8fc298ab319c62a4b53820e2d4a696cb530216040c77e4d29aa8a5f2c4814d23800a0afc69b8e311c8e250c7014d1b8146135268bc455256133d623884d2934b0bbc91a43d7934a0f5a1fac69b07e9335630b965a8fe704d43f94b83aa1a54441af4b0180a22e0a4d1c10716010f5e1eb89a31ec207348054a7d94fa2c02636c1bb0386421259cc15f167131a60ac92a703d929f60858a7c98cf096c12982591836439262acc1b171130a62d086b098370924a8989c29713095412e90de970f013c5c2c0410b4e1124a944b8380aa014c8104b6b80a22daa5bac617050a09f49ce4b6b809e3d521bdc25d06f5055e0b0815f02ae40524d2c9a3134a07140e18f5296a72d4c08081091e352d4e77a810521452b6e56d8f7701f23bd25a8cb5116a6041407f8eb496a73bf407c8f7a96a3040408480fb1d792ce60b281591f512c6e02b810d011d2c06a09940f1f112b6e08080fb1d6d256e0ad895a95530a2497982ec94fb03f47bd445180b6114404749fb8386495a4a0c15f03d921e68b4858922d9202614a89028f57013c7ad47a5852a25023d0c0fd02063ad23a2d6bd0ea9002e227800b10111cf60ac81671f590dee227837a800f1c7c00380b48e730b341688f488bc304a443c44338c7a5dba092c9fb024a37f220ec3db06d1049655486250c261bac74e85891d4a3aac2be851508fa3a1c2528445024a3a4c1f683ff0f4a1e8439f873d28e2376c0cc81b92b2a36ea006c15f28e2178439c800d0f560ffa092c4551d3a111423e810902be00fc0058dbb024a020c0ba856d1cae10746ed81a103151076375807f080a10cc18684ad16a63912092cdbb024a002c22a805b1d3a04240af86eb15b6376c0cc81b914fa15bc40c81af0a66391473795430e8a0f6c20e82591cad2b6e6dd81a103760b22554ce9d1b2e162475285191d5529f62b785330277205c9f5813a947f05a43354a098d521a741b449fb8d3a1aa49d44211888a08424e5c6110c42129205bc1050e0e1c5439387212bfa137405b49c99e0641640d590b4938b2714882825321c5271612a825921b5270e4e189c504b6093488049c5938643e412891089387093c12e825921fd26fe84e824f215526f619b833b21c126ee24c80c6937304acb8349b5809e12bc21f93628f130974b40475f84aa58043c387890e7e1d7cac9814a93672f9460683cb172926c60ab949d2b29207e18481b1103d26be36a855293574e94a564839a62a1dbca838838935306a40d58ec286133f1c18449a5a01e41340e08f6a9347268c0e581bf03923d524d1c3d7037a06ec7ac4011859e0042200c9a1080206ec7af49a1a0b210047bf499d838e0b22009c44500251f762ae87dd2ec51fde20480388d0318dc13a86e308d6194c34087f70fc620c493f8683272d1a06346868129dd264e91193969323193c31a83b304f245c437986870d7e20c24c7c50126325d8a4c6c3b304f218dcbc8838e92432484bce45cb88d2172a4c5c8670edd261eb67883681031ab4040456384f2158a1a0c8310ff20d049e349838d6a09024bfc63724c925ee283856b0a5921ae02b886a92f30aac4bbc1ff0449053e225814e82c7058c0b381691f8525ce30d862509a5107e310861909a5034625780d1292a107a4b5c0a301520bba4b2c03f2add258602d84571845037e20b847d01bd0b8622684e8854b07f4170805908ba16d48f682a5101a57a24afc58b0b4a1632200c1bd0801257632f977692b705840b28fa692af228441f48b184f622c24aac1f502ed2546bc6819c929b25344ef971b15b125364a68a3b02fa314a4a6c17b030e29c232dc4710cb6134a4a5c05906c9252602c8265011d24fe1e1883b250d1ed63da893e928b06cc0d88fce91833ffc89e8f3b0366230221cd0ef08720a4c14e8f1e887310e478948c19ffe44f487a88c11289251e79a8ff9035a42d24a2c33b13d9250e14e89418b4e240a49fd0e9052a3cba49cc0eb2a2909861d882609263010c020803d1e1524b60c291b486075434116830305d524a60c288ca869f0d3caf6819c924f404c0e08f7084c309e431c82608787)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dce7cf85891ef93c7e78f90ce8f63589ca1f8087013a1ec403f819d02664dca7b5d507137f23dc01c42c9a012434482181c305911d16117924e854b09544df8879054a425a39ed0cf1f461cf40f682d10e893d8e03d8b5103da1d543938f630b1240fc87d8f9e9ec73d04afe8fa29ec30f2c90e426d861a18fc40882c504da09fc11444d980ba13627adca43145e0eac5004f59a1a206bc8044f55953218c45014f53875a310a5f8d7dd17e20ed46174f4f823250fa7a6c24506c93d164bb82ec9dc750247a282991dc63c027a4c6c528993d167a08299280e429243cc87921a53cde87d875486f705a41bd4ecf9d9e06c48674f2faed2542a78fc1af200d3c6e1c083ea9e330f341e78a069c9b18dc7264c238be2308a789c3850706023a59ec3bd16793c3e1d983b914393c2e8ac91550b1242e2784cf091e162b82786c6b527993c2e1e78bae9e130f34b9446f58d921bd436f42b394320acc5d74f05a98254bc33e4effab460274abf4efd89e203c277dc62f29e93bd68c89271131901ee706807b20353bb68a490b30b12451276bced721a13ba627d84f9011d3b8e2c48f3e9dc309fc01c4ed7a2ce16248b547b18f621602767cf412c4e422a766cda92c4e42223d8c63f0f624d72764d24329ed120e31a84829d8f3dfc0e6901c9d2b198c74a4e0f97b60f2c6384b85800a2e143358e0e9d8b188c356886324951356ae780c92a8e028426a4ec3a6be5e72760c113091231040784ebd8f5e12acb4f412189f6048275bcdf90346353275ac57d0a2a5a8a752cfe7035a3c7a6c8cd912035382e75285191c153aae05f87f6801b45448428fff001a455a6b0cd611ef93a9e64a80b317013a9674f8fcf1e06069c82c4ea19d420b341688f629d433dac167905e8e731ce47ef82cf1e993a7e74f8fbf03463b5274fc1ad03423bca74ec4a70cc618aa74dc3cd296e464c9ec4e958cde18aa4ddc11913753a4e0e581cd20213a2e231845f0cf936267458d889d1b3f34164901a838b07140e181c11f31071681981c51eb93a2e74581c30376420a745d011037e40ca743ce3d27ca1362742c43f088a458a26cc65709b13a0e08381011e3d3a0674090a702063c02740c10702023c7273fc45f233939ee0028449087a3a5273cc23b06c939d64008f86916b22d41b445c78c6a13742e34e6f8c9233b2492c6f3124a1bc2730c65901c24eba72bc63503cd394631e96c08f2f462c31787971061393e92192450de11db6168876c9c9b18bc4814e4b88ea03c24d0d0d1208607047d24927847a0d923d7c6130c4a129232dc4310cb510863d784208803100449389a09387573c20281e084af095c12e89c306be435a0a6c129029938e671c8dfc90a321441b44e479b0a0d926cbc3c108091ec635687b08027041400940e58d960392196c69b1b2d06460c8832c880305e42004e458dce5a62710c0ab033921c60518870829b05640a64d85814a388260dcd85183534e62268d38971309645c44ded82d637b239ec15f0e79233631288cc9c7b195cba544cb9296132a1bcd65d06f11cb6365872c8177042c05d46c38d8a1b0a2ecc6d50bb138e673c81bf1bb5015602a804f1f3938deae781d69b4701546d14e3188ea209217bc2d101fa037495982f69837188430c84d49353306c4d44e2d8a8a077a715c69b05b1389ea2a82d89c3b1bac9d347f39efa50e478040178fe6005cac5862705d5371634f869d1b8a472a6a1ce1d1a865e0a6cbc6a90d5a365a712c65f2df65142711c05b007220141f7852e9c430b948f14d7f9afe400a70fc2b923a202141134e1d9a860b0c30f84ce9a8b3514084810722493516854810b2195087e10f8d449c27042407d8fa09c23453484681a521a135ee7088d7b1f9a06947de4d7b9c2206bc6bd4e119fee42cc0d0907a9c1b05940ac902a9c173d0c84681a321a137c673581a51bad0c8609594fd064206726f7d42108f537867fb8fed066a3f726e9c15f1fd90c8e8f98368845b0c8c1164dd1a35e4d2c1d14dcf9ee60b3c8304dcd82264c7a6d8c12b033916f610c85bc95b7318c1d68c1c842b4a3c10a47a18f422b6a6cecd9d034606847644d6b9ad63ee46d890529ad735ac6d881a31d9d35ae6b58fc898cf0d3450945af98ce16ba196c193065a00e26e2c645055a18aa6e1cad1153a0ecc562427784ee411a6dec47128a1319e6338fe1066a3f4a056c6970d5a1aac05647a1820e1e823f9c0572932026c3f9400d888a00326cac1a703523cca53ec6450589268e4d18a7c802303f40084d939b2a364c8594d1b8a3e365a457c07900ea15ba15ac2b52c7d084685590a704b208421d3c8af074d276e4ed89cf0c6e279a4edc9e513be276c11989e688ef5834966819708ee346a6ddd0c9200a06b479f4db9a03607347be4db388e2498a6d7cdb31b5e3b1c0d88fe29b67428477a81b31f8100460ad80109b5f06b40d78f189b2b365479981a320f536560d28d949b3736bc8534d659b3635926d1c051207509de6d1827703463b1a6d8c1a1035a3bb26b0cd611e9d36be78e81ad1fc936b63088621094112a6308862109510c8e19191e88fef20343fb889686470c8c1aa4da9a19245140d88f3e9b4b178488a47f38d5a1aac3f94d7b8352415a633c5af06760cdc86b4c55aa0e00e23d5c0510f5526a662a8c6721ae095c88442119f9a) (ReplayFast.packedGroup 6 0x5a5c122972f190e20bc3f486de990f462c377863712051b7e2eb85db0dbe0dc47a64c19aaf6581c18b864918311cf612084f7190e0f2c39e4c8784821ad41da957b062e367439e81e712fe09ec31a862f0c1a2dcc643919f19d536765cc8c070ca224b460740b98dee20ec8c8883f0c5a1c2c2e28cbb045e57ac67882730171251e5ec86d1105a33c2213c4272d0d123e6ce89468143032c8e582a52912123c31e80a1094135fe6bf90c49b53391c0eb4d8fa9d24f7a27bc6c909ed218e1f581750ade589422f861525ad21361ce88af10c61bac17884050a2a15f475a8581109a122474a484d85e212acb57884d05d536162ff91b49a7f16dc2dd4d1782de345a66ad1af2a1e0e5a0dfc1bf19b2345467993df0a0252e2636d0c92112068c79f4c6baaea37a25b5cea72c4e3cca5a8c5f70de52d3e8da8cf095b75b748c98f6094231ff4ab649479f863bdc0d39048928b3a9485441af835e251a1c9d3e323260e4a0d7c9451e0606bc76a48b5ac5e22d216bc2d105ae43f244bc17307d20f84b1286152a0e5174457845508b6225a00dc01b227d2026404910a8037006c83f49cb9f1e1d8c881401ba262446481890f1003617824d1cf211fd2069c83648e3870e470a12bcb8904ae43941299108837f33cc0c28c64821304240df90ba91bb252c42844e7807e4da4273487996262b5c1d78ac884af096c12b486f800a0fe44e5452784d20d9210fc6970d5a1aac293405d80ba087c22843f792960da442886af07ed018676580611e0d203e4078f992066071c841480f9d263dbc0e48f5c8f631ec429a81c91ebd202663590e710123caa3dbc2590f6d1fce2f985f1011d1ec60e585348ec702640e581808eb31d6407e80f91dc91d667b281031d65187691b835e8c2b185430e867c8e5f07b46e14727aa1a3d12084c1bf021114d67cd9085038e40d222ec45d1291133624b8125291106fe0df84cc89b30c1c9ff44cd98da404a1c3c6170c3e19f20dfc1bf037640d21a1ceef20f20a6483341ed9a7e0eac1dc8ae081f7063c005c38722fe0e1c07d800b229a1c9c26c812b03da1b148cc80a9108e50f49b68f6a83db04ac1cb82812a0e2034266809d03da3aac01c83ef068513668a6853509b11c9e868914d29a6589c7a181b104cd14d61c0875889b3534c1cb44cd8c8a494ca114397872e203c26641c19f3640d40e090ba898357a426c438781f6453400587810f721442133c8dd048107c604e8db081f7002c133838722fe03ecae78d93150a28ec2c2858101d61cbc3b140fb8a2242cc8a4816720f63e5c0de80fb03e21d54393886f28210e1e133800b235e0e1c2c285810372132426087b90f0241ec8a4902d228614d48a243878b0a075c133c7f3070e002c43c8581095a1ec412088dd101e0e0406b950907d60d9413396da91bb2a0c5428a652f4229c243cc5110f6221be2568580901f0e5c1dd83bd1689144628887fb8ff60ef41da8b4e8ff72dfc1d88c62870f0e1c3f9c1d50b090e1e0058386838b07146dc96a4870f16141c387b987025b9a1c3c179070e16023c0cd8f0f022b6a1c3d4d3095a5c9c3d88781070e2f623d8d1492166059c859902d1f2e58f407d8f3703e11e066c783b507762fa23b1c1b9098213248aa908322b240cc8a985358a6a053a3adc06319251cf65e18bd92f422f3a398c3cf1e191cbe1e58a108e573c4c1f546438bb61bd22dec6430b791bf61c0821701ad16ee1c096f901ad1446541876313f1141633883ea870f318c60e8d15062e0f2c1c344f78d9a3362266ca27077227e21cbcb7f15060edc60e438799e20e5c66b42c985620faa152c119054a551a071cf731f45002e00580e3229a45740ed8e111b1242341c5917f13a9038e071800b0b0a075c8bf858107ca19c418683651412361428242a5a6961262071c00b01c63844894908d21a221bc82140e3801616142c083eb03ae038c1528d7b1b2605b405b95f2854b002c2c283eb0b02075c26080e3099a3bb41c28f13070202dcaf98ee3070e50ec2f8826c821341640e4901c81bb04240c540b788661bf4728400b81ba02dc76b81ed229a3d0c01e915d208643448b586750cf605640e181b1020247ec8b791290eb6096c00541ed82560274b1a8f4f033a203c9db40b781ba16040f6965101ba07b409593e705923bb42c084ad0b0a06e40bc84f707ca02dc6d483e516a20c3433b8ecf10f216247b98f0116d642acafe803d288e1caa05bc07b1ec637e48648f010fe6433c7be8b6b2156112c01e80930b7602dc12e82a489ef3c2c776817928120fac77187fb23aa0afc19883871d9a3b3c2c48f7311ba425a1c3c9f5140227dc4ff92fb13e10b2606e858129be47541c384f509ee47c20f6c12b013a06740f6812b2c4e50fc9a7976a83db16140ce95071ed6203c3fb8409073e238c66a40dd81ba45347ac82c922b903762c087b12ca20374186942081bb16043d884f11e163bb423e84ad0b0a07540dc940913463a340f68f1f07623dcc16880dd0e5e1e041e841ed8e7a14447b982d101ba1cc439387b90eaa07b4864844b09d13a364d194091e163bb47bc89a328123ddc78547b18b0212b42c281d503721ec423d8f7b1dda3c2c5a88e8d07ca50247718f779eee1cf2746cf631d193dee2c0867b07d613d427b8f129ef33c7c7bbcf7305a20374397877105f1)) (q (ReplayFast.packedGroup 6 0x41a40d18f1c983342acb2a8fec981f3fb485581ad1e4d2d7e5b7806316bd135632b95cf25a61352603c0b319152fa62cb864d11412f8e35a86bd18112f6613a846b0dce2f64344868d22f65c7a5ecc46b0dce49fcb5887e30d0e47925e1cb4b178630b25e7c3bb077a2d025e1c6b51a192d3e5de8b63169e5bb46544bb78c6e47925ccc64b08361f0c31684b529360e625c0cb69270a4fd45a14b7fa7ea4f7c9e98b5c96e708fc1b74b6b985e0edc5c84b69877a0eec5a14b5b98160edc5b74b4f99560ef45b14b45985a1af46934b37875a0ec45a444678d4214b218cc18519d2327c61786cd0a020c64bee84668f3306141e586510d92241c3cc8c0a935b0f2c0c287ca884f17b421349a78d6a1b724c5c829062e06148de96d48c0f1ad436683170c0e4e124a3c6c9120d24ae13e83012e5e523c117839919f9177e11b93390432177a433d79d108f488c9ef47fb8d924f8a3dccc15120e2f4a303c82924be20bc37186068ec330ac4838bda8bbf19142ef46078a02181a3adc5950f2d1cf61dd83b517c50e461c896608dbf190439e4599a68e211c3a545758dde20a492f81850aee15d4305868f0f21140e2cc850310290e4e0a2813484cf191415d84a4817302e4133420787960e4a05cc0b90dbe081ca8744f780721024b514207840e336427b817919e614045c08d150aea09043bc86b51066343236fc2071a2a13dc5c086370dbe336405c8c1f19e64ca441888290ff2497cbb18cbd0eb61bac0159139051618f460f8b8122fe5c842ed93c70e7a342a3adccf31a2a2e0431b93291052497c28094dc8dbf081c68a86df17020ef464a8cd9017233cc2be875b183e0efc5b5950e8eb70ef444346df81724d3c1038cd90172325467985011a2a0a0460f86df2e391c2e31f8281235e0c341e087b905891b7e414925f249a5912304c2870cb20c1c972885e88071af42014207840e182405c9387269e543c0bc875b0dbe0ef466b8bd90ca21c2a36fc6df16d11d6e3ad87611256335a284c50926d91d869fa892b10525b94663475b96fe2dcc59b865124ed1b7e5bf8b370ca21b7a304c6c904810c163288062840f02e427b83970c1218f43fd820719ae331c31b8e4f194611c44c58bc30ca21d6a103c0b909ee1fec304863d072e251c4338287046a196440583070ec23104972921301020bac073803908ca54341038241134e33c41828cba934f18dcbd08e6f06f9251e05c84f70ff6251c3044983815e5a8a39ec4150e79251e31e83970dd624ac0bc89470fea20a49fa89ad183a2f646788ec50ca24cac2358cbb09e244e414689832b9e58540eb4983ad420fe420a91871a11251e36891770dee19445e78501267d24ae495882927ea2f64b848cf092571b448bb89a7283a1bda3fdcb7f16e62da435f8b448c1313dc05c857d0ff61824143865910160c1c90982eb2b9e1604a8691291e860a5487b4609817213dc3fd857d072e182466b8cc718fe2f0c95c863727ea194413a883111425b2c6a446098ff60e5c3048651179e2e645ec8c91176d1fee5bf8b7316d22d146488b5a8c131b4437b8609107633c493893f48f7315f4ab6970501f51d6e1be82408e7b1b04b164735ac6e0dba396c20925dd1c2e66a8179169e1b7e1de91b516e51afe35e94f68c1349dc3ad44f7a9a602e2233c3170d72114e374860886331404b92421f8c7a4b4cba68e3c837f1a7c10f40b9837e02e46318c4906321fec3c097272e1e090461f8c5d0d6a18bca788c52863306fc05c8c6318ca312436882411b3a114a0dfc4670172318c4958c65063e06fc1d487fb277e1ee4186873b29a209040a381f7043a3174047831904721cb494341bf98c6260c0df44678172318c3c08be90d7a06fe6328ba70ca2318c0df845384724a1c3878c5284c31b4477d41bf98ca31243688c6329ea18d43178c332ea2317205cc1bf19ae114c05c87fb0f025b4c1308240817306fc66b84530172090417982619a1e3454324859719ae0c1c2338d0929a22dfc13c84f701d65b1c117924f19e210641308e2509e2324a27bc5971a2a335c65d92870e1620fc2ed86bf25fe324a233c3070bba1c2c65d96c7045e5164b7142f38dae0914b7a40b9837e335c2298d1504820bcc6878c1d062e196418380b90bb61774684863b0d824bfc097867d1926136c2338cbb01d65c9c39a87268173192436880b885e7307435c8d1519ae1b444d682f319765e74a0086de88a734544d6894707521fec3c093bf0dfa0e04186873b028e1ee410e81f7011e0c6412383648633195436b85ed2876114c18c41bf89ee0ed40df824089ef1cf460383b5048213dc18f8c19181e0ed412084f7063e306435a86ef105245dc9438cd329ee33b260cc6b52d2e0914b11972f103a49c46434c07876a1cf412084f71b3a301c607c5f7181e18d431b85f7076a306463c8b692e4e328c7278cc698f324b463c92ff16e6176cb93870b195d31e65ad972f2e4e08bc63c8cb78836493a60cc62f0bee33444968cea981f334c4968cec980f0ed439e824109ee367460c86b50dde20a465b8317071a301c4d38c0e996f1cf41da824109ee367435a86ef105245dc6d883b504821ad4377882922ee4bdc943830704821ad41da8cb701d6470c1398791030a33b26d8d28719a5306612086b5076a55ec60c83170bfa18346074d9d8d6a) (q (ReplayFast.packedGroup 6 0xc1ca8a88b089ef1bac10380e5060a1ae405c855d0da212b432b85690b6611f423887fd0c7a3b14315828d0516197c35f8501267e206c36e85db1ca25c8479788f709ed1afe4ca899917a6194437b883d10821fa4386895e8cbf1bac23886570ffa3b1431e862b05160a3435c855d0da24e14458882f2a161fa4b5186dd0bb61024b9089be8b671ae42ae86d12d9616cc28097a1267e1dcc3f5881b0b1a162c36e86e103d607a422683730cbe1afc4a789531b811afe64380630c72181432882a111e223b4986465f96762d7a2d9c57d0d7210b463f8bd31e863ccc79c8f410ca20f7c37b8f1d107a0b443f48ebf0dba39fc0ea85db070e48ba216c6b9270a4d14418882f105216342c587750fd245dc0f581e90dba1b8437b844d06e618143288b35176a2384472930d2c990c1621683b7060a0f1c4d980eb088611c418391c309e23944b63828512ba114e36f92788887197c075857d1cd639a418391152a2a5b1cb46950d2d110c1621683b70dd6195c2b4830508e21ff4278863d1d8a18ac1458273060a1b4421684430a024cfc3fa877310524e1436f8d1d278e4b8c2ed82f5070d10b65bb86bf17190c16368842d0886140499f882916fe2f6c1828c9a8887340464a8bd0885b2ddc5ae88ef17190c661da8b3c81cb081c05c80e5185e2f0c6168923123e305c5a586b5105e20cc366855d0c6e1f3c3f4870d0466506c93d86e10b1a110c0ad825d11fd039605c820716c20c6407283c30bb6394417a8307081615742168c070c0e4e145ab8bb1106220a4419863704ea1dd492f870d0f320a82216cb6116f6341462d8b8104f220c43ba92ff25c633e2205cc73062e1e9a072c0b9040e0c6423e802b095a1bac3fe91390ad216cc146828b11ee00e420586cd0aba1ae40729385105e20cc22987e90e1a266c4cf895e81cb00e45ef86df0fee348420c842d1a4a193407244538a0220a4394925f062a4c8ca99440b805644e4139863d16c2349c5c78453270a176c4188e510eea0bd479792e32d46102c68f45b38dd62d8401591392e420a2c2ed84530d72496c411881d0ff249c43788b91278e1b7c69044539a4e2e3c8cd88310ff24f1c36f8d1e86db140418b818508a50c6610380b916c215f42d9855d0f220db418c83c722920bc40658f3316d64bec3038c3a8f2332bc617436d840e5b2c05c8b610b6615742be836d2a0e4524799808d16d6089444390ed0166083c14a8c97222a1b0433b812e86db02e41038b610ad22eecb6583890b6615742be87910f260db45b588870166327c5bf88291066497c3868799992654ca1b6c1b91e720f841ed83df1e4e3a0478e82d1059a0f4c75f8f150f3a39fc264950d1e7e3b7c79e8f11087e0db23c9d6cb0afa0f8470594fd259d1e468ac8f4107c20f7c867912703460b448b5908b03aa3e8a2d9cc9d1a0623bc6934483876e09e418b81850f260e52103c7910cae02e4186972709061ff472885db0f32081c2d989470f721b244968907030a4e4c5e547b9989a33945e4831707964df2103c63f0da21ee4103892f182a2fbc4d68b9c925f1b44bd086b5125e262cb6e8b968f731b444d986b924b6207440d924122ee1bdc30188b10e121ee24d9c6d10ec21af4a7b8c57120e2f42465cc4d09622f223cccec52455120eb93830d0cae02e446587990b66251c24186c9125a0eb448381851796100c5d9492d9746313c3288cb88f3318fc368892d040e262c4d98c150f322e724d9d7a1076a2fd472b8b96840f2fb41038185182524b636886e5125a1ae445887b9179e140432885ff062e2eba496c6d10ec224b435e865129ee2f42465d1af07823bfc4654483989a339464084831791262e3688bef17261ad432886f7125f157441e88410fd21c3449748b18d7215743689385268a20bc2c587e909b65a5492d4791805602e4186972711962fc43c88e510bb60f0c6748c0d18a22f34667898b27090f0e5f883c3185e30b49ef86cd0aba1ad4a7443c397e222c418b87a70d9a157435c86dd103a49c437883c31a091e9e6818d27168a14040c286f10f4e1ca2458cc7318ea1b342ae86b91b1d1e4601588cb17e25c9c4588ce9181a32146288bcd17c618d418b827b0f22061466748b18056232c5f89727061a0c644588c1711de2fea458c0b90632195c9c286bd105e20cc3f4870d11621574497d25b0bb65404a1d48b1993a22c463948cb8cae1bac140922b0e160f0449782f12f2d16ce6028be5172a26cc0c285b31195251e6238bc1128e332a496c6d117ba241c4968bd097bb315c0318c36840f2fb46158b9b076a081a3b0c76118e122c618b83ad1a0622c45ee431998ea349c18c8d04995f305c97d8bfa9947441c86e83391fcd325632891709927068c2c642b385660eec1da8b92992324d493b4b5196a249da643c0b300c62cee3288b3a98ff32240598b7898f32f4c4838c58979f1b443dc8063125a30e25adcbcf16b52cde6328b3717dd31961db83ad07762d523dcc7b918b1301e63a8b91062e09e40c2839522f254ca443c88716952dae6038b7a96c32dac31883bb1695221e5c8888716c1114e229953298c702244a583650646097c0258d5298bb01fc46e4c539bd6372473381a30b1234f424b8e629893191426682c497772f7c5ea88ef177530fe064976d019530cea318368983f00bc36f4c1da14e) (ReplayFast.packedGroup 6 0x45dc1dd80b301a3393cbce8cca816702e40389385105245dc94388310eea1ef41dd8959195231dc65386c90c6a02ec37b8b63169e181430180b3060e4634242820f09b65a9c6524071a70a20a492f8cad00e232140688bcd0c12333c0bc951681a3534c5b88681199d01c69c288330e1a20c43de83bb0c6a1f7c2018cce801b008c05c80710da20034068817f25ee20fc41e883b108218b43f492410e1a5d8c0c18d010d72157492d86e10bb60dc431e8191060e30d426d859103c60fac49583c683231b4497b883b24825d8c63c4183a5ee20f43f4883f0c5a1f0c3de86d103061ae42ae925b09de1b842ed8c3906e2241c5dc85d71932341c1cc41838c9e1b443b08c9b24b24b7c5c680cd24f905fe3688c4319820eb435c836d1965034601180b900e21b4400680d125ee20f441d87e924825d8c0bf8d010d72157492d86e10bb60dc497f8cf70bba542467e417fa5ee20ec92097631a0215742778c8881a302e43688cc112da25a435c855d01a211f46598501267e197a068c96f18f602ec5b296cb016616042be8f4281770f048d793b70e160c3447b819303221abc17884fd112e218a038c00d1a4e008c05c8cc50aba1ae436685811a0a01c4bb1898f09b613743f0925f0832106c64f87e90fd6349431e925b0b1a19542ed81e30cfa45d4ba740718fba3412006c02301721b8c35e83bb001a1b44a7b9345270a20bc41487830fd245dc8de92f7250e1bdc37d86050ca20344105855d24b61b842c6858b0bb60dcc1ba81eb089a0a2c18b849d072a140c0bf81830342223405d80710e221f6c381820d0bcd0a2e11c85d7282d082e4b38cbf177e0c1c45985d7048a5b4c2f682e9078e22b4070872a81a31af49c2882f0fd220c43fc81b9071232c42ae925b0dc216342c585db06e60dd41e881eb089a1e6c3d985e711021c5405dc96311b1003601180b9001a0a2c1dd86bd0dc606e49c28831105e20a441992090f061f3c3f4925f237a1c34bb185810816316c4cd899f07861b342ae86e1062e16342c5837306ea140c0f5844d0f1203443cd8bd501760f54183911c81a31274383873f062e0eec35e865304f619ccb6a817f03060684380879f111a082c29e81fb24da106c06882da8517311466186071969003601180b905160e241dd86bd03724e14417882910661fa492f870d2ec61604681899b133e1b342ae925b0dc24a8c2c6858b0bb60dcc1ba8c8b03c607ac26d878929a64bfc3cd8b7b19f20f4c171915d22b644f41fc851907be2134006428b87761af4661897512e21b342ae93df105e20cc3f4870d0b1a162c2d2930919690a161e58e752e81081e61e93851052497c9968ca081cb1b9432882752431008e072820716b6008c1428b411812301460586c90d6a18dc8b885750ca22f942b48b94850b0394103802316b60ccc17086c9085a13c42138483051624b40758307238636f472896c7050a114a145c0b901ca081c5ad802306660b84364842d084e18f43fe84710cae1bac2b48ec50c5609cc14584431796194437b883f0ff21dd436f8cdd0c66083c169918688871ae436493850c6e486c8b89345106220bc34786510c921fe43ba87e911b6237c5e395a72ea22f149e392e30bc62b743c7442789e23334213917101d60c1c6de86491ca25b1c66485eb24f110b605c8b5b00460ccc17086b90d9210b41e38443128e120c496442d8afa1b942b496cb084e10b46418bcb016611a431c865104ea352490c442da70a18dc8b89393268a20c430286510c921ef43ba8bb3178e234400f964d09b6083c17a96a71789109e6668c9517810b866728ccb130a0b849c28569106220a43878bc90ff2497c9438651246633846488179084e1b5c640832722fe201c27897212d4e176c9e38cda86672db45b38b6f0d924e4c93b81850ca22d342b48b3285c333946658c4d0d7a18dc2ba402396b633a46069385106220cc0118ccf181a4e1441887750d7a2dc431b802b0aea3144375913904e60a2c36f8cdf05c6083c169c3f913060a8a011cccf0f7a33a45b886370afa321405984871a265d4c1fc8c5109b615a4b658023179a3ccc6a483df04ea22841698f1c81cb02e407286d1040e0b84199842d0aba13dc59b8c150a024cfc3f5858d034a46d43288569173913debd08b68885b30ac1de8b4686670b8410380e501721b4419984f7078e10b45f78c15105a24fc5ce8529184d10b62ae86d1095a5e8435a93df085a2d0c4848905268a20bc221858d0b161fa423e85a489ef02e4072820705c20ccc2ae86d1095a15a42168b49122e246c60a8b9d0a02194413a933f0dee1eec031932b236a1dcc3f5883d03d607a42fd81a30b161f3c15182a12836094c21f8dc0885b1b44bd08b43192a2e5a199c6d11856304c182cb510a0223aa170c20701ca02e436886e5060a157435c82e107760edc5bc8501267e1fac40d858d0dc206941998d8485c3081c27b83c701ca0c1435c80b90aba1b442568657085a11f431e82e10b6614041b6933f127624dc32fc7eb1036257a2d9c4f118f203ac1838dbd0a525b1c20c874519f90b8635c855d0da25e849c29345116220bc414858d0b160c1c3f4917703d607a436e86e10dee0b8432887c711c223943c4442d8d721574368857d22920bc40658f33085a31fc1b68c3901662d52216c6570aba1b44bd0842d01d6)))) (q (q (ReplayFast.packedGroup 6 0x18fc2be8e51092e02fc0608c35234908d60068121046a0c241ed80410afa141c12d84931c5614b212dce51001a141c1cc943b081e102432a84350fb108d6020800d0afa141c24d8497017e53e406083870d36137c8278b830aa90106090800d007e08d4184403f824238da000c03f008200047e98fd703023d1a090c12123aa0fac09085230afa096c8ec80750112022c292812b0a3218f4006850707a219d454084a50f5e02ac239882487a318f41cc86630912066c1ba8479078e067469b804a86eb1bacb54425ba3b2020c2718d9703e1048609085170a2a15f431e800d090e096c33086750f5e21bc136c6d904865a7a12dc1210a2a121c614837507b636bc2be96a3001a15ac2b685170c7a11f497f8d65073209b412d866309f6284c3eb83d10d3a1a7c7168547253a3b0495e8b0106320b2c796844900be041c986815902be3eaa02fd09b2122017c77c43d18c7a00341218319085a0f44b4f448786ea0f6c00681210ad615b428b85150a0e15f49f482432cbe009c09884ab0cc209c436c872b06de121c58d80f70182269444a8d5b0f560c646f58d8b1cbe38cc7318e5b1ad238240af844504a6179a255d3e9013a18f47288c350cfa559430d86191c5a59621bac00d0242145c28a857d0c7a141c1f583750cea12ac36c85408bf30bf4936877f087e111469a8743102e40022a0c86f1c3a3af2255ce2707d50dd61f5800d024215b428b85150afa18f4283972106ea0e6424484ab00ae028c95e886b0a820f1c963825f2e5d15067628c4089570e64331863d001a356c71682d914120fdc356929c890b42f49368de51bc63a521ccc63d0c2a12921bad45527d230d433e95650c36186471686b0824315f4006850707320fac09084f909f6124c29686930aa6016c78941218a820e641f581d5001a15f431e8507090a04841ba87d907060e1425587d50cf917be18c842c890b0e641f5857d0c7a003428394f90d261a5434d86c10aa6090c1b7847924f25d2461a9636873315040ea800d0afe15f41ed8955090a04841cc867505c618f428386930a42154c25284570faa17bc97443998afa00342838399092614b4349869b08390e662a0800d090a0f6c0aa857d0c7a141c30a867d094a186c29083988bcf0b449864541801a141c2be85410aa2153c2b486d50a5a103c20a91ff1ca2578c1f545418a8200322f1c3e903b517460ad8faa8b6740942d78fe31362440a106c73d1ea60832156c2ad057a18aa2c8c54f00b620da2b4c6930d3215420c8cf33032241ea2a0c3db084d14f68418503a172068c79c44fda11613de7a081a3219d13be225843f22c9138e8ea83ea89bf0f6c26f44e18a8e150226fc2d90019127680181a1210d121e23c834f01820892242c3db1c4d120e03f84538db222d21e9d62f0db20f4a226c22d0456021401791ca87ab0f5476881a31f750f560d681a11ddd058e0b183d487a75e341e94443807e01047ea442d9a7a37ac0d68d8a86332cdc6328318866742c41999078884f1b641d6440bad42392c25243d582c205947e543d388f220da1e8d5631bd10f0e0a88f56875b500c16c43a39b9237ac0d18d3c873315fc36c824306ca1f64b4f85d123fd0dd61c1838508a21f621b9cdc71bd10db60ad815085c7141c36c87d906460b8c296433383463cc211ac243078d01862d789a320b6018411a801a862b26f47eb83351fd50186030829520b50b8e8ff892708a10b8609e886e85b749acbd183a285a742b40d68f28851714642a842358672240c2d38ff48467541c23c420d8e7a3002105d06d139644b2103d07d1ff2069c79a4191834e3fda0c1c16b261d05fe32c96c48177083c31982a2816709e4374966280e3451c2c490b48047496c119881d0bf65d1a006c023001a01c45fe8c0b181a02ec5f283b5016502ee006802300e22ff460694d318162d6c059c867181101c600680710046300461792f710764904bb18c1480e3003401180b900e202cc05d8ec925ee20f441d87e924e24d446098c110d6a52c492d40bb804602e400680710166248c48f8c2d0d9a1ad42ae817f17e202ec9ef417f985a1ad436686e302fe2f0c37693b70bf2305c18a85010d225d8a0bfc6b50aba1b3448f8923017720bc41987e90e1a496c370858b0b1a113412e84df03d21c4a059c47d180623f448086d117fe1ad42ae93450b1616342d2881d2686206a038c02301720034059817f25ee20fc41d88410f7a49c4386807117f223ec35a88671a1a0ed459f80bb17c105fe5fd8c2d0d6a5d9a059cc0311fa24045f98bff0da24e0435a855d105e4d142c5858d0fd2138c27081e924b61b8412e871280e318d48d993d3036246c2006c023001a01c46558ce919ca5e7441d92410166313cbae8ccc816702e465580b319d23394bce883f0dca193c4c4817f16de333423589ab02f25cb436f885f19ba51845e5417f8c9e46bc666817901a311ac4d540b399d23394bce883f0f861ef4364864f190613bc92c92df0ab22dbc066870b189e241c93e8bca80e3008c0069385106220a43fc9177237a01c405982072f3a4a1c67088cb2da6175c5b685db278e5a5c66d40b3a70a20a492f8c51195a5d74667407181724e144149177077601c405980d1250e25646548ca71d8a1b2437b86510c7a2ef4b558287046a0c1ca48880c816702e403893851052) (ReplayFast.packedGroup 6 0x398a00dc01b0362069476c401b9db606ac8054019801a006c00c807f00ba1b640fa81f707ce0b64191894b06ca1a6c35783290656239cae683991c4622b44a483ef047a097c21a812f2ca203a4260405d822a270c36c81f507ce0b6419183ad12960d9434d86af11ce57341cc87651292318c02e407f8032003412186d900360284b1781db03be5e3403f847907a64754272882b02ea098c2ab845516360cca050c019001a090c36c81db00fe22d2020c5cf2f8d006600c83e10032074c05083e70372006c00686d905b21a6c50486ad03060d4c19483651296090c18c863f24fa010415f40a18032003436c811507ce0b6434d8a090d5a060c1b281d303a2090c00d81b901620c64a86934b014244bc3308b89024216ca058c63f0032003436c811507ce0b6434d8a090d5a060c19483651296074c0a8801b00824d64aee8d532c85010630e825f085222b200cc00d04861b6400d825b03aa11e400c805507b60f1c20e83651412317431f927d0d3602a4020861d05850156271847a8033096c0ea800d04861b6400d965f013a04c462e801927aa54548e1927d02a2189c31186292c6a589c04380b1094230d42d895e28033003412186d904b6027462e83832cbe04c420e807f004e13940f8847903aa15fc00d82470b7e10a432a872b01ee0464b53822900aa0c64b1380190c7a19f4a3f844307863e5c859902d228a43b48a182d102b2094c4da4055801a090c12d84790db2027462e838300fe597c01384e5048e04c420e84290e560464b53822901ee195491a837103e207542bf801b0a6606e4148863f018250ec1608f050bb651fc313805509d602c435983c307a242cc88a902d228a43b40ac82530bf10f461068bf10c9e1bd470783bb1a5d0f0e914913a84b700342bf8243003614cc0dc825b1b260f6c1e396470522018212dc00d03ae1b6400d95f32b9e0434ab2863d0cb2054c11f827d04b60f6c50483a3aa56132a12dd7111af6096c97f96128733141c297436d8a8a359a17bd0a71efa0bdc85c435385b63ff2199c3db07ce11ea16dd12f222a3e5c79982d384b21db20b0c16102ca374a0b0d0ab02c23f3213fc56d12a909b6bd483531205095e3b68f90846b3e2c890912b21b61f245c34231a25e41c40d58f2684171fcc97f42078cc60a920a8d27d2696470a090cf9720f644ec4e2876280c3307412c8e8105fa1dfc3a1836d00bf406c76f81a3202101062ce865504d900fe1698fee803715f401f81f503ee006c02f80610c7a003402081d10242198413289490faa3a2c2a74121807e017c1f381f503ee006c03080412a56074400681210cc60034121863d001a1b64504929d18b9048631e867d073219540a840618c7a13c4b50845d1ca10106006850700be00fc0fb81f5008209944a487d50ad61f62020c63d00be016401f83e703ea010461a8e791dd1010601f83e7001a4bfc02f835f04ae006c1f088110c7a01640fb81f50082198c24984891dd2090c18c806103c203c40168149040d018640481f50a6606e40e986d905b228248dc83230d5a01842d989a30c560484147837701221e1c0c0873f07850106283863d0cfa0e6432a850f0081054628a9388808347fc3ec401b807e0f841f381f7001a006c0e881cf287e101404e93e90c7a49f402f8059008209940a0842680830e1ca1d904f21861954b38401b8afa126c006806f0036141c01f81f703ea01040a8815300b209944a487d50282168c4bd415385d25cbcae74151801a00fc0fa81f707ce01bc00d805f04ca25242f6810b8db2110202fc579007d012e0aa852d0d2a577200dc00d0afa18f461a849b008200fc0fb83e11ba20f9c7158e512aca078497f800d0a0e14cc0dc94f91352230c3d5804b063211341058895003634e42d9812100be03f40858f94824305842e8405f8e0e1c4c39f890d02a2179c7ab404b801a3944ab281e10a0e53e44618545017e0fda020c00d007e0f9c0a99504807f003409085070082148c292803f2e2215f431e804b0cea1ebc43784a508e638c2025c00d008204842be847d2efe075c025803f0a4a146429185b7073213e427d84890336017c1e386eb1d82029474a405f801a066cbbf81d703b65c441f582db262e05b48f88c67063200b409680190fae0924498833307464af42a4823105962c0402f810702ce4c3202fd0af00be42da118c44f088e4502025c57d0c7e00fc0068121008214942918507009619d4437827e8097010400681210a4600fcb51863f0a32141c1cc84fb0912066c0eb82311706012c96392bc8463593cb97823101e2154c052869d1d2900fe2be803f001a048402085190a0e125c24880bf018208d4330971103ae5dfcab2972f04b60ae46e2823724f2154a12dd61318460faa038c071229508d631f8e51186a55940eb4041808219a433a800d0242141c2be82350a2a145c12d8d2b04ff1ebc252847308ea5c44412425b80820484006857d046a38dc231856d018225240eb972f2efe559211ac57d008200340908507046a0c241ed89550db21f641b28a09262249e211ac0410cd21984090800d0afa141c0aa849129f21a4c34a94892bba38dc060960f04fe5c4442291a4808308d4090825b03ae010431f857d1d6a145497f839909120f44b97835f258d0f461cc830907b634ac95e80a514123a5212dc1210082)) (q (ReplayFast.packedGroup 6 0xdb21bbc36b038b06e41d381d507be07141ed8c0e838b358496c8d9b05a2071412c800f03010dd6bbe800086db096417d92af06ed0cbe0b2832e86d7189c00084bf0b0907166cd82590f42071417d877f0e861e7c6c84161878a0002098c8050a55000e35481312e0d000600080030d5a188c0b0839e8007000c1b542f7876e2b42001c0010006003417b86eb2932202cb9683db245e053c042805486d70bdc8bf800086d3150cb99432d8d460cb21a9c2d1096d0bde001800129a658d420296270dd60034a4c8353010a161c2c2865b05ed0d4e1ce8333a272161a001c001000605848bf432f82b605a480c41618002265c006858480c3558c6988de903663602005c73506d1000e00180010dd6002c2be800d000a0fe4025400b80165dc4034400baa4a06fa001c001001a000c005816100c10bde8c491990db2357ca1e4161ac1a48ec96686eb033615f431e929d0b0e00e42388839065e1cdc0b040618002000c005800d2c1a48ec96686eb033615f431e929d00720cbc099839f0c52018426c81618b0e161427896a302c25cca030c3eb0096161c2c28515081e105472880612bc5002e00580030002462417b432387760ef454e42f7801a00041f3950726f201561b29509048d002e001847b23b201d404494fd23aa00040058055060e5424085400387c2000a0b0c5210a91000e000839d07820ea40bc86eb001a000c09591d923aa53f4044960d03364f9c0cb8225012202ac94e863d0afa071419183df1d2a0bdc4e2940902c20604071432396162b9c58e840315950586a7e91d51e1609048af91590db644ca001c00107360e74375800d24760f7c1ed85850b0e12b489c857d1b36303c740816104b20c246dd911f0a6614fc2a18d910a3635fc7428002861312e474a42f78cc219a41ba42e3805e0094016828310a506867508739059a0b440d08f7485b7125ca91423596a608d215fc3bb076a2b1215ec56d02ed0ae604280892a750a2e755857c84ef55f40aa427180ba15f20cdc6570b0d05b636c836a82af141c3ec41218d26119a086c805024102de15f944f058900d629196a0802f0554a444001801a1614000800d002e3974087811d022a150c1f383e907c2161c01a800d03323ad418c880f01630b6c89d40359ade35c42694017801a161c00083e707d200d40069379002e141c030809f0afa4984619409f9ca214dcb514061886226ba00bc00d02d607e40a48073002d0176b5185232ca100d600685870cae00041f48115006a19bc33a819b09e2027c3539642806b04540068ded0b0e465c9bc828b0a0e027c2a984310bea1b04090857d26e1005e01a802d0305000600681990002005c1ed805c802f00040068199002e0f7c02ecd93061215f4291804bad46161a00bc0010a6600340cc80172c8e364c1e382911b12018200bc001001a06641f583c7052215f423e8587095a3ad4b5184f10a462d4c24780b104ee35ac12c844b05fa4e7c2744001801a066400083db0666005a020c02d262e012a00bc00107b60f94283800d0332161c50880171af64c5c0b68033005a04b402080c5019204640bf86d906de0b8cb339636808311c472880b709e210cc138810d0a6e10c4b994017801a141c2be84971ca20174145855312c2109421881212bc5000619183c705720a441ef800d0332161c25680410a8a150c2b6856b002e0af4086811918361eac4b983d71a3627140ab963b1672000417b953f087e127215ec56b0ada195c1ef82bd0cea25240a9958b18365ccc4b984712f2d0af632b82bd05720f7c72884d1018a00c40168f0502920fd420e40178cae15f42488519092e394406084d31292005a020c3c70a0e0104042810d24fa00342c387d90a9610c42204041801a161c1b68675001a161c1458a110a0e154c264842b24fa0d4c062802f00820d921b6c507013d0d4e05f8182866715ac2b68543001a161c32b8a1110320ccc08681191836134c4b984710afa35ec28f836c86672844006808f066635ec28e814908665522199c6570afa124424b849f1ca2134c13595cf2e62562a191c00d0b0e0fac33b8311060e4f24085405d823204340418085010e00340cc85070afa124406097330632152c218805d262217d2171c6571ca250ec2be8c3f1af501762998d5700b90a2e32b869d0d3e152ca4c8cf52f2d027e50886571ca2032c062863f287600bc016809f033612f4429869d0aa509fe28395cd06c61542131c6c929861b820d6cfff035a42ea12dc6d9048611e42c8423da2f25b5a0c1c6d910a1053e140934a82431054360852c81630f5422c40a1a1e6446c14a8f3880ff3ac43b18ed88033141c145400d80fe006400683e907ca02c405040e998aa0672058c2430905028600c85e300ff028403f800d003219c433283e907be0c346c9847b0256090c18c819d1cd639a494e40a180320f9403f80190ce219ec33283e907be0c342be886f014202c407481930bde4a72074c00d0afa15fc0748545118614541fb40e9803201fc1ef86650cf619c4006857d014202c413f8507062615fc074852105c503a6252852d08e61a4c46e40b190de4764095852300ea1ebc25297072a0e2032050c57d00320c4c18383df07d201fc338867b0612148c20581d680ff00641f4800d0afe0064183830d2aca50840eb405d98a637246d58e67029e) (q (ReplayFast.packedGroup 6 0x288417683b30f2e28120b3c3db0d5a1a7c0aa84632589033e7388dff1cb238646cc8ddd00d60eb412a84e6802754ac1f2801280830a746a8401d8d5a166c2d0800100c24ff41ae4013afc2007428c842d07d6004c216801d0c46166c308859d06e255ac1608cfb019e56c4a9e8d2310960dfc1498903008228044ff89fd26364d42020c6230c220b042cd8d2306fe00ac0358257036215f40b38d5108fa2e12015c6230c220b0400283f90b360e6a009d52b0b3a166c015867506d6176c216801d0c461ab4308956b2bc60b0422b839f2a7a0b6c020839906ea5ee41879287107e18b4410822f049a09b4009430f847227f41d98a908027001402180131be638ec3da953e8083166c2ce95e3085a188c0438611003a55ac160800507f2186435591cb0702010216dc381000101ee1ed86110c3219f4002804307f21884311869705220f144d480152a7a12149368e3500f6369a056c86f0af901ee02889fa803b0c3c0aa801d02e61a7c30c86ab0c223a2ca2e83450cfa01ec9688e7d05b602b21a2c6190c461ab42cd86110b3a2a04af188f504d609949bc8e49001a0b04ac0857f145e27b45028a210d022892187c3e1003905d6356859b0b42100c115401d885a0fac0aa842d080a216c73d85590c3218440ba953d1d1619f400e9561068a0dcca908269061d0d1600a86110c3219f426d80050086188c356859b06ba0b0400095b107860d1469183d3261a495c9dc802a885b0f6ca95440b80de19f2202c15508c62a04132859d0b36578ca15424d849a386c701440386e647a21b3c20104be0d9a1fac3f51cd90fde31186110582270a1fac0050b363abc6a789431c2d02b634f86a501590fbe311859b0c220b0cbdd8902815b074c05642cf9c7e38a41678d7487ab001470385a71ce10a4e14982991a650f4e0af81591af903662cd859d00b221dc06c887287a30d4411543c390762104938870d0b165ad21d6c15f0759080600283f90d3e1aac352859b0b421a5cbda8200875b05946c3439b9bbe551490f890287330b1c4fc85112f790d1616380050b360d121a4c00507f21a7c35586a50b361a5c134834904010dfe002859b1a76381c3d28e7086ef01ac6f181031a610dd6acf8d3086e700141fc86110b4209a49ce428f851e54b41298e0484db555c136432f865e4ab46fa436b800a11142238e96869b00141fc812b0a3236b4a8c43459bbe37a469889431bfd0cceaaf869f0c321884355859d0b3e1544b1484cf2a3a50b42008afe84af095c6fa432f82d2059c6f343099bf637640d18d4e851f54b4717426d9bea05746cf42579a8e06c473241a998d655d46df81a91b010936129824d1c01091e6e383731a6206ac6df4235869a0faa0e2c0312c5106866f88df8833747d406b83650dae5ada0c0c199287a47da077c04b000203bc0b1c30d060e04762dd83810c7604720b0c1d509b1047636285bb01ae17a41b286d7117103be0258f1b0001038e1d883bd15c103261c080d6814315841bf409f80f201dc540404b80961a7c04f407b823a15fc25e8e5d0aa5017e18f91f501de0d92025c3e1009601ec02f409f8bd2000203dc0010d3a0d1420e405f80be027c89c8001097e160202fc0a10002012c1a8834b02c20f7c02f857d1bf2375c72089c51cee1d8c0d18d7727ca353202fc57d07be0284000804b06a20d141a5809f02c21b1419889c500f638dc0dc800106623074b23853d00be056c2f090571de2417414a875e80f716142c3819b0a9214fc256830900f6573c2e4968c80f701ec6d18d89183a591c29e8e8118da0324277889b2525032602f8c6d09fa17842c490568143012c00083bf0696027c0508a090c7a04ac0648e210a4607c474a84a4819318f409581f1033a02ac74e40a1800215f41ba81b9009604ac1df887106a20d2c04f816107be02840ce8091138a39dc6bb81811c810286095819d01563a540dc8001175602e42be962700020cc4050940901c63c2c168832e8143000436283310a3a05bc2b78d17092a589421d87ab12621e844e2826d1c1a08d4936871304ae0282025c0c902c2012cae781d7051d03260258161019200041df86c50afa10146b194f917560bc2064c3df013e058402583db051e03240e280008193573cb1380cb0192551c01780f701060214043800107b6470c60c963b06622eac18f80b90ade0d6c0b18f0b044e0db4b53824703410a3e0008381051e0002025c3db0002012c2be809f038b2eac50491390b01012e0e2804a81df1b5cb38835a809700041b5816106661aa42c2857d0b0e0f6c1ef804b1ca20d6c20a80ef23da48e2199c36b013e0ccc2be428f851e47d21b5c001077e06641d3428f8db216120ffc2d106d9027e00083bf02c20dac04f95cf03fe0e640eb41ff82c2027c9a5861f0c4e185cb46836b03fe126c71b8001077e1b14b2f9455283214fc17841ff8c2e187c3138161013e0a94b4693372bba185c31484a1070e0f6c14781ff0b6a387a147cd5d0001027e1ef836b00020efc0b0809f06960e646d4409f87b60dac0b08001077e0ddc6d4861f0c4e185c000857d253a07540018479051e0ba404f8bab0b01027e1c0835b04be47b427896a7013d0dde1cd800106ee0d2c1b583bf02c236a21cdc00106ee0efc1ccc6270c2e187c4dc432f8f420cbc8998257938a095c793432f865e) (ReplayFast.packedGroup 6 0x99a16ec00509990b6e0028f2e856f001415b42a5800a0a92167c0051d290b1e0028ebc858700147a442bb800a346a15cc0052dfd0ad600289ba855f001415d429d800a20e2149c00515510a3e0029706851700144664285800a12fa13bc0050edd09c60028c4082470014091426d800a2092132c00510a5095e002922a84a30014b55424d800a4a72124c005292d091e002960e84570014a454229800a44e210ac0050dfd0846002874a8403001426141bf800a0b720d6c0050ccd06a6002949883270014a42418f800a4eb20c1c005093105d6002918e82cf00148f0415f800a18aa072c63701c90556501919b146105361d4917e827b0ed42ba4139a50227aa093c12705ee2ab2093c00d0645047e2068226822f06e49e2411582fa594c62c409f877a027a074c6370c6a27c206cc56513d5033e78789ef075e27b2065ca37075e288a056c6c90d6a460cb0d409f876a2a7a044c63f04fa0c046bc93b080f72c3c2b28ab880df543c1df819301d101ae36492f480d31b243688b0480c306b479d40539296060a026c6510509010e0bc87b080830c04730402b878a1bf200ecc290421005ebcd89868027004cb6140159aaa0c0a009c6010bfd00466f78d7a801318dc2b1400784aa049a002d7e1000e37dc00486a5000e06fc4578533013e016c73d801500b201340038005008636d47148e8f1d5a056412883ed0b82108438340098012001c002804307f237dc035806902de00447568449002636b4254845f02720464a8d8533011e37541248db500a20564982814c8027001c004806902de00447568df70026117c33d801d000e352c002800900d205bc0088ead089237dc03580430b36168471f811f002e55ac72981650056097c714805324da1edc14883d11cd100ae00380690b3618442d0859f0452089c0a28351109100760358007000a0fe408c8f4f2a4657ccaa3808f1baa12b46ba829104920ae410e81bd28220cc4b1c82151c29005e003800507f258e41f74013800e002403480071d3205bc0088ead1bee00142cd859d002e3aa442d8e8f003a13742408d4b069a57cc009841f14b1007600283ed000e3a64756844900d6186430883ff0cfa1d343d487c50e4213a425684af1aea1e8caf98dd507ba352a00bc0071d323ab400286190c2255c433e80170902352c1a682b51ab1005e120859b0b3a32342ee8c8e8023001c6fb806b000a010c1fc859b0b3a55f4bdf84632f8638fcaf18949049209ac7298e2902ca014c008926d261a005cbdd82cb059e10ccab24011800e001421e84451d1e3a6442d8117134235d40088db4802f001c71480531c7e0014021926d261a0a44bdd93e5059d004e003804b1ab100260c780078012001c1f392a08013001c004809f00b61a7c355859b0b3a5e6c457951d130a25f44c085dd1d5d00260098007004a00248f380168027001c2cd859d110a21f4439887700261ad49a886cb0bba1564a744017800e01d4039807700f2188c356804b048e0e7c1a740139ada027c02d859b0b3a219443e887310ee17746d04009800e027c30c861100261464004804b003a19f2004c05700b6107c04f859b0b3a21f4439887700122182009c007013e01d401380770c3218446b6867d002605540a486ad0b36168418683e511f1004e02b805b083e01d403b8079000a0fe42ce804b25220abc432887710da218442e80d90f8100262ee881e800f001c1f28b8a800f001c00980050012005c0b5802b0a3215f423e83e704e23ba409e82491c8639546a78ea31d22040c51f402b801202b200bc007002e00acab583ea8057005c01580090c461844162801307e9005e0158009000e004c34f86190b3618442d0867d0a320f6c197801706a2080400c822b0112312c8ec8e7b061201ea00bc0070c22186401580130cfa14641ed832f00120ddc002828f002d00ae004802a802f15f4138847d027a19ac74840098c321844037867d000e002408a816b07c237b4009859b0b420fdcbc79535115605141454009800e146403786190c2219f4009955f000e546c34f8333003202e2003c00707d20024311859b0c22005c162804102ea348c1bf82930d5a05d41ae862304ae0e7c18c4041802e00ae33a80ac802f1864308806f0cfa001c08a80090026188c356861107ce47a4a9a82c109aa055400b800d1cb900261f0800780560024030800704ee1ab42cd859d01960d648f48e49058e28a45158a2d13da28bc1ea85dd00825d82065c3e5000d00ae003859b0b424ff400482770d5a0d7400283f90b3a00aca1095b103524aec1f28e49145228ac51688590bba033a015c30d000d00261ef8007800a010c311859b0c22032c0b3824d058a01841bb81750056348c1bf829312060024224811f0b4e34cc6c182fd02be1df4003953e80130a4c70c8d991aa24fec129800902be1c944b242578b36240c2ce89ed13fe27f42ee93fa849b032c30c86110815059e065869f0d5a059c1a4836682cf184430c80cb002619f40378377000a0fe4311859b058634a41ed828f075a15f423e8e510cd60b8474840cb8cea02b42cd859d019609ac2fa846302a9032e0b397bf0026188c30882c12bde13540d480178c461ab4bdf95ef074a184416080cb2b9e0d7400283f90c32164c352859b0b3a1a5c00b846328de2a04724826513da28bc5148a25143a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce07781d8805304bc9178195075204bc1e8802900ea01cc02b807700f20a041eb88a9113e228c44781f98c925ba20cad17f025f04bc02b83d6825f0f44014805b00ea01cc03b80791152227c44988a30c920ed435a812f11220f8cb74888e825f016c1e5827b0c1a226202cc0b904c100a60ca94d300b6015c0ca880b0052016400683bf009d01664e389cd00ae065440588f30ca2232402c802900ee229c1e783d1064e0dbc4a589c10d261b641b88381131224741128bd70d7220fc3fc96df136e190c097419583f2016c02c8027004a015c03b8079127a271c47983b111920c341f78195114e05ec1e889c107ea2474a6889b70bea17746e7906a87eb271c4e686c9120e016a1f7c3b1119207e402d8029001a0f1402743b183f223cc1d8838112950ec602d8025052224f41d88027078e00340ca88a702f60f2483943ed8d9255ea1f1c27d0602196497243dd8da25afa1eac27517d1092e3ae824a83f3016402b96f080b7016c44240d18c9e0342049c3e71295016e02d8093142e0f4443b888b02f21fc443440939116016c03a8073004e009402b884f03f210040ca880b01260f3c0e0405b87aa21a4445864907ba016c43087fd10ba0f8c031886487c701d4039857f03f1016e44583e310ca21f4bce88410e1a141c1ee81e300b621b48df87d887c712b4299858087bb222c1ee884f07a221dc943883b24e217343fe8581004e0094121819d2e210f7602d805907ba0f0c43b43dd91164a1c41d927107ba1ff42e643dd8372161a1eac87707a3016c02c83c38caa502a1d6c63703ce024a08cc95103b5031e08c80c685ab141c28a8550853b157c2ad8706840718d432786e3260220c441488330f7a1f0c8bb870d23664b7c487935b0dee080c16a86870fc908161028b4707a20f0a102cc13040a0ea46168a2d001a0eb43878c2a840b0f445f68c13040a24546158c2d0c6e491c5ff829d17361944937829a87a71e5441f8c6e87a330ac9428c1307a22b3c2bd8c2c87a3003451643c3a9a62fb21d6cacf0af62fb456793b9250e2e6c2b28c24874b153c2b485072e564cba1cdc10f1d1105a60b4839a873f1f8c41f91a28737090c51d435d8a0e5cda175d05920fa06c477981a90801098658f826129a62b644ef8b1d076a0bac12093df16390bae4ef94d315b22c741da824110621fe41758acb29a21cec58b82090c5e587c0f385db0bba0e9455d42eb905246f48bb8b1d29a62b642588abb2da64a1c58c4261954e0e7c56c8241163a0bac58b839b1576277c1de86b506ba20c43fc86eb0aca2c6432496df04c22b2c1428afe87372c5c55389df077a1ad41ae88310ca20e6c56583bf0b750bae55389df163a0ef4120863705d65bac55d42eb954e277c58e83bd04821ad41ae88310c5a0e7c56c863b04a21964143880b060e4b9c1758c352d4e08bc2ed882116310e962eb8b18873709d431b89df077a00ec573839b16150e7e58e82410d6a0e24364894d27222c2a1cdc59504ea1fe43ba866d230e02ec57883f913050e6605c89de86ff112ca3d437b82b250520c7d5f3031e573a1bbc4bd2665001631f800486e704ac04e84d7269e06721b5c6d90ada15421b3c185125222fc344868f0ef2571c30586032e150d4e8b5804b22910c6611c8185030e278a018c0312a15033e18c80ce85f31b8c5db429f8c6e0d743bb829e82d315fc5d5800d14ae2eac0b4838905f21e0443342f9801a2a0a0b4cbab02d102ce2358637016620a43b442d38bd61ffca86812e82d3003454240138a02004a07cca4901f200346418c7d0afa05a41698c31076a0ba45ac83c5007a4532174c3b5238a09e4bca83950ef25e22169ca4901f207fe0068173aa1e0efc9c38233009d05a652480f9001a05e40c2950f18610576025908c81f32b9463e8a49190632140568c8081bb0f341d783fb0bca20a441d919481630f241e78a4481431de438687d12a6616342c580dd24f5026650c8093941e286c50394b329ee283404c83af012502665078a1b296653dc5068a071232274472786f1141620a42bf9177117652d2049cbab140900f601e817f0c7e0034186807fa692013e1c0819a807b03bc01e804f07c6252a027c00d01de00f402c81d305d2047201ec03d0702003201ec17301de00340e881d3037207d40fb80b1271a14449f7833107d2024c03f803d03561d64027825905320bf43bf878b0132420480781690142533a04cc2d31eda05a48eb404f8eb20cc47b29067009e0dec1b5906a80ff01fc2be8f1c80ff0cc4049825900fe3bac75d80992aa20b2c08e407f84b201fc2f0815b0eb207fc759409386ce0dcc0498edd1dce3c9478b8129071605741a94093835603e4049906305320b443bd82f8816303bc9f781d303720fa42be80b086eb035c0fe819a86e73d9c0d58eb886cf3c8c0d5906e82e703bc0b9800d03ee0d9c1b5c7f30b750d9e0068367175602321b3c00d01de1b14456845b1a7d0d7631b86ee86b31b44916850124210d5e0358a6f0d9a2a5a1a7c2831dc1033e0678f5a869b1ad4a7543499e6a41f481788d721690d163278bd886670f2c78641678c7e059a197d69106ad0c8e2eb8a748613090c51a42e382fa06145704005800a0b8a001c00500050c0e002969c85ef001427042ad800a0ab2103c005040d0bb60028c4885c300142cc4267800a) (ReplayFast.packedGroup 6 0x5a433e813b87d2075a06fce891aae03bc01d4031806213c435486a70d2a02f4a7c852d081e10240bb813b043e05a42c2897303a607540ca80de82771a9c34e86eb0a6607e42bf87d30aa613240e283c7019e36ac6e48d3d1b1635a40e381a70275037e37583c7019e37ac6e48d3d01be362a0fcc6950d4e14ac296869d05a90716354819591ea17d20bbc6950d4e00c4296840f09e2186c309867d07ca024c1f48176806313c430d8613032a071422a8169239e10dc33e80312d4507160ca84f10d3a184c2a184d52c560b54b50419589e225cc38b95cf1d6905a68e7962927f25a8a05ec4710d82105497f8169017a1a9c29696a309e21354ae781952e66472c2a181c4817b105405e80832d464d2c114410d8c821b0420a9503046e25dc11440bd8c821b0420a950325fe08dc08696a1017a25e4114415582aa2a6205ec4150c824bfc3609503017a043623084f300ed02f697f85f1082a1904b508237043605a4360950300ee02f408681958c825a84ae7847105e20da426a41698c821b0420a9503046e1044b518169113a0654b9f8351046905a60418147183e472a08fc037023d045e091855081672a1405981b9150605a451d8241022e0f3c04c94d3278a15944fc839703f229fa08bc24102d228ec08b8a2727b22a0c41d927123362fda08bc1691476045c059416981660f3412093d901660f3454182410d6a1b240b4883b232249c44c689f929a25aca0b4c3891506289c3c09610816709841cc80b302d20902059c39904c2090c1308333013228ec538839915061b641f78bab058629fc51386bd016627e4b9780410a0e0dac11d827e866709045428a3b07960e6454187fb107617945d58a268587046c52b41dd94be4f2454841678d6a077492d85db02ce1b342ae8a7b0dda07a6050883283bb1ad440e924124e229ec9b2870882cf18d43178a5125fe2a32072c0cb14dd03663288098819729ac53186c914da1ad490d93910d1a15c40bc80cb0076061c51b80d901f20394529814d1c9d039631e84710cae07a40b3809901ca27d206cc6c90d6a298c9c880cb0076061c06c8a368197298c06580f903ba489c5299287295a29a4328829f8a520262065c6c90d6a4e440bc921b0d1e0b0c51b833301320c1c06589f50c6e0ecc923837d053e294a065d72714a6491c727862f0752032ca548a66866728dc364942912fe0ccc06589f50c5e467c53342c38c12543c8d78099144627d432883b922e103665318a6d244e4a1ca568a690ca2036214fc6490a5229a20eeca6314ca11a4256864f01a224841cf84dd0b0205e40f187c3096603340de81dd007500261e6800884ef394411482f504e60a7a0f5c46d08de1c020f4c47104ed02b604c8baf05862e9c5d686b507560cc40568ba30aba1b3446988cf0b1a162c0f481eb07ea20bc3f486e124b609745f543f5975a1ad41d5938126a234345cf83f517510b0e5d38bad0d6a0eac0568ba30fde1fb43f4927124b64d4468685db05862ea21d5c099015a2e8c5d28501175a2e9c2ae800d18422aca056c0ad175d0b0e9c78b30815b2ec40568b9307ee2ea41d5883b24e20b0a1fbc0ad174a18bc9a8924710522e848bb9287047222ec0008098815b2eb436486b5174a486c27f8099015a2acc1fb8ba90c5e4d449238829174245dc2bf92872e4608e21fbc099174a0eac913870f173e0ef41fad19f16610eae5d6979d250e2e84b64823885874e1404c414f817e053a12fc6890ae5086612f8526842b1b641614103a4b6500494340bb848600ea05bce832152040c781403b93ce02dc41489e9007653544f1403b843202644f38215139e18dc05b882922ee20c43fc89e90076176c2f589e513c21ad43fd93c70b56569439689d280775aec36b89e90432026410a89cf13ce25fc4ea803b05c218eca8684d0807727a410a89cf043202644f3897f13aa5aec13a8651016e20a48bb88310eea1fe44f091ed25de274c1dc803b0176461c4eb80af07f25a8c4ec979d13c908664ee821913c6279c10a89cf0c6e27a492389d90bae244c1fa421993d2279ca6b80b6842b279c05b882922ee27a494389e329a627540e696d301310736328920e82870eac14b40b7816e275c9c089e4816f09840a1863d26a227840e692d309e2049410a822903523944a3a96a313ca1ad49ef93970752273c9b380b6839b27644f289e926a2278435a86c92f3a20f43f493df272e273c01281cd13a60ebca6989d4828727941fb89e90d6a1b2498089d70d824bfc20a82372ea210442ed85f313c61924943883f107a18b43f485c30dba10642ac85870b0a11c4b5184f125b64e5cb9989cf163608640a183d087ef4d444f043f58bb6276a011c6b50045009601285de87df009432e434f804a0d3a037c02500dd0436012810c82630094098420b804a082a1f1c02511590b8601282e087af00943f943d1804a3aaa07dc02501f50ec60128ee886df009478942e9804a1caa040c025010109b6012826c8237009408d4265804a215a0ecc02504c9073601286c2832b0094ae54141804a05020a7c025109104be012882a8127009440c408f804a203203cc025100900e6012803880ef00940474075829e51d202dc24d032d015e3758284805306141744027a0263dc40e68534804b024c02d8025004e00a40cb80ef2c5d00a602d80570052)) (q (ReplayFast.packedGroup 6 0x28e453b83270d921ad49cb882f10521fa48bb9623018104c63288131021a29da098c6510c6e0a6c0bc810d148204c433f814d22e104c6328810d29ee4e5c5358829048645dc9dc803a821b1ad44c994ac817727dc4ff89ef0d921ad4bd09183246627d40bc824324ba4a0401d8e4d0e620262040c009148629e404080bb152a1b2413884652ce64d5205dc0091402020404c8a950ca2290c53c80b3118a20fc3fc86eb017629b4283925d042a2a2c06c86332dbe4f1c1a285db03b902ee36488bf0fa21c3428083dd26561574237853b0b1a05640948719031a50343a740818012290c0598a79152a1b2404080990176194453694ad0aba0346050884081032a540048a430dd629e4143863d0cb208a40408a5f2496032e0bc80d0817702641e780ba801302cc0048a79140209e443f888308fa043409888c5117e0f4c41d87790e1a1dd48c88391071e52dc0c4868f0d160c6c06c857303d617ec38e95a72c160a8415182531756032c14e80a08263002453c810d0af600ec5008279079602640988a5f0b720e7c072850717560fbc5488e450c662a2c18386590d82105497f82370be61b7c39386750ece573c3d74131879602640048a79021a15ec01d86e5023614a406580bd1a32338c54885011516192494391b5107a0e3440a86b7152904360048a790712033c1c0810d07960f341c580990076532c06585b9236a297c3248529061d04361c480cf001202cc53c88bf1756032c36880a10aba2a52004c009021a246401d8009071204c406783b31756032cbd089fe826304c40728175105245dc0e692870132046c1f78a5a82eb1bcc9fa8e4d13e65b2405e41318da20c12086c9f714aa0ecc1d693f5105245dc1fd803b0a5203069438a748013193c06089f7076600241d6917100761b3c3688a7507de298a060c3890b72393c0728bab019d01e636285090c8a1b149a4807905060d3c0a2813080f319149a482c1058a087405f80c100f2099206cc10d143a28c451280d91442193c51789192492491c727803b143e490c31783a9019e28a418692ff0be617c410285db07c646ac37a410d944a03645108a31145e11ac327932b248e288c317925d145103665188a2501b2288c51797a1040903665128a3102ea15fc01d80d9143a246451740d982ea15fc01d8a3101b21bac517857d08e2195c1388257013204349dc4175946202cc2839723145612b442a8859040a05d42ac8a2f250e2104386858d0b161b3c0e441759462141cb918a2b250e20fc31680d90db2153420c88132ef2176c51492ff0af9036606c86eb145e28740e58a1f144a28c448c8933244e00ec1e5928702e9072e06c8a2f0dd628745128a3109e202cc0928919007615fc10297a1144503665178a31144a036431f81cb143e489c49a92870dee28ac3288099048e09f493e830124e6080426384c52be6350cb53835e8397036432b84f108e2594421982b707f250ec2ed85a91b6628a206cca251462072c5178205295a5e8451180d914624a1c4898a2a839728bc086c83b24e228949a892271452043450f41c98d6a20f441d87e924e24e042d24175853e28aa079c0f30cae05d2028c3c500a1071e5b08f54837f19c416d41bd8fa60ae20d1c6c10345049e0068126837706ec1bd41b386522dca0d5c2bb1ae5005e0978016834f541c8c48054805700ac0cd41a388260f5c2db41a195c60ebc59741918d360f620b4c3151219038e0718aac82bb40bc83e81c92279052615f803a82471b241e5884727c500860108dd7024606846bb81231bf206f4313861b0dd60f7c73b82ef1c820b4455981851571048e3758d770c4e186c1f483e11cee39041778e6b03960b441c58ab28043048c01081a9022a0f6c50441238042573c08a83c50019045601095cf022a078c6f881a900a2003208ac021022a375c82b81a903a6423208ac0212b9e4fc408a800d066203241c082b107d6074c89b915d22521784821411583521a7473b8db71cd617a401681c9057d01460648381059100b608a81a680430084016815d1b2500b602881d3005901460c8839b005a012c6c9402da11a00860b483e1004213dc1ed805100963d0a010c1ab02d20f840c883db2c8e00840d5816907c2064475b81c70a060f7c7408c1d065a048c349851302de04a46c496470f3e17843a383310ee200340a4802d05960bea016c02d2f0252ba028c16907be06ac0b483e103223adc0e380512c8e056c0948d890f3e00840d1873f06fe31b40d987470ee2307474097a905f906ce1a8950d001a0aa497382ce8043095412c81d5004230720b4c1911b26043c0b4800d1d1105a619881b3035605a416f837483670f9c6c941ab8af206fa0b4c231036605a40d58da5227506fe0c881f11b260d2cb23835103aa09541988d89037e071a0f8c1f1297e364a0f8c191001a0e6a0ead09703463c420e3cedf0346406a0d9c1b31dbd07162318948837f04a40ad94cc836706ac81641a785c62c4a0cad1f305b106461d3819507c206446ca81ab1da506567de8ef1036606441f083a682ef0804ab2413f849e07ec19a813f0a6105a676f8f1d1de23ce42f08f2681bf57ccae7864509160a9c10081bf2ac901760479684806300c405e8085010e13c430d86130bea0c4c33e40318dd600c402e95cf03e2135423884f12e66186c30980df0afe) (q (ReplayFast.packedGroup 6 0x16b4645841519f100be744802f07d205ac2b78357016615640f180e50b1a1fb43f5924122ee00f437b92f70c06191c32887091d16026449c8a54807b2a640b38a96805f1464afa8e89001a1b1428e83e9007a144c251810d00de02941a3966b005e4f3c05f821708e60e4c01c402f8946472c017808d044d01be1f08e890192003201ec06f2e0a0f84af98e89007a0782037ce5d07c2146403781cf022901be00683e107ce0544afa816907c202e40f0800d028a05ac289823300de067405480ab024a0624471811c80df0f9c108923f268e01bca558617011a589408f4169a18e00aa0a8c3e10079038e6ed82ea813f027c071413f83422b4a096c319161d04160b58ded276a5b8207fc3c5042e0e040cd93bf276237b402840a3814604ac0cb40fb81f6378207ecad307722aba010c7d30041037e235919b106220a468882f8818f1f343e79241107a1c24301922c818b18e41ea40c3801227c205dc52907de160204dc23d0aed01f61dd803a80db244c55f40498de21bcc34186850bfa01241ca4043862e1ae440a40278086009a032c06501fe04146a2806d0562573a036c10500ca03fc04d8d451bfa426406181a9216a01b4856833501ae04c2036c0bb00cb019484f810501ee37f433d90a901fa3dfc04d806d018e05a477e406d8cf642a407e8f7f00ca427c0828dfd2be6122c27881932ac901960328f7f01fa19ec8544065820a01946fe818300da42b4062956509760654854807d05220abc1569099027e42d203ed5650976026c03e8e86818b060c082809b01ee37f40628183020a37f4314818e80db041404d822f02a237f406f90a9025a42640bb972f24e601b40a881c504d22dd20e2c151025a42620cac1051bfa037a0bbc09b23ba559403e817709760aac7434183820a37f4307861f0cb205da082c0b71e06041433d90ca82d3026c17382e5056905460a881691efe03f433c90a882d305440b480b70136479c86840c5830603120b4c67902a319dc6a2412d81fa3dfc17a80b70136351409691bb218104b684f80fd1efe0bd405b812d02a20a44ae74151a1aa092c109412da13e0b3485d40ff9c26432c07f8f7e81770f946a24073801215f2018c4911ae1001e1f383e103ea078c5d5800d026202cc039857f03a6001c2be80bb149a29445278a471496219c7619247075e15640748031146502ee00680b30262090c0ca80bb025a29741848a5f14aa1b241d793931fee40b44ce8f96825b46c449087ed14ee5e7c54a40bbafbe2a642e38a60800f01cc0e98bab001a0f9c1f481f70c7a282405d8007013239e432c815107c604b42038052800f0f9c0fa819500e6074c0e88bab026200341f083e9059607140b485af05a23e3c7c08f69000e3d2a0e2c3e7038a0d9205dc3e703ea06541b2824300e6074c5d5800d02620f840fb97dd019e363493e86c90132194437b883b24e202ec1e58169038b086445b842907c502ee52193510416574a039cbab001a04c41f383e107d207d40fb807306ca109c0ca80bb1412072c0e28363013208640b4863d1ca20c2c0e441cb884e02ec73c836280e715f40fa83e107ce2eac098914d032a01ca0e4c1c905a2328a0e4cf931ea20ce47c141ad9322080a0c4c6610cd2057a0c3c63922f901de11081a300ed03ce37592e702260944079418185ae3e141668f8c823f047c9ce41758dd607641468038829b000401d4141905e20f49a04131801a0362096c289052608ac17740fba5c2438c19d912e814b09ac0a04073a0120cdc89b4071a3aa4c5c09683a080b3541c696401180e20c341f483df0cca19ec00880ef00e6016407d80a5001a098408483a5025611da052c3e906260c3403883df01de016407d850700220f9418886c5028e099499780932c7e11442098d930a9a08ccb4894aa80b301cc1f480ef061a01c41ef801102de023c05c8059021204ac0c091d880e70fa4077830d00e20f7c008867b0ce219941f28313024a3b5c0df816f1b26024c12681a302de47641198321065d01c61f480ef00e201cc098408f8ada15ac0494073811e0c34ae7942107d201ca047c313061a4d2cb1f808f07d203bc33282dd04c101c604780a5001a0fa428c826101de0c34093867b07be01c2052c307061a0f7c08e408f83720294186942107d203bc2be808f02630f7c0d7408f8c7a58343e9812b0a4650f404781ad094902961f480ef080206e41f480ef060e0c4c0769207014a15f471c8228821b0dccbb840bb8db24852018c281276e4d1c8d791d924c100260048a7b001200c405d810d01662a5c375828502ce29ba086c0bb01b200c400480b3140618c40aa8a9710621fe435e86eb021a29bc92e8a8d041e5b7cbe28a930bb609dc2eb8a610d02026205dc009153100c60048a990dce002401880bb11125ecc5018a9714c218dc13c93df08d61a04418966501322a4cba88a8d06820bcc06c410d8d9a15740f44031806202ea060c55d014102ee0048a448063002450180b3076602ec01d8a9727be059c4188a6f0ff2141c2bf9723006202f490b8a8d278e0a1406c40bb84f20ecc0c391c508460e543bc868510661da2040c18727be4714414925f084500260408009017618dc09880990182491c0868a4114ba1bac1438228821b18dc92386c90d6a5e8408693910c9205e49408a350ace0392060c1310132) (ReplayFast.packedGroup 6 0x44c04283eb06e2534c8cc93c52442185c4bb843915362ab45578a9d1556194435e96950de9003e05f81092b160d24007806521763c0c82c89c9203a02541c5812910ea1d3c3a887430e461e7cac390ad05220e04397400fab160d24084800f003600ea007d58b001e3bcc79d81bb07160694094874103161c6c07b818d012203b2007c159036204048fd87550eae1cfc38f814b001e02d4148811d0e5d02feac580f5033e04ac01981af005d00ce19580330db222ec00540bba05e44f40e190b48173159454740b1975600ba050c1a70161025e03880ce80ff00b401d406380c62c4a03cc5b91625019e57c807915f6019c01d407995da01fc57c807915f501fe57c86b515ed01e6a7b8aee80cf2bdc36486b502821fa40088079105245dc94386f715ea191c3288067156901e69cb9351270a2a8457994d1158d019ea499623291e091419582890bb1014655b8565160501264ff89f72f4227d201ec7e7106a2492018d20d009100be0728013802600f405940158c8a4d240a7803880271b44002802f01320f2c32892251076464400a863f061a00c406c82972776004c6c64031878a01fa017c015000a0bfc01780312da62a44b97822f0f5a318452f85db2e4e394401d8a790b96293a018c02f002a0014059827d05fe02fc06c83c50e760e0407f83eb0cb249f40bf81d305da4572017c01504fa0bfc2998005079a00ecb9380b30cb2010402880d9078a05fc2c082ed00624efc017807880a3014400a8005079a00ecb9396d30d7a53dc52a86bd29ee0ebc32c827d0da24bdc276883f0bf62e6453a4051802a5cbc1178005079a00ecb938a5f2da632dc548403184fa0bfc1e2805114f900560338a79000a02cc29983570062019c54c8a95012e157450085010af6005404c83cb0ca2050ca1480b9117e098c18e881b0fa246dc92d853b02960974a4e4015800a00c40338a990af600ec059853306ae2a545008659060e0284548969705e6091405d8015078e054c21c40a18aba2a640689286812f157434186850d721adc02680d9151602641798a91250e20f441d87cf248214e420d8a5f017a293c037d29b14f1019e018853306ae00140338a9713fe0eb403786bd01b20bcc54780778c9245c2037d4f714ed019e018853306ae02cc002803d0aba1ad4a7b800901d2079ca7a86ef0132192441787e9134e176c1914031800a5ecc01883b313fe5e844fb403181662a542ae80cf07524efc0a397b3019214cc1ab806700ee0c4c178803115224a1c42080a114f100c636285332ea2195436b88e90bd65a9c01883770ba9019e54591ed00ce2a441e18a790832031ca0d40678d6e177408140318afa45aa012c6bd00dd00165228a4314821b240028a3500ce025c51940059482290c0028a33270220a48bb80251481001651c8a43006228f435d935129ee20a40729177250e08e42188a41000a01cc38b4031aea200c405e4067948628d432786f7107649c451c9243272e27bc018ca41000b290c018883b24e24f7c1d480d700ce001451c406794861b2401880d7107649c441f862d0d6a019c51e975125fe08e42ed86490b8a1bd4117837102d900c6bce8a35004b290c35a8a3929ee52b40f780e4800b0c3435786a90d92290c35a80d302821fa40128a3d0c5e491c51a80050a1a09b2012c025046e4bfc20a86610cea00c413340d781ca290c35a80da80271b2418b86b9002629e205fc5e510760ebc6379289232902be0578a6a817309ec1e586510df102be05c8b0519ca02bc626882719cd02be0578bc9017e20ec08680d6815f2c14057882922ee4ee467340af99ca03e462683c9015e19cc10240f999ca03e49c2820481f303e4672410da70e339410283bb14d5035e938924119ca249466540bf960a339c94393b9017e338205ccce519ce003406b8c4d017220a492f932d1995035e0068ce501ae20ec93880f9a6a24fdc66d822316d9035e673928719c2035c1798bc881af194437b86c705c102fe2b28bc8817329ac057cce5076a4fdc9a893d316da336c8cf80f881571b0416940a9a48249c449240a5827a00ea046c3b5007501be980919b018500ae1928392803f007c1df8c5b1a0a0f145bd863714f600ac5d580b9294620bc3f48ccf00de1b1468186b524b6176c2db8cf90bba33fc36b85e88057007c1f083bf03322c5453d804b0211007e1c0801f270e541c0cd401f94f6023462d838101ae08243628d05076a00ac5bd827927ee007c4188c8b0eea4e5417a83eb043216ec20883e2805734141c0831f261633e48c588330ea600ac00883ea80570e049de813703c606dc01580af2761023662d8381277a04dc06b820900de0c7c198899b1a0a267c58a8a7b076a05ec0cc907520da40340ad808d16f64c2c67c918b106220a441987f9237a1d4cb0f81f306f2174c224878d17aa1c4c17f81e520ca23540da408d876a05ec6e486c5066218dc13c86d30eea59a49ca82a305ea09640578713088e10f4224834320ee41fc0b782f72c4901be1fc831f07023414037857d0a4610541ad874919f101be6818cf3175601bc2ae8cce80df29ec682808d050a01bc05283bd076a2dec9a78c5a814b0d4c53d406f9a0629ec68280110d6a0c7c1c0845b05e21474a2e82e906b60ea41e2820900de2dea046c69d0bd101be682863707f2343441887f9114a)))) (q (q (ReplayFast.packedGroup 6 0x82411b8a8d0eb6026400486452ea9007e35e83171c9e193c0d6804d149602641f5863d06e20e141c18a7707621bd42ed8c348033011c01893c515c600640148b230c5e1aec052801e8053011c58a8031278a011ca688aaf15c600a400c4031808e2c5400c8ad30d7a0984596803100762c2401192f90bb602ec575403b8062011c0218b29029a22ea018c019008e2c5456986bd00ce11ac01887e3106215dc3788179075245fc09f403180ce00ec0238b1508d600640218b2915a64e14018882915c6497ca69856524fe2abc561868d05f1010e0238ad300322c5459680430a022c2403194d324ba2abcbd28b2280c701a400c8047162a2b4c09f93830086140458484ff165a1af403680630bb6177497f8b2280db00640238b1515a604fc9c18829237a20bc3f488310c5a2b8c021850116121b6427f8b2d00221af4728803b0bb600045be860529cd01a600c8047162a2b4c09f93831052497c5718aeb2ebe00ea031c82f0fd220c431686d900ce161c32594e68087011c59686cb0032165c56986e300c62b8c09f804300e1018e0238b15165a16fc569801929a62abc07e8637233652f4418882900ce1fe492f96df1646497405e8b0925362baa028c0b7007e0db44a24047808e098400c93c500a22b5c03183a9277e2b7c9a997a1002213fc56a82150c36189c01d809f004204142be80ef05d9018e00c93c5015220ec943823905e602b432894ad15bd014600c805100c600ec4858ab902462c42031c08d0031014600c808d00a2535c00c88c727be2c42028c04705e6006403d8b0e808f006403186bd00a201a4036887915ae1bc4488883115721fe4b6985d7154a176c9e3804680db01b403480510032018c35e887929b101b6587806980c6014403c806700321af4a7b80690dda20a48bb928700ee2b7c0578b25122201b203bc01926a613fc031805100ee006435e80690dda20a48bb928724be48cc03c806729ee00ec096890b00025c8c56a407b921600ea03bc07d003101a600c85f70bf601f4048405180c60064a69805100ce01dc3278019154a18dc1dc837d1621014600c806300764e14414917700a201a403f9287161d01a600c806300764e14414917715fa4a1c916865100f5014600c806300764e14414917724be0eeca6986bd29ee48cc94381792502028403f805115461944034917081434a1c55e88bd271501fe00088ba80f3006403bc07d1c9d018e03180190292018c01d94d3024d018e10280190076018c562890b1591018e00c86c929a62a740318c951561018e00c86c90aca01dc566406180560f42014c0290075011e55c9697161900665978b2b0d9201fc37b80a115c202d400c801101422b8419380630db2011c2ed8387083a4662023c079155a0284570883f0ff2018c9e380be8033006401d8047158201e4556801101422b8419883270dd6210438680630db200040308507022d0186130803b09b61bac030924b0c3e0a9474f858e80c30cc46e696350302543421c83db0391006601d833100f22ab400083b701422b8437580630db244f48ae83e1040e0064030404781422b84193826f155a02845708565164e20fc31687f916562cbc9e2880b00222b4402396df045e2c84410863b0bb603cc61a40bfa4ba2c8203cc07901432c4c1c48b2f01423c241b3803a8143034405083891076464403186d9018e02fc2f48ad0818f2c4c050883b248220fc3168b2f018e2caa068cb13014220ec920883f0c5a2cbc595827b04f22b0455680c7ada65cbc593822f2dc6208459085db24ea4bfc57440a7841247aa03fc063165e194432786491582019c4898b2680c7029c0bc8b2f00c61944560928100fd01e6a698ae080c72cbc583806300f2019a031c0c715d22cbc0318b06818f2c1c5978b2b162609842c2855d06b2106471e40a7960e029c41d92412a662c4a05fc31703da0e5205dc0111ca102d69e28ad0814f2cbc59586c9014e2b8494386f7164e19442b28ac0814f02ec0538b2f16561b24b6e8ac107124a1c05a8b272da61cba05dc31715a202d65978b2b0d925b74560928705e62c9a053cb2f16561b2405387e710020e5430286f6814f2cbc5838b2b0d921bdc3018a15162502861c4807e812f0f849bc83e7034d001e00381de8057142c015408b8116068a04ac4690ca2480c41d92410ae61a34344818681270594b7b403188d60ed40c280312b8d02469c180a9105220ec92f825f0ded023e06f809880e320bc9c14065846e086c20a86410d820b1c02e83250a1604d202cc13314120d941fe94ae80230f7c1f2805900ca023c1868011060e0c441f494df013202cc01d80a100e63c2a02cc05900ca0c1c18983e900e25dfcad480f1014e0f9428286651412057a038c13b00b30194047850707d201c404880590afe077a02cc06500e2195c1f480950126025c21583e50a0a0af409581bd00b205d204bc065011e055a04ac065011e01c4189830709ea109438297ad0d463502048c161288501c6032808f02c60c3400883e901660f94a6f80710b0e01cc76b4071816601cc7768243019d01960328163061a004401795072af203641f2807301f501960088163005e01c418881a680bf017c10c8d5c8037001c017400f801e006cac588430222534c04283eb23324f144bb80bb038e025c0d78f191181006e42181112b16) (ReplayFast.packedGroup 6 0x2011c0050032006cae780a3259d00860008004802f4e1c004c00d000b001454a8009000a2a6453c801714be193c2c394ad001620ec0bc8cee802f001453c80270dd62a640048019002e0f3c04c82870452293c234801118be2a44324928102f226aa00bc009000a2a6453c80270dd6005c500802102f2002c2c2807327b220fc0118229149e025404c9281004d008e3fc8657004e1bac0028a99002e28041398629050e026432880251516165431986b71142293cb2884f10045009692e80268043009c375802104e608a40124021804e1bac00b8021002201cc0128717086613c411480751ca2109421884152d1500960028a79149e11a454c86c926a900860028a9914f2009c3758017140200440108099050e317c1148a91149e165c32492510c72255a010c00514da2a643e58a788013009c0028243152a29b40048011000a2a64bce922d14be194490980988013001400b883b248200840048a4e80430014121806f14d9005ea698026800b001401794d3002200842c280732252005c005960d003200947a18299052a453487b83bf04320892012d5cf013a58544d04023837e1cca010c005005e534c011806b004202bc4fa86b5004a0ee406c950f14c605e49c84025800a00bca69802113ea18dc05786b50022008c03584ed14a6484cb75809880430014017801100460084916928725ee191c3288099242601141228a5a80430014017883b24e200840b980d88043001401794d30049005e002802f0046534c0244005802e534c00282430032015c06c80290056008404c402b80461b3c36480b88053008c00c939302f204e4010c023079e53fc0104005800a090c00b4005800a4974002805701b2534c01180191c9a00a4544890329fe0ee404c837d0aca19245434029800a534c02b80d9064e00640118a7713ee53fcbe280990bba4f5453a4005804600640088007000a0f340cc8a7700164f642c3883f10761fe49388ef5270227dc525873b29a23944104973d14e5008e0088a7b152e1ad40118a93004e534c5019397106600a436a847f01b202ac54697c50bb64f2462f808f14c100a60598a9714f629bc1ab80c0804f02c40034023952e1b2c2df8a7b004e280c31b8029151a485cbe280d90d8a02cc03980230b520d341ae8a6e8053009c01481551052497c41881c7000e18ec53d802b013209441438465064e21ec925402b80e618b45018637152e1b2c53d80110c9a09d4062942714a2298472892830e2d00a60138a030c6e2a5c2cb85bf0d6a29ec058938701321bb43268275106222847228a51017a2982013d4d3000e5344a6980070b7e2a3490b97870e75008649980c28007001c001828f025647a200fc199001500562be80208017007c003800b002a1a9c0138125129a376a013c6c525a239cc0a3852d004e14aa00ac00b003e001c014801525a239cc0a3817123d249840c88027892615f200ac02900160fa49bc801f000e00ac00c83e7004e043c1cd81a91cba47a41aa86a324c206442be840900ca0054116402987c2002a00fc6eb003248bc94086170c3e002c18180268037006c0e04013878a004a00ec1b905e24c0a00dc5831d8d005e5d5800680270f04003400b8212076c00c4007800e0664009800b000e006400081088027005c00983e1000e057400c40178002002a009c00b0002004c06783a9000e5b4400380190016004c106801b05664fb406a80171ee1004e00d80cf0c7e002c00883a9000e195c00b908d1bb6004c2be824706064b4a00dc00b00020ea400580070032038c00bc01902f605f401683bb17cd002e0038019000a036418b80170d7a0ebc00580dd01022a5a005ca77001629ea00bc0070332001406c80192ca62a5454c83cd210a372c54c86c90032594c18b8a7915b602642e58e9b0b0e293c1248a0080270a2c6b8400b879a0fb2003c00d0262007c1e38007005e0f7c2bf800500360a441d48013037218fc36c800b04fa1964020972f24fa51b411f80e7025e005c01c841d0d361aa41b0824707460fcc1f8857d2be61f646d18e810356200c614801d18d240fc813902b1a6a024a00bc6d906561072005c317013209ec0268a99152e298453d80a927be194c3ad846b0f7e20c4546809b284e05e431a81d714a20334ab284152ea21b0425985bd09b6002c195805c800f0034017801f078e006c0ed978d04b60f7c00b800700660462003c1db000e1b64b5680852b9a0f6c229842f0215005e31f80070db2046c1f780e10366196400b8e8b048e0dbc504401f805200340598011003d00a60068005005e04c41d797df005215fc52f8a7908d6193c00d8011005e2a5435c86c92f3a0fac41f883d06e21f0c3f485070dc215643ec8419096a033406581d68053003409897df002200141d7801b000a0c5c01783eb06e22a5400386b90d925e340ed825b02f21564370881d103646448bb8f612f3a02640758a5e803f007c00680130372006c88b90b5020e31a4817401f801a00140988317005e15fc00f8a6114be295402680a9013220ec1f7928714b5007e00d8005003e29e40028a99062e006c026809907d60dc4327802f24860fbc5488a95250e1bd441e85db0bba1e0c54580a70679007e0dc801f14f611ac35e831707d60dc401e93830f0a20a419f925f0aee00a42be90b3222a041c4a040298ed6)) (q (ReplayFast.packedGroup 3 0xcc401f805f12b60b2c0284017ab9e077a008c007000300440008018802307fc0024001803a06e49e280010042006a007c01107d500060008017037200749e280210372003a000c327003a005c37583bf0012001400c8001073a012c00d80f5263e021c042808323b20f6c4cb841d0cae08a41fe805500b215bc350805b0a5a00dc31d84168003002400283bf0002002a00ec3e12a0e005c04b8005009e0032004c3bf0011005e8c483e10dd6005c14394d32502462491d8005004a0f7c32c896b1016065c099802702560c9c00c80230afa08a4138801d083a123409040278db2014c136855107ce145c0114025a70e) (q (ReplayFast.packedGroup 2 0x17a40d38a0903fa0f8c36b819b0cb2022c2dd863f048e0224b93817f22e6000c03040078022000400493bf02d64f146f692d10332002c2c385850a0e08543098625002a00d42534001801200040038381001d00261f080ef0012000400f400980260f841ed800d0012012c1ef8017028a046200bc017001a) (ReplayFast.packedGroup 0 0x14004801107024efc0648001000e2eac0fb83650432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35228 : (runProg 6 (evenMask 217) (s35228,get4 s35228 0) p35228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h64 h75 h78 h91 h95 h96 h106 h109 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s35228 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,Z7145,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z4766 u78 78) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5371 u126 126),Z1735,Z1735⟩,⟨(R u53 Z2727 53),Z6350,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z4042 u78 78) u126 126),(R Z7365 u95 95),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z5677 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2916 57),Z6610,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4271,Z7586,(R u4 Z345 4)⟩,⟨(R u120 Z1212 120),Z5023,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2095 57),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z6789 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4604,Z606,Z606⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5177 u112 112) u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6110,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3550,Z6949,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7220 u75 75),(R u65 Z22 65)⟩,⟨Z905,(R Z4788 u78 78),Z905,Z905⟩,⟨Z1789,(R Z5405 u124 124),Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z6418,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4110 u124 124),Z7424,(R u65 Z208 65)⟩,⟨Z1100,Z4910,Z1100,Z1100⟩,⟨Z1971,(R Z5717 u109 109),Z1971,Z1971⟩,⟨(R u121 Z2937 121),(R Z6674 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z384,(R Z4310 u127 127),(R Z7663 u46 46),Z384⟩,⟨(R u121 Z1268 121),(R Z5045 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2179 106),(R (R Z5862 u126 126) u127 127),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3375,Z6829,Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4649 u112 112),Z653,Z653⟩,⟨(R Z1496 u95 95),Z5224,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6176 u75 75),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R Z7024 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R (R Z7280 u47 47) u75 75),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R (R Z4823 u78 78) u124 124),Z956,Z956⟩,⟨(R u4 Z1827 4),Z5537,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R Z6480 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z270,Z4167,(R Z7465 u47 47),Z270⟩,⟨Z1124,(R Z4935 u126 126),Z1124,Z1124⟩,⟨Z2012,(R (R Z5750 u124 124) u126 126),Z2012,Z2012⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6732,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z469,Z4470,Z7746,Z469⟩,⟨Z1313,Z5079,Z1313,Z1313⟩,⟨Z2217,Z5998,Z2217,Z2217⟩,⟨Z3424,(R Z6874 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z710,(R Z4704 u126 126),Z710,Z710⟩,⟨(R u96 Z1528 96),(R Z5277 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2623,Z6236,Z2623,Z2623⟩,⟨Z3683,Z7070,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4008 u78 78),Z7330,(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R (R Z4858 u78 78) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R (R Z5569 u112 112) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6546,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨Z315,(R Z4221 u109 109),(R Z7513 u95 95),Z315⟩,⟨Z1162,(R Z4977 u126 126),Z1162,Z1162⟩,⟨Z2041,(R Z5808 u124 124),Z2041,Z2041⟩,⟨(R Z3075 u64 64),(R (R Z6761 u47 47) u75 75),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4534,Z7797,(R u4 Z560 4)⟩,⟨(R u91 Z1369 91),(R Z5137 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2259,Z6046,Z2259,Z2259⟩,⟨Z3491,Z6917,Z3491,Z3491⟩⟩,⟨⟨(R (R Z757 u75 75) u95 95),(R Z4745 u78 78),(R (R Z757 u75 75) u95 95),(R (R Z757 u75 75) u95 95)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5328,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2675,Z6298,Z2675,Z2675⟩,⟨Z3737,Z7107,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R (R Z7167 u46 46) u47 47),(R u1 Z9 1)⟩,⟨Z864,(R Z4772 u78 78),Z864,Z864⟩,⟨(R u106 Z1743 106),(R Z5387 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),Z6364,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4047 u78 78) u127 127),(R Z7384 u46 46),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,(R (R Z5685 u109 109) u126 126),Z1952,Z1952⟩,⟨(R u57 Z2921 57),Z6622,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4283 u109 109),Z7641,(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R Z5028 u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5841 u112 112) u126 126),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3331,(R Z6797 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z618,(R Z4616 u126 126),Z618,Z618⟩,⟨Z1447,(R Z5182 u127 127),Z1447,Z1447⟩,⟨Z2472,Z6130,Z2472,Z2472⟩,⟨Z3582,Z6976,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R (R Z7235 u47 47) u75 75),(R u65 Z26 65)⟩,⟨Z914,(R Z4793 u78 78),Z914,Z914⟩,⟨Z1799,(R Z5411 u127 127),Z1799,Z1799⟩,⟨(R u117 Z2751 117),(R Z6434 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4118 u127 127),(R Z7431 u47 47),(R u65 Z218 65)⟩,⟨Z1107,Z4915,Z1107,Z1107⟩,⟨Z1975,(R Z5722 u124 124),Z1975,Z1975⟩,⟨(R u121 Z2941 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4390 u109 109),(R (R Z7682 u46 46) u47 47),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5050 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2184 106),Z5954,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3384,(R Z6836 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z658,(R (R Z4664 u112 112) u124 124),Z658,Z658⟩,⟨Z1500,Z5229,Z1500,Z1500⟩,⟨Z2581,(R Z6190 u75 75),Z2581,Z2581⟩,⟨Z3635,(R Z7042 u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3950,Z7296,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4840 u78 78),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5552 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),Z6494,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4184 u126 126),(R Z7475 u46 46),(R Z279 u78 78)⟩,⟨Z1128,(R Z4944 u109 109),Z1128,Z1128⟩,⟨Z2021,(R Z5791 u109 109),Z2021,Z2021⟩,⟨(R u57 Z3000 57),Z6737,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4491,(R Z7759 u46 46),(R Z487 u78 78)⟩,⟨Z1325,(R Z5086 u126 126),Z1325,Z1325⟩,⟨Z2226,(R Z6013 u46 46),Z2226,Z2226⟩,⟨Z3430,Z6888,Z3430,Z3430⟩⟩,⟨⟨Z717,(R (R Z4726 u124 124) u127 127),Z717,Z717⟩,⟨Z1567,(R Z5282 u124 124),Z1567,Z1567⟩,⟨Z2646,Z6256,Z2646,Z2646⟩,⟨Z3694,Z7076,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4020 u78 78) u109 109),(R Z7339 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4871 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z5576 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z6554 u46 46),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z322,Z4234,Z7525,Z322⟩,⟨(R Z1176 u95 95),(R Z5000 u126 126),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2053 u56 56),(R (R Z5816 u126 126) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6769,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4545 u126 126),(R Z7838 u46 46),(R u4 Z566 4)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),(R Z5158 u112 112),(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨(R Z2268 u42 42),Z6064,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3498,Z6922,Z3498,Z3498⟩⟩,⟨⟨Z771,(R (R Z4750 u78 78) u127 127),Z771,Z771⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5333 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2692 u56 56),Z6310,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3756,Z7118,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R (R Z7184 u46 46) u75 75),(R u1 Z13 1)⟩,⟨Z885,(R (R Z4777 u78 78) u112 112),Z885,Z885⟩,⟨Z1750,(R Z5391 u109 109),Z1750,Z1750⟩,⟨(R u117 Z2738 117),Z6378,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z4056,Z7401,Z175⟩,⟨Z1076,(R (R Z4896 u78 78) u126 126),Z1076,Z1076⟩,⟨Z1959,(R (R Z5690 u112 112) u124 124),Z1959,Z1959⟩,⟨(R u57 Z2929 57),(R Z6642 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4302 u124 124),Z7646,(R u68 Z366 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5033 u109 109) u124 124),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2164 106),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3351,(R Z6802 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z637,(R Z4630 u109 109),Z637,Z637⟩,⟨Z1470,(R (R Z5192 u126 126) u127 127),Z1470,Z1470⟩,⟨(R (R Z2479 u47 47) u64 64),Z6146,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3589,(R Z6988 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R Z7255 u75 75),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R (R Z4798 u78 78) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1808,Z5523,Z1808,Z1808⟩,⟨(R u53 Z2759 53),Z6454,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z242,Z4126,Z7448,Z242⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨(R Z1998 u47 47),(R (R Z5729 u109 109) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2945 121),(R Z6714 u75 75),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4402,Z7695,(R u65 Z430 65)⟩,⟨Z1288,Z5059,Z1288,Z1288⟩,⟨(R u106 Z2188 106),Z5970,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3390,Z6843,Z3390,Z3390⟩⟩,⟨⟨Z666,Z4676,Z666,Z666⟩,⟨Z1508,(R Z5234 u127 127),Z1508,Z1508⟩,⟨Z2600,(R Z6210 u75 75),Z2600,Z2600⟩,⟨Z3644,Z7053,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3978 u78 78),Z7300,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4848 u78 78) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5558 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),Z6514,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z290,Z4198,(R (R Z7483 u46 46) u47 47),Z290⟩,⟨Z1137,(R Z4950 u126 126),Z1137,Z1137⟩,⟨Z2025,(R Z5796 u112 112),Z2025,Z2025⟩,⟨(R u57 Z3011 57),Z6743,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4506 u126 126),(R (R Z7773 u47 47) u95 95),(R Z518 u27 27)⟩,⟨Z1331,Z5109,Z1331,Z1331⟩,⟨(R Z2238 u75 75),Z6022,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3446,(R Z6898 u47 47),Z3446,Z3446⟩⟩,⟨⟨Z735,(R Z4734 u78 78),Z735,Z735⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5289 u109 109) u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2658,Z6270,Z2658,Z2658⟩,⟨Z3722,Z7080,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4027 u78 78),(R Z7349 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R (R Z5584 u124 124) u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z6562,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z330,(R Z4247 u126 126),Z7529,Z330⟩,⟨(R Z1180 u95 95),(R Z5005 u112 112),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u120 Z2059 120),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6775 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4549 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R Z5164 u127 127),Z1394,Z1394⟩,⟨Z2313,Z6078,Z2313,Z2313⟩,⟨Z3505,(R Z6929 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R Z783 u32 32),(R Z4756 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),(R Z5339 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2704 120),Z6322,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3762,Z7126,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z7197 u75 75),(R u1 Z17 1)⟩,⟨Z897,(R (R Z4782 u78 78) u126 126),Z897,Z897⟩,⟨Z1765,(R Z5398 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6394,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4092 u109 109),(R Z7408 u47 47),(R u1 Z186 1)⟩,⟨Z1090,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1090,Z1090⟩,⟨Z1966,(R Z5700 u126 126),Z1966,Z1966⟩,⟨(R u121 Z2933 121),(R Z6658 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4306 u126 126),Z7650,(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R Z5037 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2175 106),(R Z5855 u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3357,Z6819,Z3357,Z3357⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4643 u109 109) u126 126),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1478,(R Z5201 u112 112),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6162,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3596,(R (R Z7005 u46 46) u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R (R Z7269 u47 47) u75 75),(R u65 Z34 65)⟩,⟨(R u91 Z945 91),(R (R Z4818 u78 78) u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1817,(R Z5530 u126 126),Z1817,Z1817⟩,⟨(R u53 Z2763 53),Z6466,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z4146,(R (R Z7457 u46 46) u95 95),Z251⟩,⟨Z1119,(R Z4929 u109 109),Z1119,Z1119⟩,⟨Z2005,(R (R Z5735 u112 112) u124 124),Z2005,Z2005⟩,⟨(R u57 Z2950 57),Z6720,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z461,(R Z4414 u126 126),(R Z7733 u95 95),Z461⟩,⟨Z1302,Z5067,Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z5986,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3417,(R (R Z6852 u46 46) u95 95),Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z4690 u127 127),Z705,Z705⟩,⟨Z1518,(R Z5256 u126 126),Z1518,Z1518⟩,⟨Z2608,(R (R Z6222 u47 47) u75 75),Z2608,Z2608⟩,⟨Z3651,Z7062,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3987 u78 78),(R Z7304 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z4853 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6526,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z303,Z4211,Z7502,Z303⟩,⟨Z1151,(R Z4972 u112 112),Z1151,Z1151⟩,⟨Z2029,(R (R Z5801 u112 112) u127 127),Z2029,Z2029⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6748 u75 75),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4520,(R (R Z7787 u46 46) u95 95),(R u4 Z551 4)⟩,⟨Z1337,Z5129,Z1337,Z1337⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨Z3471,(R (R Z6908 u75 75) u95 95),Z3471,Z3471⟩⟩,⟨⟨(R Z753 u75 75),(R Z4740 u78 78),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z5296 u112 112) u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2665,(R Z6282 u47 47),Z2665,Z2665⟩,⟨Z3730,Z7087,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4038 u78 78) u124 124),Z7357,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z5656 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2904 120),(R (R Z6592 u47 47) u95 95),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4266,Z7567,(R u4 Z335 4)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5010 u126 126),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u120 Z2068 120),(R (R Z5827 u109 109) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3233 u64 64),Z6783,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4594 u112 112),Z599,Z599⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5170 u109 109) u126 126),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2320 u46 46),(R Z6090 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3540,(R Z6937 u95 95),Z3540,Z3540⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4761 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1712,(R Z5360 u124 124),Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R Z6336 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3780,(R Z7134 u47 47),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R Z7154 u46 46),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4767 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R Z5372 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),Z6354,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4043 u78 78) u126 126),(R (R Z7366 u46 46) u95 95),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),(R Z5678 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2917 57),(R Z6614 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4272,Z7633,(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),Z5024,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),(R (R (R Z5836 u109 109) u124 124) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,(R Z6790 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z607,(R Z4610 u124 124),Z607,Z607⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5178,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6114,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3566,(R Z6956 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3862,(R (R Z7224 u47 47) u75 75),(R u65 Z23 65)⟩,⟨Z908,(R Z4790 u78 78),Z908,Z908⟩,⟨Z1790,(R Z5407 u127 127),Z1790,Z1790⟩,⟨(R u117 Z2748 117),Z6422,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4112 u124 124),Z7428,(R u65 Z212 65)⟩,⟨Z1101,Z4912,Z1101,Z1101⟩,⟨Z1972,(R Z5718 u112 112),Z1972,Z1972⟩,⟨(R u121 Z2938 121),(R Z6678 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,(R Z4311 u127 127),(R Z7674 u46 46),Z387⟩,⟨(R u121 Z1270 121),(R Z5046 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2180 106),(R (R Z5866 u124 124) u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3376,(R Z6830 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4650 u112 112),Z654,Z654⟩,⟨(R Z1497 u95 95),Z5226,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2560,(R Z6178 u75 75),Z2560,Z2560⟩,⟨Z3620,(R Z7027 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R (R (R Z7287 u46 46) u47 47) u75 75),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z4824 u78 78) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),(R Z5540 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2786 117),(R Z6482 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4170,Z7466,(R Z275 u78 78)⟩,⟨Z1125,(R Z4936 u127 127),Z1125,Z1125⟩,⟨Z2013,(R (R Z5751 u124 124) u127 127),Z2013,Z2013⟩,⟨(R u121 Z2981 121),Z6733,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4478,(R Z7750 u46 46),(R u106 Z470 106)⟩,⟨Z1316,(R Z5080 u109 109),Z1316,Z1316⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨Z3425,(R (R Z6878 u46 46) u47 47),Z3425,Z3425⟩⟩,⟨⟨Z711,(R Z4706 u127 127),Z711,Z711⟩,⟨Z1531,(R Z5278 u112 112),Z1531,Z1531⟩,⟨Z2634,Z6238,Z2634,Z2634⟩,⟨Z3684,Z7071,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4014 u78 78),Z7332,(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R (R Z5570 u112 112) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6548,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z316,(R Z4222 u109 109),(R Z7518 u46 46),Z316⟩,⟨Z1165,(R Z4978 u127 127),Z1165,Z1165⟩,⟨Z2045,(R Z5809 u126 126),Z2045,Z2045⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6764,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4535,(R Z7799 u46 46),(R u4 Z561 4)⟩,⟨(R u91 Z1376 91),Z5139,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2261,Z6050,Z2261,Z2261⟩,⟨Z3493,Z6919,Z3493,Z3493⟩⟩,⟨⟨Z758,(R Z4746 u78 78),Z758,Z758⟩,⟨(R u96 Z1649 96),Z5329,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2680,Z6302,Z2680,Z2680⟩,⟨Z3738,Z7108,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R Z7173 u75 75),(R u1 Z10 1)⟩,⟨Z869,(R Z4773 u78 78),Z869,Z869⟩,⟨Z1744,(R Z5388 u126 126),Z1744,Z1744⟩,⟨(R u53 Z2735 53),(R Z6366 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4048 u78 78) u127 127),(R Z7388 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R (R Z4892 u78 78) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z5686 u109 109) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2922 57),Z6630,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4290,(R Z7643 u95 95),(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R (R Z5029 u109 109) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5842 u112 112) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3335,Z6798,Z3335,Z3335⟩⟩,⟨⟨Z619,(R Z4618 u127 127),Z619,Z619⟩,⟨Z1450,(R Z5186 u127 127),Z1450,Z1450⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6132,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3583,(R Z6978 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R (R Z7244 u46 46) u75 75),(R u65 Z27 65)⟩,⟨Z915,(R Z4794 u78 78),Z915,Z915⟩,⟨Z1802,(R (R Z5415 u124 124) u126 126),Z1802,Z1802⟩,⟨(R u117 Z2752 117),(R Z6438 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4120 u127 127),(R Z7440 u46 46),(R u65 Z219 65)⟩,⟨Z1108,(R Z4918 u124 124),Z1108,Z1108⟩,⟨Z1976,(R Z5723 u126 126),Z1976,Z1976⟩,⟨(R u121 Z2942 121),(R (R Z6692 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4396 u112 112),(R Z7683 u46 46),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5054 u124 124) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2185 106),Z5958,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3385,(R Z6839 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z660,(R (R Z4666 u112 112) u126 126),Z660,Z660⟩,⟨Z1505,Z5230,Z1505,Z1505⟩,⟨Z2582,(R Z6196 u75 75),Z2582,Z2582⟩,⟨Z3637,(R Z7043 u75 75),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3954,Z7297,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4841 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z5554,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),Z6502,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4186 u127 127),(R Z7476 u47 47),(R Z280 u78 78)⟩,⟨Z1129,(R Z4945 u112 112),Z1129,Z1129⟩,⟨Z2022,(R (R Z5793 u109 109) u124 124),Z2022,Z2022⟩,⟨(R u57 Z3001 57),Z6738,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4494,(R Z7760 u47 47),(R Z514 u27 27)⟩,⟨Z1326,(R Z5087 u127 127),Z1326,Z1326⟩,⟨Z2232,(R Z6014 u46 46),Z2232,Z2232⟩,⟨Z3441,Z6891,Z3441,Z3441⟩⟩,⟨⟨Z719,(R (R Z4730 u126 126) u127 127),Z719,Z719⟩,⟨Z1568,(R Z5283 u126 126),Z1568,Z1568⟩,⟨Z2647,(R Z6260 u95 95),Z2647,Z2647⟩,⟨Z3696,Z7077,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4023 u78 78) u112 112),Z7341,(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5578 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2897 120),(R Z6556 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z327,(R Z4242 u124 124),Z7526,Z327⟩,⟨(R Z1177 u95 95),(R Z5001 u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2054 u56 56),(R (R Z5817 u109 109) u112 112),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6770 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4546 u126 126),(R (R Z7843 u46 46) u47 47),(R u68 Z583 68)⟩,⟨(R u91 (R Z1391 u75 75) 91),Z5159,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨(R u106 Z2270 106),(R Z6066 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3500,(R Z6923 u95 95),Z3500,Z3500⟩⟩,⟨⟨Z773,(R Z4751 u78 78),Z773,Z773⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5335,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u120 Z2693 120),Z6312,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3758,(R Z7119 u95 95),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R (R Z7185 u47 47) u75 75),(R u1 Z14 1)⟩,⟨Z887,(R Z4778 u78 78),Z887,Z887⟩,⟨(R u106 Z1752 106),(R (R Z5394 u109 109) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2739 117),Z6382,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4068,(R Z7402 u95 95),(R u1 Z176 1)⟩,⟨Z1087,(R (R Z4897 u78 78) u127 127),Z1087,Z1087⟩,⟨Z1961,(R (R Z5691 u112 112) u126 126),Z1961,Z1961⟩,⟨(R u121 Z2930 121),(R Z6644 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4303 u124 124),Z7647,(R u68 Z367 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5034 u109 109) u126 126),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u106 Z2166 106),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3352,(R Z6803 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z639,(R (R Z4638 u109 109) u124 124),Z639,Z639⟩,⟨Z1471,Z5194,Z1471,Z1471⟩,⟨Z2507,Z6150,Z2507,Z2507⟩,⟨Z3591,(R Z6989 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R (R (R Z7261 u46 46) u75 75) u95 95),(R u65 Z31 65)⟩,⟨Z940,(R Z4814 u78 78),Z940,Z940⟩,⟨Z1813,(R Z5525 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2760 53),Z6456,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z248,Z4134,(R Z7449 u46 46),Z248⟩,⟨Z1115,Z4923,Z1115,Z1115⟩,⟨(R Z2001 u47 47),(R (R Z5730 u109 109) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2946,Z6715,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z431 65),Z4403,(R (R Z7701 u46 46) u95 95),(R u65 Z431 65)⟩,⟨Z1289,Z5064,Z1289,Z1289⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3412,(R Z6844 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z669,(R Z4682 u124 124),Z669,Z669⟩,⟨Z1509,Z5249,Z1509,Z1509⟩,⟨Z2601,(R Z6214 u75 75),Z2601,Z2601⟩,⟨Z3645,Z7056,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3982 u78 78),Z7301,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z4850 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),(R Z6518 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z291,Z4199,(R Z7484 u46 46),Z291⟩,⟨Z1138,(R Z4951 u127 127),Z1138,Z1138⟩,⟨Z2026,(R Z5797 u112 112),Z2026,Z2026⟩,⟨(R u57 Z3013 57),(R Z6744 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4507 u126 126),(R (R Z7778 u46 46) u95 95),(R Z519 u27 27)⟩,⟨Z1334,Z5110,Z1334,Z1334⟩,⟨(R Z2239 u75 75),Z6030,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3456,(R Z6901 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z740,(R Z4735 u78 78),Z740,Z740⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5290 u109 109) u126 126),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2659,Z6274,Z2659,Z2659⟩,⟨Z3725,Z7083,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4028 u78 78),(R Z7353 u95 95),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z4877 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5585 u124 124) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2901 120),(R Z6570 u95 95),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z332,(R Z4248 u126 126),(R (R Z7535 u46 46) u95 95),Z332⟩,⟨(R Z1181 u95 95),Z5006,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2060,(R (R (R Z5822 u109 109) u112 112) u127 127),Z2060,Z2060⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6776 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4550 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,(R (R Z5165 u109 109) u112 112),Z1409,Z1409⟩,⟨(R (R Z2316 u46 46) u47 47),Z6082,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3527,Z6930,Z3527,Z3527⟩⟩,⟨⟨(R Z784 u32 32),(R Z4757 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),Z5352,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2705 120),Z6326,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3763,(R Z7128 u95 95),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R (R Z7198 u46 46) u75 75),(R u1 Z18 1)⟩,⟨Z899,(R (R Z4783 u78 78) u127 127),Z899,Z899⟩,⟨Z1782,(R (R Z5400 u112 112) u124 124),Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z6402,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4093 u112 112),Z7413,(R u65 Z202 65)⟩,⟨Z1091,Z4904,Z1091,Z1091⟩,⟨Z1968,(R (R Z5705 u124 124) u126 126),Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R Z6662 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4307 u126 126),(R (R Z7656 u46 46) u95 95),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),(R (R Z5039 u112 112) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2176 106),(R Z5856 u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4645 u109 109) u127 127),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1479,(R Z5205 u124 124),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6170 u75 75),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,(R (R Z7006 u47 47) u95 95),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R (R Z7274 u46 46) u75 75),Z35⟩,⟨(R u91 Z948 91),(R (R Z4819 u78 78) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,(R Z5531 u127 127),Z1818,Z1818⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6470,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z254,Z4154,(R (R Z7458 u47 47) u95 95),Z254⟩,⟨Z1121,(R Z4930 u112 112),Z1121,Z1121⟩,⟨Z2007,(R (R Z5736 u112 112) u126 126),Z2007,Z2007⟩,⟨(R u57 Z2951 57),(R Z6722 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4415 u126 126),(R (R Z7737 u46 46) u95 95),(R Z462 u42 42)⟩,⟨Z1305,(R Z5071 u126 126),Z1305,Z1305⟩,⟨(R Z2212 u47 47),Z5990,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3418,(R (R Z6853 u47 47) u95 95),Z3418,Z3418⟩⟩,⟨⟨Z706,(R Z4692 u127 127),Z706,Z706⟩,⟨Z1519,(R Z5257 u127 127),Z1519,Z1519⟩,⟨Z2610,(R (R Z6224 u47 47) u75 75),Z2610,Z2610⟩,⟨Z3671,Z7063,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3988 u78 78),Z7310,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z4854 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R Z5565 u109 109) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),(R Z6536 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,Z4217,(R Z7508 u46 46),Z304⟩,⟨Z1152,Z4973,Z1152,Z1152⟩,⟨Z2030,(R Z5804 u124 124),Z2030,Z2030⟩,⟨Z3072,(R Z6749 u75 75),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R Z4522 u109 109),(R (R Z7788 u47 47) u95 95),(R u4 Z554 4)⟩,⟨Z1338,(R Z5131 u112 112),Z1338,Z1338⟩,⟨Z2247,Z6040,Z2247,Z2247⟩,⟨Z3472,(R Z6910 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R (R Z754 u75 75) u95 95),(R Z4742 u78 78),(R (R Z754 u75 75) u95 95),(R (R Z754 u75 75) u95 95)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5310 u124 124) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2666,(R Z6284 u47 47),Z2666,Z2666⟩,⟨Z3732,Z7090,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4039 u78 78) u124 124),(R Z7358 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u109 109),(R Z5661 u126 126),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z6594 u95 95),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4268,Z7568,(R u4 Z339 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5011 u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u120 Z2072 120),(R (R Z5829 u109 109) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6785,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z602,Z4598,Z602,Z602⟩,⟨(R Z1418 u27 27),(R (R Z5171 u109 109) u127 127),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2321 u47 47),Z6094,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3545,Z6940,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z4762 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,(R Z5362 u127 127),Z1718,Z1718⟩,⟨(R u53 Z2724 53),(R Z6338 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3784,Z7135,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R Z7159 u46 46),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4768 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),(R Z5382 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2729 53),Z6358,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4044 u78 78) u126 126),(R (R Z7367 u47 47) u95 95),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),(R Z5679 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),(R Z6618 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4281 u109 109),(R Z7639 u46 46),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),(R Z5026 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2102 57),(R (R (R Z5837 u109 109) u126 126) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,Z6791,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4612 u124 124),Z609,Z609⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5180 u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6118,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3570,(R Z6968 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7228 u75 75),(R u65 Z24 65)⟩,⟨Z911,(R (R Z4791 u78 78) u109 109),Z911,Z911⟩,⟨Z1796,(R Z5409 u124 124),Z1796,Z1796⟩,⟨(R u117 Z2749 117),Z6426,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4114 u126 126),Z7429,(R u65 Z213 65)⟩,⟨Z1103,(R Z4913 u109 109),Z1103,Z1103⟩,⟨Z1973,Z5719,Z1973,Z1973⟩,⟨(R u121 Z2939 121),(R Z6680 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R Z7675 u47 47),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5048 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2181 106),(R (R Z5868 u126 126) u127 127),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3378,Z6834,Z3378,Z3378⟩⟩,⟨⟨Z655,(R Z4654 u112 112),Z655,Z655⟩,⟨Z1498,(R Z5227 u109 109),Z1498,Z1498⟩,⟨Z2572,(R Z6182 u75 75),Z2572,Z2572⟩,⟨Z3632,(R (R Z7031 u46 46) u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3907,(R (R Z7290 u47 47) u75 75),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z961 91),(R (R Z4825 u78 78) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R Z5541 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2789 117),(R Z6484 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4178 u124 124),(R Z7470 u46 46),(R Z276 u78 78)⟩,⟨Z1126,Z4938,Z1126,Z1126⟩,⟨Z2016,(R (R Z5752 u126 126) u127 127),Z2016,Z2016⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6734,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4486 u112 112),(R Z7755 u46 46),(R u106 Z476 106)⟩,⟨Z1320,(R Z5081 u112 112),Z1320,Z1320⟩,⟨Z2221,Z6006,Z2221,Z2221⟩,⟨Z3427,Z6886,Z3427,Z3427⟩⟩,⟨⟨Z713,(R (R Z4722 u124 124) u126 126),Z713,Z713⟩,⟨(R u96 Z1537 96),Z5279,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2635,Z6242,Z2635,Z2635⟩,⟨Z3690,Z7072,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4016 u78 78),Z7333,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5571 u112 112) u127 127),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6550,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z317,(R Z4223 u109 109),Z7520,Z317⟩,⟨Z1167,Z4993,Z1167,Z1167⟩,⟨(R Z2051 u56 56),(R (R Z5814 u124 124) u126 126),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6767,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4542 u124 124),(R Z7823 u46 46),(R u4 Z563 4)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R Z5146 u126 126),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨(R Z2264 u42 42),Z6054,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3495,Z6920,Z3495,Z3495⟩⟩,⟨⟨Z760,(R (R Z4748 u78 78) u124 124),Z760,Z760⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5331,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2681,Z6304,Z2681,Z2681⟩,⟨Z3739,(R Z7114 u46 46),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R Z7178 u75 75),(R u1 Z11 1)⟩,⟨Z873,(R Z4775 u78 78),Z873,Z873⟩,⟨(R u106 Z1746 106),(R Z5389 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2736 53),Z6370,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4050,(R (R Z7392 u46 46) u47 47),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R (R Z4893 u78 78) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1955,(R Z5687 u112 112),Z1955,Z1955⟩,⟨(R u57 Z2926 57),Z6634,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4296,Z7644,(R u68 Z361 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5030 u109 109),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u121 Z2123 121),(R (R Z5844 u112 112) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z6800,Z3337,Z3337⟩⟩,⟨⟨Z620,(R (R Z4622 u109 109) u112 112),Z620,Z620⟩,⟨Z1459,(R (R Z5190 u124 124) u126 126),Z1459,Z1459⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6138,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3585,(R Z6979 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R (R Z7253 u46 46) u75 75),(R u65 Z28 65)⟩,⟨Z916,(R (R Z4796 u78 78) u124 124),Z916,Z916⟩,⟨Z1803,(R (R Z5416 u124 124) u127 127),Z1803,Z1803⟩,⟨Z2753,Z6442,Z2753,Z2753⟩⟩,⟨⟨Z225,Z4122,(R Z7441 u47 47),Z225⟩,⟨Z1110,(R Z4919 u126 126),Z1110,Z1110⟩,⟨Z1977,(R Z5724 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2943 121),(R Z6694 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R Z7688 u95 95),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5055 u124 124) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2186 106),(R Z5962 u75 75),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3386,Z6840,Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R Z4668 u112 112) u126 126),Z663,Z663⟩,⟨Z1506,(R Z5232 u124 124),Z1506,Z1506⟩,⟨Z2585,(R Z6202 u75 75),Z2585,Z2585⟩,⟨Z3641,(R Z7048 u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z3971 u127 127),(R Z7298 u95 95),Z88⟩,⟨(R u4 Z976 4),(R (R Z4846 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5556 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),Z6506,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,Z4190,Z7477,Z281⟩,⟨Z1134,Z4947,Z1134,Z1134⟩,⟨Z2023,(R (R Z5794 u109 109) u126 126),Z2023,Z2023⟩,⟨(R u57 Z3002 57),Z6740,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z515,(R Z4502 u124 124),(R (R Z7763 u46 46) u47 47),Z515⟩,⟨Z1328,Z5106,Z1328,Z1328⟩,⟨Z2236,(R Z6016 u46 46),Z2236,Z2236⟩,⟨Z3443,(R Z6892 u95 95),Z3443,Z3443⟩⟩,⟨⟨Z722,(R (R Z4732 u126 126) u127 127),Z722,Z722⟩,⟨Z1569,(R Z5284 u127 127),Z1569,Z1569⟩,⟨Z2648,Z6262,Z2648,Z2648⟩,⟨Z3718,(R Z7078 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4024 u78 78) u112 112),Z7343,(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R (R Z4874 u78 78) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),(R Z5579 u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2898 120),(R Z6558 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z328,(R Z4245 u126 126),(R Z7527 u46 46),Z328⟩,⟨Z1178,Z5003,Z1178,Z1178⟩,⟨(R Z2055 u56 56),(R (R Z5818 u109 109) u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6773,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4547 u126 126),(R Z7844 u46 46),(R u68 Z586 68)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),(R Z5162 u124 124),(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩,⟨(R u106 Z2272 106),Z6070,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3501,Z6927,Z3501,Z3501⟩⟩,⟨⟨(R Z779 u32 32),(R Z4752 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),(R Z5337 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2698 120),(R Z6314 u95 95),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3759,(R Z7124 u46 46),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R Z7191 u75 75),(R u1 Z15 1)⟩,⟨Z890,(R Z4779 u78 78),Z890,Z890⟩,⟨(R u106 Z1755 106),(R (R Z5395 u109 109) u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2740 117),(R Z6386 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4086,Z7406,(R u1 Z180 1)⟩,⟨Z1088,(R (R (R Z4901 u78 78) u124 124) u126 126),Z1088,Z1088⟩,⟨Z1963,(R (R Z5692 u112 112) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2931 121),Z6646,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4304 u124 124),(R Z7648 u46 46),(R u68 Z371 68)⟩,⟨Z1235,(R (R Z5035 u109 109) u127 127),Z1235,Z1235⟩,⟨(R u106 Z2173 106),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3353,(R Z6814 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4641 u109 109) u126 126),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1472,Z5199,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6154 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3594,Z6995,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R (R (R Z7262 u47 47) u75 75) u95 95),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R Z4815 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1814,Z5527,Z1814,Z1814⟩,⟨(R u53 Z2761 53),(R Z6458 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z249,Z4142,(R Z7450 u47 47),Z249⟩,⟨Z1116,Z4926,Z1116,Z1116⟩,⟨(R Z2003 u47 47),(R (R Z5731 u109 109) u127 127),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2947 57),Z6716,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z436 u75 75),Z4404,(R Z7723 u46 46),(R Z436 u75 75)⟩,⟨Z1299,(R Z5065 u109 109),Z1299,Z1299⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨Z3413,(R Z6845 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z673,(R Z4686 u126 126),Z673,Z673⟩,⟨Z1510,(R Z5250 u109 109),Z1510,Z1510⟩,⟨Z2602,(R (R Z6218 u46 46) u75 75),Z2602,Z2602⟩,⟨Z3647,Z7057,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3985 u78 78),Z7302,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4851 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5561 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6522 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z301,Z4206,(R Z7486 u47 47),Z301⟩,⟨Z1143,Z4970,Z1143,Z1143⟩,⟨Z2027,(R (R Z5799 u112 112) u124 124),Z2027,Z2027⟩,⟨(R u121 Z3039 121),(R Z6745 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,(R Z4510 u127 127),(R (R Z7783 u46 46) u95 95),Z546⟩,⟨Z1335,(R Z5113 u126 126),Z1335,Z1335⟩,⟨(R Z2240 u75 75),(R Z6034 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3469,(R Z6902 u75 75),Z3469,Z3469⟩⟩,⟨⟨Z746,(R Z4737 u78 78),Z746,Z746⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5291 u109 109) u127 127),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2660,(R Z6278 u46 46),Z2660,Z2660⟩,⟨Z3727,Z7085,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4031 u78 78),Z7354,(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R (R Z5586 u126 126) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z6582 u95 95),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z333,(R Z4250 u127 127),(R (R Z7536 u47 47) u95 95),Z333⟩,⟨Z1182,Z5007,Z1182,Z1182⟩,⟨(R u120 Z2062 120),(R Z5823 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3183 u46 46),Z6781,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4551 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,(R Z5166 u109 109),Z1410,Z1410⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6086 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3531,Z6933,Z3531,Z3531⟩⟩,⟨⟨(R u96 Z790 96),(R Z4759 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),(R Z5355 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u124 124),Z6330,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3775,Z7129,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R (R Z7199 u47 47) u75 75),(R u65 Z20 65)⟩,⟨Z901,(R Z4785 u78 78),Z901,Z901⟩,⟨Z1787,(R (R Z5401 u112 112) u126 126),Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z6410,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4102,(R Z7419 u46 46),(R u65 Z206 65)⟩,⟨Z1093,Z4905,Z1093,Z1093⟩,⟨Z1969,(R (R Z5706 u124 124) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2935 121),(R Z6664 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4308 u126 126),(R (R Z7657 u47 47) u95 95),(R u68 Z378 68)⟩,⟨(R u57 Z1254 57),(R (R Z5040 u112 112) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2177 106),(R (R Z5860 u124 124) u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3372,(R Z6825 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4646 u109 109) u127 127),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,(R Z5206 u126 126),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6172 u75 75),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3610,(R Z7018 u46 46),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R (R Z7275 u47 47) u75 75),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z952 91),(R Z4820 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1822 4),Z5533,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6474,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z258,(R Z4158 u109 109),Z7461,Z258⟩,⟨Z1122,Z4932,Z1122,Z1122⟩,⟨Z2008,(R (R Z5737 u112 112) u127 127),Z2008,Z2008⟩,⟨(R u57 Z2953 57),Z6725,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4416 u126 126),(R (R Z7738 u47 47) u95 95),(R Z464 u42 42)⟩,⟨Z1310,Z5074,Z1310,Z1310⟩,⟨(R Z2214 u47 47),Z5992,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3420,(R Z6865 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z707,(R Z4698 u124 124),Z707,Z707⟩,⟨Z1520,Z5259,Z1520,Z1520⟩,⟨Z2611,(R Z6226 u75 75),Z2611,Z2611⟩,⟨Z3675,(R Z7064 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4004 u78 78),(R Z7316 u46 46),(R u4 Z143 4)⟩,⟨(R u4 Z990 4),(R (R Z4856 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z5566 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),Z6538,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z306,Z4218,(R Z7509 u47 47),Z306⟩,⟨Z1158,Z4974,Z1158,Z1158⟩,⟨Z2032,(R Z5805 u126 126),Z2032,Z2032⟩,⟨(R Z3073 u64 64),(R Z6753 u75 75),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4526 u112 112),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u4 Z555 4)⟩,⟨Z1339,(R Z5135 u124 124),Z1339,Z1339⟩,⟨Z2248,Z6042,Z2248,Z2248⟩,⟨Z3488,(R (R Z6913 u46 46) u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4743 u78 78) u109 109),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u96 Z1646 96),(R (R Z5311 u124 124) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3733,(R Z7091 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4040 u78 78) u124 124),(R Z7359 u47 47),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R (R Z4883 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z5672 u109 109),Z1924,Z1924⟩,⟨(R u120 Z2908 120),Z6602,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4269,(R Z7575 u47 47),(R u4 Z340 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5021 u109 109),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2078 u112 112),(R (R Z5830 u109 109) u126 126),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6787,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z603,Z4600,Z603,Z603⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5175 u112 112) u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R Z6102 u75 75),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3546,(R Z6942 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4763 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5364,Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z6340 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3786,(R (R Z7141 u46 46) u95 95),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R Z7163 u46 46),(R u1 Z8 1)⟩,⟨Z859,(R Z4770 u78 78),Z859,Z859⟩,⟨Z1739,(R Z5383 u112 112),Z1739,Z1739⟩,⟨(R u53 Z2731 53),Z6362,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4046 u78 78) u127 127),(R Z7379 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),(R Z4889 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),(R (R Z5680 u109 109) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6620 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4282 u109 109),(R Z7640 u47 47),(R u4 Z351 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5027 u126 126),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5840 u112 112) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3327,Z6796,Z3327,Z3327⟩⟩,⟨⟨Z615,(R Z4614 u126 126),Z615,Z615⟩,⟨(R u96 Z1431 96),(R Z5181 u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6126,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3581,Z6972,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R (R Z7234 u46 46) u75 75),(R u65 Z25 65)⟩,⟨Z913,(R (R Z4792 u78 78) u112 112),Z913,Z913⟩,⟨Z1797,(R Z5410 u126 126),Z1797,Z1797⟩,⟨(R u117 Z2750 117),Z6430,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4116 u126 126),(R Z7430 u46 46),(R u65 Z214 65)⟩,⟨Z1105,(R Z4914 u112 112),Z1105,Z1105⟩,⟨Z1974,Z5720,Z1974,Z1974⟩,⟨(R u121 Z2940 121),Z6682,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4378,(R Z7678 u46 46),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5049 u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2183 106),(R (R (R Z5872 u124 124) u126 126) u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3382,(R Z6835 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z657,(R (R Z4662 u112 112) u124 124),Z657,Z657⟩,⟨(R Z1499 u95 95),(R Z5228 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2576,(R Z6186 u75 75),Z2576,Z2576⟩,⟨Z3633,(R Z7038 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3919,Z7295,(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R Z4838 u78 78),Z966,Z966⟩,⟨(R u4 Z1833 4),(R Z5551 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,Z6486,Z2806,Z2806⟩⟩,⟨⟨Z277,(R Z4182 u126 126),Z7472,Z277⟩,⟨Z1127,Z4941,Z1127,Z1127⟩,⟨Z2018,(R (R Z5789 u109 109) u112 112),Z2018,Z2018⟩,⟨Z2999,Z6736,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z482 106),Z4490,(R Z7756 u47 47),(R u106 Z482 106)⟩,⟨Z1322,(R Z5085 u124 124),Z1322,Z1322⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨Z3428,Z6887,Z3428,Z3428⟩⟩,⟨⟨Z716,(R (R Z4724 u124 124) u126 126),Z716,Z716⟩,⟨(R (R Z1551 u78 78) u126 126),Z5280,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2639,Z6254,Z2639,Z2639⟩,⟨Z3691,Z7074,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4018 u78 78) u109 109),Z7338,(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z4870 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5572,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2895 120),Z6552,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z321,Z4230,(R Z7522 u95 95),Z321⟩,⟨Z1174,(R Z4995 u112 112),Z1174,Z1174⟩,⟨Z2052,(R (R Z5815 u124 124) u127 127),Z2052,Z2052⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6768,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4544 u124 124),(R (R Z7837 u46 46) u47 47),(R u4 Z564 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5157 u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2266 u42 42),Z6058,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3496,Z6921,Z3496,Z3496⟩⟩,⟨⟨Z762,(R (R Z4749 u78 78) u126 126),Z762,Z762⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5332 u109 109),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2689 u56 56),Z6306,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3741,(R Z7115 u47 47),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R (R Z7179 u75 75) u95 95),(R u1 Z12 1)⟩,⟨Z882,(R (R Z4776 u78 78) u109 109),Z882,Z882⟩,⟨(R u106 Z1749 106),(R (R Z5390 u109 109) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2737 117),Z6374,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4052,Z7399,(R u68 Z174 68)⟩,⟨Z1070,(R (R Z4895 u78 78) u124 124),Z1070,Z1070⟩,⟨Z1957,(R Z5688 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2928 57),(R Z6638 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4301 u124 124),Z7645,(R u68 Z365 68)⟩,⟨(R u120 Z1224 120),(R Z5031 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2125 121),(R (R Z5845 u112 112) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z6801,Z3341,Z3341⟩⟩,⟨⟨Z621,(R Z4626 u109 109),Z621,Z621⟩,⟨Z1469,(R (R Z5191 u124 124) u127 127),Z1469,Z1469⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6142,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3586,Z6982,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R (R Z7254 u47 47) u75 75),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4797 u78 78) u126 126),Z917,Z917⟩,⟨Z1805,(R (R Z5417 u126 126) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z228,Z4124,Z7445,Z228⟩,⟨Z1113,(R Z4920 u127 127),Z1113,Z1113⟩,⟨Z1984,(R (R Z5725 u109 109) u112 112),Z1984,Z1984⟩,⟨(R u121 Z2944 121),(R Z6702 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4401,(R Z7693 u46 46),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5056 u126 126) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2187 106),Z5966,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3388,Z6842,Z3388,Z3388⟩⟩,⟨⟨Z664,Z4674,Z664,Z664⟩,⟨Z1507,(R Z5233 u126 126),Z1507,Z1507⟩,⟨Z2599,(R Z6206 u75 75),Z2599,Z2599⟩,⟨Z3642,(R (R Z7049 u46 46) u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3976 u78 78),Z7299,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4847 u78 78) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z5557 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),Z6510,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z289,Z4197,(R Z7479 u46 46),Z289⟩,⟨Z1135,(R Z4949 u124 124),Z1135,Z1135⟩,⟨Z2024,(R (R Z5795 u109 109) u127 127),Z2024,Z2024⟩,⟨(R u57 Z3010 57),Z6742,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4505 u126 126),(R (R Z7772 u46 46) u95 95),(R Z517 u27 27)⟩,⟨Z1329,(R Z5108 u112 112),Z1329,Z1329⟩,⟨(R Z2237 u75 75),(R Z6018 u47 47),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3445,(R Z6897 u46 46),Z3445,Z3445⟩⟩,⟨⟨Z733,(R Z4733 u78 78),Z733,Z733⟩,⟨Z1573,(R (R Z5285 u109 109) u112 112),Z1573,Z1573⟩,⟨Z2649,Z6266,Z2649,Z2649⟩,⟨Z3719,(R Z7079 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4026 u78 78),(R Z7344 u95 95),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R (R Z4875 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R Z5580 u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z6560 u47 47),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z329,(R Z4246 u126 126),(R Z7528 u47 47),Z329⟩,⟨(R Z1179 u95 95),(R Z5004 u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2056 u56 56),(R (R (R Z5820 u109 109) u112 112) u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3180 u64 64),Z6774,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4548 u126 126),(R (R Z7849 u46 46) u47 47),(R u68 Z587 68)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),(R Z5163 u126 126),(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6074,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3503,(R Z6928 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z780,(R Z4754 u78 78),Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z5338 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2699 120),Z6318,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3760,(R Z7125 u47 47),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R (R Z7193 u75 75) u95 95),(R u1 Z16 1)⟩,⟨Z895,(R (R Z4781 u78 78) u124 124),Z895,Z895⟩,⟨Z1761,(R (R Z5396 u109 109) u127 127),Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z6390 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4090 u109 109),(R Z7407 u46 46),(R u1 Z181 1)⟩,⟨Z1089,(R (R (R Z4902 u78 78) u124 124) u127 127),Z1089,Z1089⟩,⟨Z1965,(R Z5697 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2932 121),Z6654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4305 u126 126),(R Z7649 u47 47),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5036 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),(R Z5854 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4642 u109 109) u126 126),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1473,(R Z5200 u109 109),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6160 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3595,(R Z6997 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7265 u75 75),(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R Z4817 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1815,(R Z5529 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2762 53),Z6462,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z250,Z4143,Z7451,Z250⟩,⟨Z1118,Z4928,Z1118,Z1118⟩,⟨Z2004,(R Z5733 u112 112),Z2004,Z2004⟩,⟨(R u57 Z2948 57),Z6719,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R Z4413 u126 126),(R (R Z7727 u46 46) u47 47),Z440⟩,⟨Z1300,(R Z5066 u112 112),Z1300,Z1300⟩,⟨Z2204,Z5982,Z2204,Z2204⟩,⟨Z3415,Z6846,Z3415,Z3415⟩⟩,⟨⟨(R Z678 u46 46),(R Z4688 u126 126),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1517,(R Z5251 u112 112),Z1517,Z1517⟩,⟨Z2607,(R (R Z6220 u46 46) u75 75),Z2607,Z2607⟩,⟨Z3649,Z7058,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3986 u78 78),(R Z7303 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4852 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R Z5563 u109 109) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6524 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z302,Z4210,Z7501,Z302⟩,⟨Z1146,(R Z4971 u109 109),Z1146,Z1146⟩,⟨Z2028,(R (R Z5800 u112 112) u126 126),Z2028,Z2028⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6746,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4518,(R (R Z7784 u47 47) u95 95),(R u4 Z548 4)⟩,⟨Z1336,(R Z5114 u127 127),Z1336,Z1336⟩,⟨(R Z2241 u75 75),(R Z6036 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3470,(R Z6907 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R (R Z752 u75 75) u95 95),(R Z4739 u78 78),(R (R Z752 u75 75) u95 95),(R (R Z752 u75 75) u95 95)⟩,⟨(R u96 Z1643 96),(R (R Z5295 u112 112) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2661,(R Z6280 u46 46),Z2661,Z2661⟩,⟨Z3729,(R Z7086 u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4032 u78 78),Z7355,(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),Z5654,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u128 (R u120 Z2903 120) 128),(R (R Z6588 u46 46) u95 95),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z334,Z4258,(R (R Z7561 u46 46) u47 47),Z334⟩,⟨(R Z1203 u32 32),(R Z5009 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u120 Z2066 120),(R (R Z5826 u109 109) u126 126),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6782,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z595 u75 75),(R Z4590 u109 109),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5169 u109 109) u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6088 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3534,Z6934,Z3534,Z3534⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4760 u78 78) u109 109),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1706,(R Z5356 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z6334 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3778,(R Z7133 u46 46),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R (R Z7212 u47 47) u75 75),(R u65 Z21 65)⟩,⟨Z903,(R Z4787 u78 78),Z903,Z903⟩,⟨Z1788,(R (R Z5402 u112 112) u127 127),Z1788,Z1788⟩,⟨(R u117 Z2745 117),(R Z6414 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4104,(R Z7420 u47 47),(R u65 Z207 65)⟩,⟨Z1098,Z4907,Z1098,Z1098⟩,⟨Z1970,(R (R Z5707 u126 126) u127 127),Z1970,Z1970⟩,⟨(R u121 Z2936 121),Z6666,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4309 u127 127),Z7662,(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5041 u112 112) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2178 106),(R (R Z5861 u124 124) u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3373,(R Z6826 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4647 u109 109) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1495 u95 95),Z5223,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6174 u75 75),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3611,(R Z7023 u46 46),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R (R Z7279 u46 46) u75 75),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z954 91),(R Z4821 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),(R Z5535 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6478 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z264,Z4166,(R Z7464 u46 46),Z264⟩,⟨Z1123,(R Z4934 u124 124),Z1123,Z1123⟩,⟨Z2010,(R Z5744 u124 124),Z2010,Z2010⟩,⟨(R u57 Z2955 57),(R Z6727 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4418 u127 127),(R Z7739 u95 95),(R Z466 u42 42)⟩,⟨Z1311,Z5076,Z1311,Z1311⟩,⟨Z2216,(R Z5994 u95 95),Z2216,Z2216⟩,⟨Z3422,(R Z6870 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z708,(R Z4702 u126 126),Z708,Z708⟩,⟨(R u96 Z1527 96),(R Z5265 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2613,Z6234,Z2613,Z2613⟩,⟨Z3682,(R Z7065 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4006 u78 78),(R Z7323 u95 95),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R (R Z4857 u78 78) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5567 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2848 117),Z6540,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z310,Z4219,Z7510,Z310⟩,⟨Z1161,(R Z4976 u124 124),Z1161,Z1161⟩,⟨Z2039,(R Z5806 u127 127),Z2039,Z2039⟩,⟨(R Z3074 u64 64),(R (R Z6760 u46 46) u75 75),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4530,(R (R Z7792 u46 46) u95 95),(R u4 Z557 4)⟩,⟨Z1340,(R Z5136 u126 126),Z1340,Z1340⟩,⟨Z2249,Z6044,Z2249,Z2249⟩,⟨Z3489,(R (R Z6914 u47 47) u75 75),Z3489,Z3489⟩⟩,⟨⟨(R (R Z756 u75 75) u95 95),(R (R Z4744 u78 78) u112 112),(R (R Z756 u75 75) u95 95),(R (R Z756 u75 75) u95 95)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5312 u126 126) u127 127),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2670,Z6294,Z2670,Z2670⟩,⟨Z3735,(R Z7098 u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4041 u78 78) u126 126),Z7360,(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R Z5673 u112 112),Z1931,Z1931⟩,⟨(R u57 Z2914 57),Z6606,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4270,Z7576,(R u4 Z341 4)⟩,⟨(R u96 Z1210 96),(R Z5022 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,(R (R Z5831 u109 109) u127 127),Z2083,Z2083⟩,⟨(R Z3237 u47 47),Z6788,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z605,Z4602,Z605,Z605⟩,⟨(R Z1420 u32 32),(R (R Z5176 u112 112) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2445,Z6106,Z2445,Z2445⟩,⟨Z3547,(R Z6943 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4765 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z5370 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),Z6342,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3787,(R (R Z7142 u47 47) u95 95),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35228 ok35228)
