import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33526 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8117396136133673811988) (lf 286725)) (node (lf 86441664369572064459407374) (lf 100060658843676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (node (lf 105784551419033653416149022) (lf 1022405086678351898) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1812045835) (lf 3522875) (lf 8117315074638915878938) (lf 1812045835)) (node (lf 88859811120685952419553286) (lf 774706004842872862) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 17046683724) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 104460249186366) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570224147) (lf 3473779) (lf 8117540257918819696672) (lf 5570224147)) (node (lf 90673421238059478307602444) (lf 9372062969021915398174) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15034073288) (lf 1135026961187029068) (lf 15034073288) (lf 15034073288)) (node (lf 16040714415) (lf 6789194529629104635916) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576596) (lf 15033491552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286629) (lf 9371909855430677545006) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117012018962432152) (lf 9372081014206750490710) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1040507) (lf 7010555459613533536270) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3211553) (lf 8117459186528457113620) (lf 1204363)) (node (lf 1318945) (lf 15301640220) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 9150620988537844842550) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272225) (lf 1022418281220735008) (lf 15101272225) (lf 15101272225))) (node (node (lf 42333143965709) (lf 3440975) (lf 8560136011600552755226) (lf 42333143965709)) (node (lf 2751782949) (lf 9371783745845017919518) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 16643981396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 7231763265011608305676) (lf 811083) (lf 811083))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 8117540261217354580006) (lf 83417800140907063963435012)) (node (lf 26941189316623) (lf 11543642156) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 963883577471844430) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8117423153333391573004) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621706) (lf 139647037456460) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 93696104730988573316399126) (lf 102262098051124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 1135033558256975974) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548160517701820) (lf 5903633724897170210836) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 122887) (lf 3440941) (lf 7010483406417541988374) (lf 122887)) (node (lf 123156108132496) (lf 1144027563506122780) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015642808479) (lf 1008908577555447866) (lf 105015642808479) (lf 105015642808479)) (node (lf 134705812644005) (lf 1022438072698765348) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 96217938911371) (lf 3391835) (lf 6494001599448057430048) (lf 96217938911371)) (node (lf 15637749925) (lf 1116979577060163614) (lf 15637749925) (lf 15637749925)) (node (lf 1777865) (lf 139652607492186) (lf 1777865) (lf 1777865)) (node (lf 9224444023323630321834) (lf 5903633720499123699724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118208171548823) (lf 10604306462) (lf 8560145035292481929272) (lf 118208171548823)) (node (lf 131404458745999) (lf 100067235512366) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775720983) (lf 117655261069396) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 8117234003248553295886) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 123154228707424) (lf 51129505521677) (lf 51129505521677)) (node (lf 31339772813337) (lf 123151745384500) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 1022435872064864268) (lf 53332555702301) (lf 53332555702301)) (node (lf 8523817073) (lf 8559982885914686996500) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1253511) (lf 3506485) (lf 8117459187627968741398) (lf 1253511)) (node (lf 88255274378863047984037892) (lf 1135030259721961500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 1071984270166999206) (lf 1022421581366280248) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 9731956877) (lf 3424615) (lf 7010609512704666730528) (lf 9731956877)) (node (lf 11745452195) (lf 963857189192777758) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 16643981424) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 1105972) (lf 990895278423507004) (lf 2214797333)) (node (lf 797232803100295312) (lf 11677859886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106603593) (lf 139646433362004) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440295513) (lf 7231817309306648477710) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636831121431) (lf 94561490010140) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665754) (lf 123152819290164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 1022418280415428628) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 7231970434992514236436) (lf 548875)) (node (lf 88521357582479) (lf 12482723868) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 12214730806) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 1022418280818081818) (lf 6510338141) (lf 6510338141))) (node (node (lf 10403029131) (lf 3195205) (lf 8117360110635189665818) (lf 10403029131)) (node (lf 127005338443943) (lf 8264925058224903012382) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 123159127523406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 1022438074846249028) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3449251) (lf 1044923081460269088) (lf 14161191059)) (node (lf 103915728511117) (lf 1008900880973856812) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159128375440) (lf 139646433361996) (lf 123159128375440) (lf 123159128375440)) (node (lf 958563) (lf 8117360102938608271372) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 1089648) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025198314593337380) (lf 1035923579323858990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52233044189211) (lf 9150612001129799385178) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 828740403070435342) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3178789) (lf 990873288190951444) (lf 1597587)) (node (lf 53328528777233) (lf 16912449564) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705567) (lf 12482871354) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875))) (node (node (lf 81000834017453136398098436) (lf 3424597) (lf 8117450182627737239578) (lf 81000834017453136398098436)) (node (lf 3288670245) (lf 117658348077086) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 123159664394326) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 5682263784414951669772) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 3539327) (lf 7969840213335401267248) (lf 83572884127876)) (node (lf 91276186993368266130636814) (lf 1008900880974053420) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51133264076821) (lf 8265123242996786741326) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 882782499087351820) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 125353251864660) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015777091735) (lf 13825065012) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555817037) (lf 124805710831654) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523800671) (lf 8117243013746342936596) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1171591) (lf 3408175) (lf 720658410059857942) (lf 1171591)) (node (lf 2617548835) (lf 136347495596060) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 9298086856935755857978) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003074085041039229092) (lf 1022420480646676518) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6420178585566483398790) (lf 3539291) (lf 8117315077937450762272) (lf 6420178585566483398790)) (node (lf 8560118009301034123428) (lf 7896134291938117009438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 136354475212896) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 675616916227932172) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782145171) (lf 94561490010119) (lf 8117540271112959230008) (lf 118209782145171)) (node (lf 8781505959783715651726) (lf 102266258800686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 1026940568519524436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 6493929531958414721038) (lf 8523817079) (lf 8523817079))) (node (node (lf 51131384569877) (lf 139646903238768) (lf 51131384569877) (lf 51131384569877)) (node (lf 11511308765289750265880) (lf 1135020364117164084) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556701) (lf 124803965763596) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389599329) (lf 6789122476433113088020) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1253509) (lf 3424567) (lf 1044917583902130198) (lf 1253509)) (node (lf 125905692565667) (lf 1117018059967332380) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715075) (lf 9372062984415078187066) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454243941) (lf 990893079735795768) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 3359083) (lf 846764697184600096) (lf 10805715085)) (node (lf 12550758539) (lf 981871587702292510) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339945998) (lf 139654620758136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 7969714092754625363980) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 125353251864628) (lf 990899676470018116) (lf 5972959257)) (node (lf 97318323159184) (lf 95665028431918) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526963769429) (lf 981902374027870294) (lf 66526963769429) (lf 66526963769429)) (node (lf 8120901689) (lf 6789122473134578204686) (lf 8120901689) (lf 8120901689))) (node (node (lf 52231030448159) (lf 1135001672419213340) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559987) (lf 1135033558256894004) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332689936415) (lf 1022424877485293588) (lf 53332689936415) (lf 53332689936415)) (node (lf 3178765) (lf 6789194534027151147028) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 846758100114833428) (lf 1138821)) (node (lf 105014032031895) (lf 1135009369000722460) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810909) (lf 927841584434233398) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338081) (lf 1022424877887946778) (lf 6510338081) (lf 6510338081))) (node (node (lf 11476787339) (lf 3260743) (lf 7010591495007622332442) (lf 11476787339)) (node (lf 127005875298467) (lf 86868935213086) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 138552290541646) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1044959922616074328) (lf 909421) (lf 909421))) (node (node (lf 12013756563) (lf 3391869) (lf 8560081973902582349860) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 11543347244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 981897974504915022) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8117396131735627300876) (lf 974931) (lf 974931))) (node (node (lf 102815008776331) (lf 16912523388) (lf 102815008776331) (lf 102815008776331)) (node (lf 93091568025198314593222676) (lf 9372080992216517935150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357895706) (lf 9371972933313251541088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566525) (lf 8560136005003482988558) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 106501) (lf 3309861) (lf 6936669408524805292054) (lf 106501)) (node (lf 10625756950164884652048) (lf 7516815388) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216607263) (lf 119859250413626) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 124805307940896) (lf 1859747) (lf 1859747))) (node (node (lf 94567664820356) (lf 3424599) (lf 990876586725834778) (lf 94567664820356)) (node (lf 7046832169) (lf 126454441230366) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 138552827412566) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 6789068428839538032652) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 229381) (lf 8117423173124600873008) (lf 1237015)) (node (lf 97318524510351) (lf 9150566939844758159404) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632900) (lf 1008919573745631310) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131109) (lf 8560280119092047478796) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 1008923973335646294) (lf 51129237069845) (lf 51129237069845)) (node (lf 100617327796375) (lf 15033172020) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 1022398488668962828) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114808558) (lf 6493947549655459119124) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 598023) (lf 3178801) (lf 828744801116946454) (lf 598023)) (node (lf 11476983971) (lf 1008923970718318620) (lf 11476983971) (lf 11476983971)) (node (lf 1144019320927797406) (lf 1116994970223018042) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 57731273252903) (lf 846773493613166640) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842271574514024582) (lf 3440993) (lf 8117360113933724549152) (lf 7600842271574514024582)) (node (lf 3154468899) (lf 9298086841542593069086) (lf 3154468899) (lf 3154468899)) (node (lf 13893197963) (lf 15301738596) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 6789095450437302304780) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 981879285692973100) (lf 7969876248729490063420) (lf 7896026202252887867526)) (node (lf 62125695688749) (lf 11677564974) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 123152819290196) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 7305586271203111387150) (lf 8523800679) (lf 8523800679))) (node (node (lf 85837127663780156267462668) (lf 927828389891653660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717040758936) (lf 7516880948) (lf 101717040758936) (lf 101717040758936)) (node (lf 138553499295962) (lf 1022420479036063758) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260675) (lf 7969714097152671875092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384593) (lf 3227961) (lf 6936696432321592819738) (lf 1384593)) (node (lf 1026915284114751620) (lf 1144040757645852700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042054213) (lf 14362001484) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 1022421581634715708) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1319057) (lf 3539307) (lf 7969849211738563002400) (lf 1319057)) (node (lf 33538393350181) (lf 1008893185466564638) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 119852807913548) (lf 16040714439) (lf 16040714439)) (node (lf 8523735119) (lf 6493992581253686394892) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 622597) (lf 990910671586295896) (lf 12416393367)) (node (lf 3557187619) (lf 8265069182209072152622) (lf 3557187619) (lf 3557187619)) (node (lf 123709622509721) (lf 1008923971792142422) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 8117288046444081840142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696870927) (lf 102258474123292) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276699) (lf 1144050653250650164) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 1022438071625023508) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293453) (lf 7969786154746709934100) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8560145015501272629268) (lf 1138823)) (node (lf 855771900802187414) (lf 688156) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16912982202) (lf 1008906379606097974) (lf 16912982202) (lf 16912982202)) (node (lf 12986944728738600517664) (lf 137999044821018) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7305757414586021543962) (lf 7453250302387237781643)) (node (lf 8486322021408760414342) (lf 819741999237611550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023109831) (lf 15033172052) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 5460875833932270125068) (lf 892971) (lf 892971))) (node (node (lf 29139004465171) (lf 3506557) (lf 6789194543922755797030) (lf 29139004465171)) (node (lf 8707709976289488437388) (lf 119858310889516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 1135020364117213262) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 7969840193544191967244) (lf 679987) (lf 679987))) (node (node (lf 120409073868939) (lf 17046683655) (lf 120409073868939) (lf 120409073868939)) (node (lf 31339772698647) (lf 1116992771199516724) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 1144037459111051360) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 8560181040999756775438) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1155205) (lf 3260711) (lf 8559982887014198624278) (lf 1155205)) (node (lf 123705863954577) (lf 963883575726948380) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866551) (lf 12483166266) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280644) (lf 1022420480512458788) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81604190059559036492267526) (lf 3227993) (lf 7231862355198526914592) (lf 81604190059559036492267526)) (node (lf 12416524455) (lf 139648580960286) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 126458467762266) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 7969660049559096819724) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 8926101532) (lf 8560280138883256778800) (lf 84023517546404981246148614)) (node (lf 105015240155279) (lf 11677368366) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726246480931749908) (lf 1144027563506401358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 6493920524759159963662) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 1144031962157006934) (lf 18143888187405) (lf 18143888187405)) (node (lf 855785096552431766) (lf 16643981364) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 68725718605853) (lf 792710506875322380) (lf 68725718605853) (lf 68725718605853)) (node (lf 140204511707326) (lf 7231817312605183361044) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598041) (lf 3309873) (lf 846759199626461206) (lf 598041)) (node (lf 1351717) (lf 119854284357660) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9371909862027747311674) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 96763667791920) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473615) (lf 3424613) (lf 7969822190140798730272) (lf 3288473615)) (node (lf 11745468587) (lf 1134993975838146590) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 15435956326) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 8117261023746805940236) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 11678031918) (lf 8117459208518689669180) (lf 1677910037)) (node (lf 11216124826914795094032) (lf 119858445107246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118761685827734) (lf 1144039658134208596) (lf 118761685827734) (lf 118761685827734)) (node (lf 7986798647) (lf 8559964868217642598414) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022454287) (lf 86868935032860) (lf 18144022454287) (lf 18144022454287)) (node (lf 1116994424628641944) (lf 1144031961552699444) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332690034775) (lf 1022405086275698708) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646761) (lf 3391803) (lf 720660609083113498) (lf 1646761)) (node (lf 56628540203047) (lf 1135043453861691420) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 15435874380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 103360737558588) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3482023) (lf 8117450185926272122912) (lf 1812111379)) (node (lf 90671650296583557193433100) (lf 9298194927933650157598) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532684431) (lf 139646433132620) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 738667311011233804) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 1106004) (lf 14563877013) (lf 14563877013)) (node (lf 12282388627) (lf 1135002771931168814) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 9371981935014948159574) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905573990584) (lf 7305649321597894688782) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 52228882882575) (lf 7516618780) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150619963546) (lf 9150422830154240180278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 1022401787874983958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 6936804515414115024916) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 828743701605318676) (lf 155655)) (node (lf 88521357615255) (lf 100061195714588) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 119858981978166) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 1022407285701640218) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 2885787659) (lf 3244351) (lf 747682206847385626) (lf 2885787659)) (node (lf 96218610196643) (lf 9150359766565317345310) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 13825114190) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899561) (lf 1044959920871243838) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3506547) (lf 972865486751203360) (lf 10134659219)) (node (lf 103915728511147) (lf 9372080983420424912926) (lf 103915728511147) (lf 103915728511147)) (node (lf 123159128375440) (lf 1144037459110920268) (lf 123159128375440) (lf 123159128375440)) (node (lf 7584194609) (lf 6936768482219049484300) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269787) (lf 15301910628) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 9371927869829187059758) (lf 33538930286613) (lf 33538930286613)) (node (lf 9150593986187843141784) (lf 1008926170815397978) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007707) (lf 792711606051405838) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335435) (lf 3244321) (lf 8117540251321749930004) (lf 1335435)) (node (lf 18144022470673) (lf 15435874332) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705591) (lf 1144014369366868022) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709823844512) (lf 1022420480244023328) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 42334217805837) (lf 3457359) (lf 8117423161029972967450) (lf 42334217805837)) (node (lf 3288670247) (lf 10603823134) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 16912449620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 7969633027961332547596) (lf 811051) (lf 811051))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 828759094768107568) (lf 83418980732527781374738436)) (node (lf 34637904994319) (lf 136350985551916) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380672499858) (lf 9150548944137946316878) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 855760901323079692) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 963883579015348302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091763) (lf 1135009369000722484) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 1144040757645934694) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9335178535360133824700) (lf 6493929535256949604372) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 188423) (lf 3457325) (lf 7305631311597431685142) (lf 188423)) (node (lf 1008894837821472912) (lf 119852807913500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833775) (lf 1144016568389828666) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108474179749) (lf 1044959919126413348) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113810124955787) (lf 3440987) (lf 6789149504627947126816) (lf 113810124955787)) (node (lf 12416589993) (lf 1134993975838081054) (lf 12416589993) (lf 12416589993)) (node (lf 1908937) (lf 125359358771296) (lf 1908937) (lf 1908937)) (node (lf 1941613) (lf 6936651388628737638412) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 86870344990750) (lf 7969876246530466807864) (lf 118209782161559)) (node (lf 7010555477762724118670) (lf 819750797209681966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1117010363385823316) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 666610816484802574) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384602653) (lf 123154362925152) (lf 51131384602653) (lf 51131384602653)) (node (lf 66524279136309) (lf 139646433067060) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 1022438071088152588) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523817057) (lf 6051252713483388846100) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1384583) (lf 3522869) (lf 8117540252421261557782) (lf 1384583)) (node (lf 88255274414891845003001860) (lf 1144037459110920220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044962122311188646) (lf 1022424879901212728) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10805715087) (lf 3457383) (lf 7231970441589584003104) (lf 10805715087)) (node (lf 12550791339) (lf 9298122870339612098590) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 16912449648) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 6789122472035066576908) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 8926101556) (lf 882809986878046270) (lf 3825410069)) (node (lf 97318457409704) (lf 136351119769646) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526426882133) (lf 1144050653250650196) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440164409) (lf 8117261024846317568014) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 52229017165847) (lf 837764092583575580) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550600218) (lf 125351842578484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 846758100450377748) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 6936723450620822208532) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 7305757411287486660628) (lf 286739)) (node (lf 105014166282391) (lf 102259682131996) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051105) (lf 846761398985261082) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 11476770955) (lf 3162439) (lf 792718203121172506) (lf 11476770955)) (node (lf 127005875314855) (lf 9297942726354516951070) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 125358150811726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150634525732254580904) (lf 124807723860036) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111059) (lf 3187075) (lf 6789194542823244169252) (lf 10403111059)) (node (lf 130304812916909) (lf 100067101294636) (lf 130304812916909) (lf 130304812916909)) (node (lf 15034024080) (lf 1144050653250650188) (lf 15034024080) (lf 15034024080)) (node (lf 958547) (lf 792710506539778060) (lf 958547) (lf 958547))) (node (node (lf 50031738740763) (lf 917511) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337364) (lf 1135002771931398190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909840411) (lf 1144034160576168026) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056411) (lf 7010609502809062080526) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597603) (lf 3195173) (lf 8560280123490093989908) (lf 1597603)) (node (lf 10625473221738958618640) (lf 17046683676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638307647519) (lf 113262180548666) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876195) (lf 1022435873407041568) (lf 1876195) (lf 1876195))) (node (node (lf 774698310208405636) (lf 3473749) (lf 8117459189826991996954) (lf 774698310208405636)) (node (lf 3825541157) (lf 119857371365406) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 126458199326806) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 5903624713299868942348) (lf 1941731) (lf 1941731))) (node (node (lf 83572884127876) (lf 1089543) (lf 8117414165925346115632) (lf 83572884127876)) (node (lf 91277957943850287122169894) (lf 1135001672419475500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327403610181) (lf 9150566958536455831630) (lf 64327403610181) (lf 64327403610181)) (node (lf 1728691) (lf 8117459182130410602508) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521691) (lf 139646433132551) (lf 51129505521691) (lf 51129505521691)) (node (lf 101717107859607) (lf 688180) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 124807187226684) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523735135) (lf 675621314274443284) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1237127) (lf 3457327) (lf 8560009908611962896406) (lf 1237127)) (node (lf 87650737709102135901454371) (lf 138546787287068) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1144019321196298414) (lf 9371873833230728282170) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003056068993060733092) (lf 1022421580158320678) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600770206283894702214) (lf 3277151) (lf 6789194540624220913696) (lf 7600770206283894702214)) (node (lf 1400875) (lf 8043708244528061857822) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 138553498501216) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 5903651734897633214476) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782210711) (lf 11543814188) (lf 990893079400251448) (lf 118209782210711)) (node (lf 8781505959783715618958) (lf 837765195719196718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038389123694614) (lf 1117012562409111636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 6789077437138304417806) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569869) (lf 139647037456496) (lf 51131384569869) (lf 51131384569869)) (node (lf 11511308765289616048152) (lf 1144027563506122804) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 1044959917515800588) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389533793) (lf 6936696429023057936404) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1384581) (lf 3473719) (lf 6125039693076896153626) (lf 1384581)) (node (lf 774711505958748292) (lf 126451354222620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55530505150531) (lf 9372080998813587701818) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 1022438074040942648) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3391851) (lf 8560136014899087638560) (lf 11879456909)) (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 139654889193596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 8117288045344570212364) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 138547525812276) (lf 8560280149878373056580) (lf 5973155865)) (node (lf 1466419) (lf 1144009971320061998) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 9150566962934502342742) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 6936696425724523053070) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 17044242358287) (lf 11677319196) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 1144040757645852724) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 972858890016981012) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 6936768486617095995412) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8560136008302017871892) (lf 1204357)) (node (lf 105014032031887) (lf 1144016568389681180) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 1135007169977679926) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321753) (lf 1022435873004388378) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624270987) (lf 3375437) (lf 8117396139432208695322) (lf 13624270987)) (node (lf 127005875364007) (lf 1134993975837884446) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151171) (lf 139651802185806) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 120952923603036) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 3416479) (lf 8560118002699601379364) (lf 14161240211)) (node (lf 8707655931444491223180) (lf 113261241024556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 1035941170838667342) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 828739303558807564) (lf 974899) (lf 974899))) (node (node (lf 120407194820747) (lf 16912539772) (lf 120407194820747) (lf 120407194820747)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 1035951067114553440) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 855762000834707470) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 172037) (lf 3162407) (lf 7010456384819777716246) (lf 172037)) (node (lf 10625756950164884619280) (lf 136347495530524) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11732696719070832541726) (lf 123157785346106) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1876069) (lf 1044959918857977888) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3473751) (lf 8560280126788628873242) (lf 1171471)) (node (lf 7046897705) (lf 10604118046) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 47832447049751) (lf 1089564) (lf 855780692532379696) (lf 47832447049751)) (node (lf 105015240155303) (lf 1035922479812231212) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762089264516544363790356) (lf 9298167932724164952142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131093) (lf 5534689832924518449166) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 117656670568534) (lf 33537051025421) (lf 33537051025421)) (node (lf 855785096552530086) (lf 15301640244) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51133398294557) (lf 1022401787203895308) (lf 51133398294557) (lf 51133398294557)) (node (lf 140204511707326) (lf 6789095454835348815892) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598021) (lf 3211569) (lf 7305757412386998288406) (lf 598021)) (node (lf 12013854883) (lf 117655261069340) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1135009369000935482) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1022420481317765168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3514795) (lf 792721501656055840) (lf 1187857)) (node (lf 3959808043) (lf 963857187447930910) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 136354743648356) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 6936669403027247153164) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026205551489900678) (lf 1008900883457245228) (lf 8117450201319434911804) (lf 7896026205551489900678)) (node (lf 62125695672361) (lf 113261375242286) (lf 62125695672361) (lf 62125695672361)) (node (lf 118761685926086) (lf 1135030259721961556) (lf 118761685926086) (lf 118761685926086)) (node (lf 8523800663) (lf 7969669057857863204878) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736230924) (lf 963857187447488540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136351858475176) (lf 136347495596084) (lf 136351858475176) (lf 136351858475176)) (node (lf 138553499295962) (lf 1022424877082640398) (lf 138553499295962) (lf 138553499295962)) (node (lf 3416479) (lf 8117288049742616723476) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 3277113) (lf 7010483408616565243930) (lf 1646737)) (node (lf 1026915284316102788) (lf 136347495825436) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 55531042086981) (lf 14630469708) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 1022424880169648188) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 3285391) (lf 8117423164328507850784) (lf 1450129)) (node (lf 26941055082509) (lf 9371954882630858309662) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165199) (lf 7516880972) (lf 13893165199) (lf 13893165199)) (node (lf 8523735087) (lf 6936714439023520940044) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 1089612) (lf 8560280160873489334360) (lf 14563877015)) (node (lf 3959873587) (lf 9298086850338686091310) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043081) (lf 9298167937122211463254) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 720654012013346830) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52228882915343) (lf 426012) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911211163) (lf 1144052852273938484) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 81370505003028) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 8117360107336654782484) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 8117450179329202356244) (lf 1204359)) (node (lf 855771900802187406) (lf 14362001436) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16912982188) (lf 8486529194683838267446) (lf 16912982188) (lf 16912982188)) (node (lf 15101305049) (lf 1044959918455324698) (lf 15101305049) (lf 15101305049))) (node (node (lf 1155085) (lf 3539277) (lf 7969840201240773361690) (lf 1155085)) (node (lf 8486322024707362447494) (lf 102265185058846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7896134315035445444742) (lf 15301640276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 5903597691702104670220) (lf 909411) (lf 909411))) (node (node (lf 29139004497941) (lf 3539325) (lf 8560081975002093977638) (lf 29139004497941)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1144027563506171982) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 8117414146134136815628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 837756402512576650) (lf 17046757502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307581975) (lf 1135007169977434164) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241098) (lf 9371981942711529554020) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1139548161054703836) (lf 972855591146553358) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1220741) (lf 3309863) (lf 6493974572352735019030) (lf 1220741)) (node (lf 88521290481808) (lf 981897974504865820) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 136351925076026) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280612) (lf 1022421580024102948) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81605370651179753903570950) (lf 3277145) (lf 8117306070738196004896) (lf 81605370651179753903570950)) (node (lf 15637749927) (lf 927828389892030494) (lf 15637749927) (lf 15637749927)) (node (lf 1646789) (lf 14630649946) (lf 1646789) (lf 1646789)) (node (lf 1859755) (lf 8117234002149041668108) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546408279848181766) (lf 8926167068) (lf 7231970454783723536440) (lf 84023517546408279848181766)) (node (lf 105015105904783) (lf 1116988373152989230) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762974726248130400518164) (lf 9372062995410194464846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566517) (lf 6936642382528994508814) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 1026943869269082208) (lf 33537319477269) (lf 33537319477269)) (node (lf 855784546461073558) (lf 16912449588) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555767885) (lf 1022420478901846028) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523849849) (lf 7969687075554907602964) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 598057) (lf 3375413) (lf 8117423158830949711894) (lf 598057)) (node (lf 55528894275619) (lf 1117012562409111580) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 9371927876426256826426) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1044959919931719728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3457381) (lf 8117396142730743578656) (lf 2214731789)) (node (lf 11611234467) (lf 1144001175227105310) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285601153092) (lf 136354877866086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906676909) (lf 693631314737446924) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 11677319175) (lf 891816086621175868) (lf 2214797335)) (node (lf 11216124826914660876304) (lf 123156980039726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211594469526) (lf 1135033558256894036) (lf 118211594469526) (lf 118211594469526)) (node (lf 7986667575) (lf 5903651735997144842254) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121435) (lf 1116979577059786780) (lf 34636831121435) (lf 34636831121435)) (node (lf 136351858360472) (lf 119854284357684) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332690034767) (lf 1022407285298987028) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 7010501419716539875348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767374980) (lf 3440955) (lf 8560009910810986151962) (lf 7379454317793767374980)) (node (lf 88858040197222780681601030) (lf 1144050653250650140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125357547602052) (lf 917580) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835916005) (lf 1044959920737026108) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422724115) (lf 3359091) (lf 882793494203629600) (lf 3422724115)) (node (lf 90673421238059478307651620) (lf 1134993975838375966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071970524325265550) (lf 117655261069388) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911023) (lf 6494001588452941152268) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 14630821978) (lf 12416458905) (lf 12416458905)) (node (lf 12550824099) (lf 1144009971320127534) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570696) (lf 1135024762163953750) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121530463204868280) (lf 6936723447322287325198) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 52231030431767) (lf 138546787024924) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 12214435894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232641437727) (lf 1022413882503069718) (lf 52232641437727) (lf 52232641437727)) (node (lf 3293455) (lf 7010591491709087449108) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155659) (lf 3293461) (lf 8560117993903508357140) (lf 155659)) (node (lf 88521357615247) (lf 963870381587218460) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 123157516910646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1022408385213284378) (lf 1843297) (lf 1843297))) (node (node (lf 1812062219) (lf 3350935) (lf 6789194537325686030362) (lf 1812062219)) (node (lf 127004935774371) (lf 95668115193886) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 117661569302606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 1022425980218163268) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 3539315) (lf 990879885260718112) (lf 10403094675)) (node (lf 103915728511141) (lf 95669054717996) (lf 103915728511141) (lf 103915728511141)) (node (lf 13826064528) (lf 1144039658134208588) (lf 13826064528) (lf 13826064528)) (node (lf 7584161841) (lf 7010555458514021908492) (lf 7584161841) (lf 7584161841))) (node (node (lf 32437673631771) (lf 15436128358) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638464533) (lf 1008901981559586862) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454455960) (lf 9298167939321234718810) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1007675) (lf 6936804512115580141582) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597579) (lf 3277089) (lf 972858889681436692) (lf 1597579)) (node (lf 53328528793629) (lf 917532) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576082975) (lf 9372062982216054931510) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859683) (lf 1022421579755667488) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 855768597904474138) (lf 80999653353768227677749252)) (node (lf 3825541159) (lf 113260301500446) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 17046683732) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 8117206980551277395980) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 8560118009296671146032) (lf 83418980840614172431630340)) (node (lf 34637770743823) (lf 138550008840236) (lf 34637770743823) (lf 34637770743823)) (node (lf 48933972369429) (lf 9298122896727891165262) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056403) (lf 8560145011103226118156) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 1008919575289135182) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 1144016568389681204) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 9372063008604333998182) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 6936651393026784149524) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3506477) (lf 7969714098252183502870) (lf 319495)) (node (lf 123156108083344) (lf 123151745450012) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551833759) (lf 927843783457488954) (lf 140200551833759) (lf 140200551833759)) (node (lf 134705543946405) (lf 1022413883576811558) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113811198697611) (lf 3473755) (lf 6936723457217891975200) (lf 113811198697611)) (node (lf 15637815465) (lf 1144001175227039774) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 126458870415456) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 7010438364923710062604) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615985488019) (lf 86870479208478) (lf 8117450199120411656248) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 9150404811357684154414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 1144031961552699476) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114405) (lf 5682272792713718054926) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 1117018059967332359) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511025036863824265240) (lf 963883575726948404) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718556749) (lf 1130524462145044492) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523751521) (lf 6125039689778361270292) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1646727) (lf 3359031) (lf 972859989193064470) (lf 1646727)) (node (lf 88255274414894044227608580) (lf 1035953265466703900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1135009369001164858) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 972878681226281016) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456911) (lf 3506535) (lf 7969840204539308245024) (lf 11879456911)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 52232104501263) (lf 17046683760) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 6936696424625011425292) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 8926167092) (lf 891820484667686980) (lf 5972893717)) (node (lf 97318457409680) (lf 138550143057966) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106603545) (lf 1144052852273938516) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032793) (lf 693632414249074702) (lf 8121032793) (lf 8121032793))) (node (node (lf 34636831121423) (lf 11543085084) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 1117018059967332404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001951) (lf 1022420479438716948) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260681) (lf 8117315071340380995604) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 7969840197942238478356) (lf 548899)) (node (lf 105014166282383) (lf 102260219002908) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 138550679928886) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338137) (lf 1022420479841370138) (lf 6510338137) (lf 6510338137))) (node (node (lf 13624254603) (lf 3211591) (lf 8560081968405024210970) (lf 13624254603)) (node (lf 100617059360931) (lf 9371729702649489375262) (lf 100617059360931) (lf 100617059360931)) (node (lf 118211393167559) (lf 13825343566) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129196200) (lf 1044959921273897028) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12013723795) (lf 3219847) (lf 7231916400593078714404) (lf 12013723795)) (node (lf 103915460010125) (lf 102266124582956) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1144052852273938508) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 6936804511016068513804) (lf 958515) (lf 958515))) (node (node (lf 102815008776339) (lf 1106032) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568007182266614972436) (lf 1144009971320356910) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825608357357961290) (lf 9372063002007264231514) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 8117414147233648443406) (lf 2056379) (lf 2056379)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 5903651740395191353366) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 5637767196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672815) (lf 12482936890) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 1022438072430329888) (lf 1892579) (lf 1892579))) (node (node (lf 79174300680324) (lf 3490133) (lf 8117540254620284813338) (lf 79174300680324)) (node (lf 7046766629) (lf 123155906297886) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 14362214486) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 6124985642184786214924) (lf 1941707) (lf 1941707))) (node (node (lf 10000416900) (lf 94566925828124) (lf 846773493277622320) (lf 10000416900)) (node (lf 91277957943850287122137102) (lf 927836088755142700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 9298140911126400680014) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126034062429536434) (lf 8117540246923703418892) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 15944730714125) (lf 139647037456468) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 14362001460) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332555816989) (lf 124807724097604) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523604031) (lf 5903651739295679725588) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1368199) (lf 3506479) (lf 6936768487716607623190) (lf 1368199)) (node (lf 11208532131) (lf 139646433132572) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196298398) (lf 963872580610719802) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9003074083391570215076) (lf 1022424878693253158) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 6936768493214165762080) (lf 7600842263877932630150)) (node (lf 3154485291) (lf 8265069173412979130398) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 139653010145376) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 6125012663782550487052) (lf 8389501029) (lf 8389501029))) (node (node (lf 6715326495144419672198) (lf 94566926090284) (lf 8117423179721670639676) (lf 6715326495144419672198)) (node (lf 8781505959233624260750) (lf 9150422825756193669166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 1135026961187029076) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 6936651389728249266190) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 1144050653854679160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297257) (lf 119852807913524) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218715) (lf 1022401787338113038) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121098337) (lf 7010483405318030360596) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1646725) (lf 3178809) (lf 6493974574551758274586) (lf 1646725)) (node (lf 8412490009117514285188) (lf 1117019159478976540) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 13825065036) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 990893081346408504) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187981) (lf 3441003) (lf 7231979448788838760480) (lf 1187981)) (node (lf 26941055131661) (lf 9298140884738121613342) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 981897974504865868) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 720652912501719052) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 12483338298) (lf 1044942872669569092) (lf 10268893333)) (node (lf 3691421747) (lf 927837186387722286) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509769) (lf 9298140915524447191126) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238745) (lf 7010483402019495477262) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870935) (lf 95665028186140) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648923) (lf 138546787516468) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 1022435872601735188) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 7010555462912068419604) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 8117423157731438084116) (lf 1335429)) (node (lf 105014031999119) (lf 622620) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 8486466144289054965814) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 1022438072027676698) (lf 6510321697) (lf 6510321697))) (node (node (lf 11476885643) (lf 3440973) (lf 828747000140202010) (lf 11476885643)) (node (lf 6715398561535624495238) (lf 1144001175226843166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127007486173379) (lf 14362001492) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007725) (lf 124809334472796) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 8560145024297365651492) (lf 7748434236364146507923)) (node (lf 8707709976289488486540) (lf 11543412780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 113257214541902) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 7010609501709550452748) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 17046683653) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930791) (lf 963870381587218484) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825607806998102042) (lf 9298194964217533874272) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527037) (lf 7305793436785970806798) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 303109) (lf 3211559) (lf 8117261029244364079126) (lf 303109)) (node (lf 10625756950164750401552) (lf 138546787221532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911309487) (lf 125356808634426) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930430971941) (lf 1022408385884373028) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 25840603766799) (lf 3490135) (lf 1044919782925385754) (lf 25840603766799)) (node (lf 11342766245) (lf 136350046027806) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 123159932829786) (lf 1646791) (lf 1646791)) (node (lf 1958091) (lf 7010429357724455305228) (lf 1958091) (lf 1958091))) (node (node (lf 84022336846697872777953286) (lf 229383) (lf 8117450194722365145136) (lf 84022336846697872777953286)) (node (lf 97318524477583) (lf 1144008871808729132) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632852) (lf 9371954909019137376334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131061) (lf 5682263785514463297550) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 117656804786262) (lf 51129237069837) (lf 51129237069837)) (node (lf 855785096552530070) (lf 15435874356) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 68725718605901) (lf 1022405085738827788) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114808510) (lf 6936669407425293664276) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 204817) (lf 3244337) (lf 7969840199041750106134) (lf 204817)) (node (lf 12013887651) (lf 1144031961552699420) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1144016568389894202) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022424879364341808) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3375461) (lf 6936804522011184791584) (lf 1140973581)) (node (lf 3959775267) (lf 86868935475230) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 138553766936676) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 7010456379322219577356) (lf 8389500973) (lf 8389500973))) (node (node (lf 7896026205551422750854) (lf 1026915281966759980) (lf 882808887366418492) (lf 7896026205551422750854)) (node (lf 62125695672337) (lf 11677630510) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761685926038) (lf 1144037459110920276) (lf 118761685926038) (lf 118761685926038)) (node (lf 8523800631) (lf 8117243010447808053262) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 981871586225405980) (lf 1302559) (lf 1302559)) (node (lf 136351858475160) (lf 139646433132596) (lf 136351858475160) (lf 136351858475160)) (node (lf 16913244378) (lf 693635713119502356) (lf 16913244378) (lf 16913244378)) (node (lf 3449251) (lf 720657310548230164) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384601) (lf 3309881) (lf 7969714100451206758426) (lf 1384601)) (node (lf 1368103) (lf 138546787516444) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 15033172044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 1022425979681292348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 3408241) (lf 855771896439357472) (lf 1204243)) (node (lf 33538124849165) (lf 9150611968144450551838) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 136347495596108) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 7010501415318493364236) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780629) (lf 622599) (lf 10805780629) (lf 10805780629)) (node (lf 12550856883) (lf 9371873826633658515502) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 9371954913417183887446) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905574121688) (lf 8560009904213916385294) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 52231030431771) (lf 125351036878876) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 102266795671606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909873183) (lf 124804502634516) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211535) (lf 792714904586289172) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 882786897133862932) (lf 1335431)) (node (lf 855771900802154638) (lf 14630469660) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564735) (lf 9150611981338590085174) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 1022407286104293408) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42333143932939) (lf 3359055) (lf 8117414153830718210074) (lf 42333143932939)) (node (lf 8486322024707295297670) (lf 837756397747126302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 15435874388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 6493893502061884063756) (lf 909387) (lf 909387))) (node (node (lf 46731190542357) (lf 3359103) (lf 8560118003799113007142) (lf 46731190542357)) (node (lf 34637904994347) (lf 125355869110316) (lf 34637904994347) (lf 34637904994347)) (node (lf 14430134419) (lf 8043744299713359953998) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 846753702068322316) (lf 2007267) (lf 2007267))) (node (node (lf 981871590588432522) (lf 8926167116) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 93696104730989123407855654) (lf 1144014369366392884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020867820241050) (lf 1144039658134306916) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1139548161054703804) (lf 990869989656068110) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1351813) (lf 3375405) (lf 6789122477532624715798) (lf 1351813)) (node (lf 1008894837821472912) (lf 113257214492700) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866543) (lf 138550948364346) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1022424878559035428) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723237347941498886) (lf 3342681) (lf 738678306127511584) (lf 81605370723237347941498886)) (node (lf 11879653541) (lf 86867056361502) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 136354072559706) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 666609716973174796) (lf 2056395) (lf 2056395))) (node (node (lf 118207768879251) (lf 123154228576284) (lf 8117414170323392626744) (lf 118207768879251)) (node (lf 105015105872015) (lf 1135002771930906670) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 981902372551442516) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 7231790287708884205582) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521685) (lf 1026943869403299936) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515577) (lf 17046683700) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1022421578413490188) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849841) (lf 8117261028144852451348) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 79791760605869320014184452) (lf 3424565) (lf 855766398881218582) (lf 79791760605869320014184452)) (node (lf 55528894341157) (lf 1135026961187029020) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1008908578629353530) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 846777891659677752) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3506533) (lf 828750298675085344) (lf 3288473613)) (node (lf 12550774955) (lf 8043744273325080887326) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601153036) (lf 138553901154406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980484269) (lf 8559982881516640485388) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 1008901982968873006) (lf 8117540273311982485564) (lf 3825410071)) (node (lf 97318524526761) (lf 125356003328046) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 1144040757645852756) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 6936669404126758780942) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 1134993975837704220) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 1117012562409111604) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 792714904921833492) (lf 69825498701915) (lf 69825498701915)) (node (lf 3383707) (lf 7231862348601457147924) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3473723) (lf 8117306067439661121562) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1144052852273938460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357748953220) (lf 16643981388) (lf 125357748953220) (lf 125357748953220)) (node (lf 136904835915977) (lf 1022424880303865918) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570207763) (lf 3391859) (lf 8560172043696106668064) (lf 5570207763)) (node (lf 90673421238059478307651596) (lf 1144001175227334686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101190345) (lf 119854284357708) (lf 15101190345) (lf 15101190345)) (node (lf 17114718415) (lf 6936723446222775697420) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 14630838362) (lf 14563942553) (lf 14563942553)) (node (lf 12550824083) (lf 963865985285799982) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 1144031961552912470) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904768684216) (lf 7305658328797149446158) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 52231030431759) (lf 139646432870428) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 113261912113206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418591) (lf 1022420479572934678) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178773) (lf 7231952420594004721684) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286731) (lf 3162391) (lf 7010609506107596963860) (lf 286731)) (node (lf 105014166282395) (lf 100063074762780) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064438813) (lf 126456051843126) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051161) (lf 1022413882771505178) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 9597722763) (lf 3547567) (lf 6936768489915630878746) (lf 9597722763)) (node (lf 100617059377319) (lf 7600842271570151194654) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 119860592590926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 1022435875822960708) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 3252619) (lf 8560280130087163756576) (lf 12013707411)) (node (lf 97318390243469) (lf 11543150636) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034073232) (lf 126451354222668) (lf 15034073232) (lf 15034073232)) (node (lf 13577312605488510992432) (lf 7231916387398939181068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50029859676187) (lf 917509) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661720085) (lf 9298167915131978907694) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 9371954915616207143002) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 7305739393590442262542) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3522851) (lf 8560262109091584475156) (lf 1335443)) (node (lf 53328528777241) (lf 16643981340) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705583) (lf 9372080996614564446262) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 1130507970812559392) (lf 827491) (lf 827491))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 8560145018799807512602) (lf 81000834017446539126980612)) (node (lf 7046766631) (lf 10603888670) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 119861129461846) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 639588119208902668) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83418980840616371656237060) (lf 3506559) (lf 7010609521500759752752) (lf 83418980840616371656237060)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133264076869) (lf 9371909873022863589454) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 8117450174931155845132) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 123154228576340) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091751) (lf 622644) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555817045) (lf 1144052852273938544) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523800687) (lf 7969669061156398088212) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 581639) (lf 3522861) (lf 8117288050842128351254) (lf 581639)) (node (lf 1335331) (lf 126450682986524) (lf 1335331) (lf 1335331)) (node (lf 140200551768223) (lf 927843785336537146) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229124) (lf 1022418281623388198) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113811198828687) (lf 3490139) (lf 7010510433512864399392) (lf 113811198828687)) (node (lf 15637881001) (lf 927828390294700062) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 15033303136) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 8117243009348296425484) (lf 8389533805) (lf 8389533805))) (node (node (lf 118208171532435) (lf 94566925893676) (lf 8560172056890246201400) (lf 118208171532435)) (node (lf 8781442908838841073806) (lf 9297978763947629002798) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 1008926169741606996) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 1135033558995271782) (lf 51129237020685) (lf 51129237020685)) (node (lf 94300641405253634983526424) (lf 113257214492724) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51132995575837) (lf 76972458491916) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389599345) (lf 6493974571253223391252) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1187973) (lf 3408183) (lf 990874387702579222) (lf 1187973)) (node (lf 95119098552483) (lf 125351842578460) (lf 95119098552483) (lf 95119098552483)) (node (lf 42336097181763) (lf 1144016568390123578) (lf 42336097181763) (lf 42336097181763)) (node (lf 1908841) (lf 1022435875017654328) (lf 1908841) (lf 1908841))) (node (node (lf 1187983) (lf 3539303) (lf 8117414157129253093408) (lf 1187983)) (node (lf 12550758563) (lf 8265123216608507674654) (lf 12550758563) (lf 12550758563)) (node (lf 12322920488879339946054) (lf 138555109113976) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211023) (lf 7010483400919983849484) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 123154228576308) (lf 8560262135479863541828) (lf 3825475609)) (node (lf 97318457376912) (lf 139649654702126) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526963769431) (lf 8265123247394833252438) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032761) (lf 6493974567954688507918) (lf 8121032761) (lf 8121032761))) (node (node (lf 52229017165839) (lf 94565516541980) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124557991190806554) (lf 1144039658134208564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 1022421578950361108) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 747678908312502292) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 8117414150532183326740) (lf 77978150488493595035746308)) (node (lf 87421577519247) (lf 102262098051100) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 139650191573046) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018337) (lf 1022421579353014298) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10403045515) (lf 3227975) (lf 6936804518712649908250) (lf 10403045515)) (node (lf 127005338427555) (lf 10603626526) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 136353267253326) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020815994978472) (lf 124807858077766) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14161207443) (lf 3375485) (lf 8117360116132747804708) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 9371783753541599313964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 963883575726997582) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 7010591487311040937996) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 16644087928) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025196665124454420) (lf 9372062977818008420398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961242) (lf 9372081016405773746266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 846754801579950094) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3260709) (lf 6493947550754970746902) (lf 1089541)) (node (lf 10625756950164884652056) (lf 119852807847964) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 69823216672799) (lf 117660227125306) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 1130524463487221792) (lf 1859779) (lf 1859779))) (node (node (lf 94567463469188) (lf 3539285) (lf 972862188216320026) (lf 94567463469188)) (node (lf 3825606697) (lf 125354929586206) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 136353804124246) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 6493920523659648335884) (lf 1941675) (lf 1941675))) (node (node (lf 10201768068) (lf 8925904924) (lf 7969849220534656024624) (lf 10201768068)) (node (lf 91277957943849737030778894) (lf 9371909854331165917228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 9371927887421373104206) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 990868890144440332) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 981902375571374166) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642841239) (lf 14630469684) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398294605) (lf 666609717308719116) (lf 51133398294605) (lf 51133398294605)) (node (lf 115457101795695841518534718) (lf 6125012668180596998164) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1630343) (lf 3522863) (lf 792716004097916950) (lf 1630343)) (node (lf 12013838499) (lf 981902372551442460) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 102262098264122) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 1022418282294476848) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581174406) (lf 3342687) (lf 7010555469509138186272) (lf 7600842271574581174406)) (node (lf 3959791659) (lf 927828392173748254) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 126459138850916) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 6493947545257412608012) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 94566926155820) (lf 855787289602146364) (lf 7895918115861830975622)) (node (lf 1450033) (lf 9297996778346138517550) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 1144034160575987796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 7010438366023221690382) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 10603446300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614297241) (lf 125351037141044) (lf 136901614297241) (lf 136901614297241)) (node (lf 15034196186) (lf 1022408384407977998) (lf 15034196186) (lf 15034196186)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3211577) (lf 6789122479731647971354) (lf 1253521)) (node (lf 1026913085091496068) (lf 1135033558256893980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55530505183301) (lf 688204) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 1044959920468590648) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3457387) (lf 7305766425083811184672) (lf 11879587985)) (node (lf 24741897609229) (lf 9371927861033094037534) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197967) (lf 113257214492748) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 8560009903114404757516) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 1135009369739460666) (lf 8117540278809540624454) (lf 10805780631)) (node (lf 3959857203) (lf 7896134300734210031662) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 9371927891819419615318) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 7969714093854136991758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915351) (lf 1135002771930857500) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399583387) (lf 139646433361972) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 990873288526495764) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 7231916391796985692180) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 855765299369590804) (lf 1597573)) (node (lf 720663361889681550) (lf 13825064988) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12685099180) (lf 9371909859828724056118) (lf 12685099180) (lf 12685099180)) (node (lf 6510288929) (lf 1130524463084568602) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624369291) (lf 3457357) (lf 7010609509406131847194) (lf 13624369291)) (node (lf 8486285992611741450374) (lf 100066161770526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 14630469716) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 1044959922884509788) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3473789) (lf 8117450188125295378468) (lf 1220629)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1117005965339295822) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7231970430594467725324) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 17046741118) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930775) (lf 100063074762804) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439131) (lf 1135030259722092640) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 7969885230639977381902) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 565253) (lf 3227943) (lf 693636812295585814) (lf 565253)) (node (lf 123705863954585) (lf 139646433067036) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 126456320278586) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139018789) (lf 1022418281489170468) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 43433863667727) (lf 3178841) (lf 7010501426313609642016) (lf 43433863667727)) (node (lf 11879653543) (lf 138549069316126) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 125358956118106) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 7231790286609372577804) (lf 1958059) (lf 1958059))) (node (node (lf 84023517438318590189256710) (lf 1105948) (lf 882802290296651824) (lf 84023517438318590189256710)) (node (lf 131403519221927) (lf 9372062976718496792620) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974708232082422267924) (lf 9371981930616901648462) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 5903624714399380570126) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 1135024762902249558) (lf 51131384569883) (lf 51131384569883)) (node (lf 828762948696850582) (lf 917556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398229021) (lf 1022408384273760268) (lf 51133398229021) (lf 51133398229021)) (node (lf 140204511707326) (lf 7010456383720266088468) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 598033) (lf 3260721) (lf 8117414151631694954518) (lf 598033)) (node (lf 8338730055520019054755) (lf 1008926169741606940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570617411) (lf 963872582355566650) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563297027211302) (lf 1022438073504071728) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3391845) (lf 7010591498306157215776) (lf 2214731791)) (node (lf 3959775243) (lf 1116979577060229150) (lf 3959775243) (lf 3959775243)) (node (lf 981897982089117834) (lf 139653278580836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 7969687071156861091852) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 7969885255928744820796) (lf 1253401)) (node (lf 11215841098488869093392) (lf 117659421818926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 972895731106496662) (lf 1117018059967332436) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 675618015739559950) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454295) (lf 1035914782559158300) (lf 18144022454295) (lf 18144022454295)) (node (lf 1116994424628641944) (lf 117655261069364) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16913268957) (lf 1022401787740766228) (lf 16913268957) (lf 16913268957)) (node (lf 3482023) (lf 8560009907512451268628) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646745) (lf 3359035) (lf 8117288053041151606810) (lf 1646745)) (node (lf 56628003266595) (lf 139646433361948) (lf 56628003266595) (lf 56628003266595)) (node (lf 109964384813188) (lf 15301640268) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454227497) (lf 1022438074309378108) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 3457393) (lf 8560145022098342395936) (lf 1543675923)) (node (lf 59926403915789) (lf 9371972897029367824414) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 138546787287116) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 8117306059743079727116) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 1089620) (lf 12416393365) (lf 12416393365)) (node (lf 12282388643) (lf 963865983540953134) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 1035945569556414550) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905574121656) (lf 7231862345302922264590) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 34636696838159) (lf 126450682724380) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 837769593765707830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 1044959918052671508) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 8560081965106489327636) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 8560172037099036901396) (lf 1597575)) (node (lf 855771350710796430) (lf 15033171996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148527) (lf 1035927977370370102) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304993) (lf 1022408385615937568) (lf 15101304993) (lf 15101304993))) (node (node (lf 24740957921293) (lf 3408207) (lf 846761398649716762) (lf 24740957921293)) (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 917588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 6936615359831718608908) (lf 909355) (lf 909355))) (node (node (lf 46732801187861) (lf 3383707) (lf 8117414160427787976742) (lf 46732801187861)) (node (lf 34637904994343) (lf 126455380754476) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 8265105228598277226574) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 8560136003903971360780) (lf 2007251) (lf 2007251))) (node (node (lf 981886983952621714) (lf 125353251864652) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123407855638) (lf 12482723892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820175514) (lf 9372063007504822370404) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1139548161054572732) (lf 1044913185855619086) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1613957) (lf 3391789) (lf 6936696430122569564182) (lf 1613957)) (node (lf 123156108132504) (lf 1135020364117164060) (lf 123156108132504) (lf 123156108132504)) (node (lf 140200551866527) (lf 139650460008506) (lf 140200551866527) (lf 140200551866527)) (node (lf 134705812644037) (lf 1022435873675477028) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113810124972175) (lf 3359067) (lf 8560027928508030550048) (lf 113810124972175)) (node (lf 12416524453) (lf 86868935409694) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 138553095848026) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 8559955859918876213260) (lf 1663147) (lf 1663147))) (node (node (lf 100615985504407) (lf 125353251864604) (lf 8117423177522647384120) (lf 100615985504407)) (node (lf 131404458746023) (lf 1144009971319865390) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232775721031) (lf 1026938369496236116) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 7969660050658608447502) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 1035951068658057312) (lf 33537319477261) (lf 33537319477261)) (node (lf 31339772813353) (lf 5637767220) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767837) (lf 1022424876948422668) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849825) (lf 693635712783958036) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1187975) (lf 3473717) (lf 882787996645490710) (lf 1187975)) (node (lf 88253503491431971867082756) (lf 1144034160575987740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1026922977138868282) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999238) (lf 1022420481854636088) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3288604689) (lf 3408231) (lf 8560118000500578123808) (lf 3288604689)) (node (lf 11611234443) (lf 8265105202209998159902) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 139653412798566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554371768492) (lf 6125039685380314759180) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5972893719) (lf 1089588) (lf 972880879913992252) (lf 5972893719)) (node (lf 97318524526737) (lf 126455514972206) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287348821) (lf 138546787516500) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147481) (lf 7010456380421731205134) (lf 8121147481) (lf 8121147481))) (node (node (lf 18144022421519) (lf 1144001175226662940) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 1144034160575987764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034719) (lf 828743701940862996) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178761) (lf 8117306064141126238228) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 6936723453919357091866) (lf 1006739467)) (node (lf 88859811120682653817520134) (lf 94568603549726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 16912449612) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1022438074443595838) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3424627) (lf 8117459193125526880288) (lf 1812127763)) (node (lf 90673421238057828838834188) (lf 9298275992726942973982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101190289) (lf 1117012562409111628) (lf 15101190289) (lf 15101190289)) (node (lf 17114718383) (lf 8117315066942334484492) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 15033475168) (lf 14564139161) (lf 14564139161)) (node (lf 837769598262853778) (lf 9150548926545760272430) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117015867454570648) (lf 9372062999808240975958) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1024123) (lf 747675609777618958) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572614550798350) (lf 12214255644) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548349) (lf 12214501430) (lf 1548349) (lf 1548349)) (node (lf 69825364353055) (lf 1022424877619511318) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195157) (lf 7969822183543728963604) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p33526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1472f4e8f89063a3a835d06d1f8e06b47704fc585a6462276fd06b1dbe06b47e252c186061b027edc03b007200f47ed52bf8a2e17bc2c7489d913a139a451c8f911453c9680c8f25037243da95ed2bb1dca06b483852bb834a06e47694dbd9bce36f40dc8e24a57308148e452b786fe1cb295ac78505a6107c1ef4fdb9fb642dc0dc8ef4a5670e2446dc8db11f2217a958c8d912122102957c84b10f94ab620c8316a35b46b438d52ab8ade1dd2470c8e112122282954c8f911b54a9e0b983b6a54b1bac32947e3920e1f8c02e52a3950a109c54d52a191b2242448a529f82e201ea94ec333052d22e60b48617095a22e294dc1410aa94a660b488b8a52f1eb466648b7916e201e4858806a52b15e403d529391c6231245cc56b1172241c948c823046523f648988fd0e354a3e18f8b408fff24343ff528d88e631d2945c82304694a2623891e4a50f012402784faa50b03dc09b4d359a6a17642ed85dd1a4d34d69428d350bda35d2942c5ef0be6347a694cd290bf2359a941cd6f0bc234ba940c5e30bce347293fcccd196a17bc65451df82e605323f5d1df0fd549f624f84faa4f733ac2138b64a4f349cc675527786de0dcc5cd4869921221a293ac73f11ff242447f871aa4c3241c45c47f392161fca696cd2d24c235b2696c5ef0bf234b2939cc3d08463032938c8e310f9309e20f8c26a4df24343f5526d82960eda5a3c423084e2d1a935c4c10ee949a6078807a937b229c29a49bb937626f403d5267a31a219a416c90710594996073807a918f05fc03d41a18ea617bc28b858f118e234c43f892707c61a7c3d7419f834200840cf52638ade1552930c5f31a49497e1f192570b29497628c84610935496e1dd83b3021605c40a752598552097a92bc881110e23223d9c7890dee1eca921c75b2485495607782429163242445852538d4e23ac27348a591a622928dcc785031216dc8dc5251910e2202927c86b11c723e447151f98d4e47e443e524da346243a925c5170bb2163291fc78d247d492690586c0913b243c48f889ca3fb18a48fe524781ca032a922c6b90e4e1682921c133074149062418652a47f0fd4390879ca40f170436b9206a47b0b0c1ed523b814611cc26f5239897e01ea91bc8250fcb1f9402e4871920e21c2475c8eb1226227a43ac8cd10e923be47786a6a46b17343cf871f0b35484e3c6872b06f60df490985a29223147c01647d38fa62442919c3750fad48c63c6843d0dfe1ee245fc91f117d48be3c682e903320fea916c499048147de08581548f6f1e341ba91f68aff1e341ba843707ed15ee2bd80770afd0d963c687b686c70d9403883628f6f10fc3db522b8f1a10fc3da52298f1a06548c1522782960eea141c2830699489626884cd0059195e3148656a44718b437c84990cc9488622187b2a43f0aec15a864891d318b431882968fbb1f7447486a6a43b1a9c19588eb1226212290dc7930d4e243c48f88e8a433226446988448fb31f6446352179226230290ac097032e484e269802c8a0f141c460521180520672907c4150dba0c42906d2011245482e31786310059225e47c8896a4131b2c903c4c701461372902c5110b5e1632901c62b0e8e1b643244879818e0b8c21d8348909f0b8c1a447d782960ed2271c62910f221f43e987d71092237c477832f0cae138c35347db8fb6213a900c90911c147fe166835106550f561ea86a6a3fb120c32b51e98f5e47a419551fb8d4e23148fcc8f911dd47de21b83f4a33f467c3d751f5865e1a9427451f385a60dcc1f351f18a32052c2ad51ef8b1a47b626e88bf123e224a8f5c8bf123e243a425c8f9109547a642588f91249479e02682950df646fa8f2c3c900ba21cc3f2c8f30fc9478e01e82b5049a09ba8f0c3a907a102ae01c83090155477e4868820a3bb14642ce41098212041c396412f807604ba8edc4b509e214128ecc72b0aa5472e32d84b92395475e126826ca3ab43bc25590f6a3a71e3416e86c0a39701348e551d1809a0ae403d4129820a04a28e7c4490dfe11328e6c10502ee04a28e5c2990056127a8e4c17b0475471e02784b900f547163c4872ca3870c348e0c039015520ae486882aa37f0ad4026824d053146f6199804d056e0a6a445c90b111546ee43c8913103507fe21280b703fd46e61f287190b251f5612e840d0fa946de3c386d90e8e1e728dac7810eaa10bc3d751b3898601ea8d8c7390f021d4c2878877a35e1e4c48787dd10ee23ec1ef86a30e3546be34986990e360f7c8d6c8ff121221ea8d5c103025946463c591908fab171c239873d0146189c31e88d90faa210444a918b0d4a137a8d4c06f0af9469e38084faa34b063c0c9802ca347247c43b45078fa62482280c50100e6141a8bbd1770b454686249802ca3171b5c8c5519fa31e0f8a8c3c6270e7e1b448c3519d829615528cdc2190672085a8ccc62b0c8d465e25e8774a32b062c1f351938f1614648c8c4cf0b3546163c59184a31f24848c6c91310f1462e05182fea3130dbc1ef518784ba18f28c2c4cf230714642d151818d4e24841eac91311d50f4e1ea807507a545fe3c185110b6216328bec45909661d1423c517b8f06062c1f1491d923e24728bcc5bb0a6145de28f85210059090631686fb0526199211fc23f00de09028bac45f09451a1e037807506d11a1634280790d0d) (ReplayFast.packedGroup 6 0x231445184e8a4371dfc169840b24354c9615e8272a6471d0c3bb5321858a1a2298ec5112623132c2c652fb8a624bc645488c2a593042c0a652bf80ba21641ad52bb8ab2154c28e814ca54b14642cd529d8e8a1a22942c4730c7149f63668792a4bf0b4c1f3525b858a1a3292cc6fd0f61228645088b10a91492e07280cea4830b3446c43d587aa237a8f2c16723c948d63e787d091af132446b52218e7e4b22271c6f509c548163c2925ea3d31e048f451ef8f0647ba43bc77f10ed47fe024931ca3e718ac97d51e1803249f28dcc4c9237146be96f925a83431e140d051778f1645da34ac695235d191e3158646a32b1d5c9204fc58f1648d248fc7852329244e3149310921b1e24910490b837a4bc2484c1bb2575241e3c28fc4920b010c94249038c524a92480c04d253923ee3c092be91f31e0c92548f7806a4962479c17123c123c637491fe85070b8414148ef883e47ca46bc7832409234e15f83d087c71e141f146398c4e18e2090c0330241194e314865284c300d41304263806a098a12fc03504bd11d601b8474814f00c405340a580620292054c031015104e60218138826f010c09b413b808604ea09ac0430269049601981248173010405c40bd808202f205dc041017509f6022827c84ff011413f427b808a09ea093c033024d099601a82648503011414041238066048a243c047090d121602384848917011c2454489808e122232ac6290ca920fe489883e9123244c46b47e7923e1f9a432c91f10c9003e479800e907323cc41c482f91e620ba3f7c8f30fdd215e47988568ff323cc3fc488f91e6224241bc907106d202e483880a9003241c4004887920e223a125c8870495218e4438862908f221c423481d910e207240cc887103122d646988b4915b234c456489991a6226240bc8d3102d236647c88ee919f23e447b485d92122172454c9091151233648488d8910b221446748bd910a22f242cc8cd10b120ee466883a906323344184889921a22223e7c90b0f9d20ce48588328e37241438d48ed92061c6a413c9010e351f9e47d871a8d4f23c435347e191da1a9a125c827049501763f3805c8fbf1f8402e47d18fbe0172007c7d1001d4c7e23986cf0e7a137c04d831704b218f28cfc4270de61e040c482d3233d2206440888712521eba460c5f70852062c1f087190f020f8c35287130d3e1ebc4908913118216521efc78507bd0f9e3c283e687c31e141f043e58f0a0f923c9c77f0f251ebe3c087ae8b231e0c2c845958f0616522c6c7830b19163e3c1858e8b271e0c2c9463b8c4e18ea31ec6270c791f5636b87d4a617013c985530d809e4c32983c049260d477e02591dea48f0124923525d809e49728f3c2b523cd02ae07580aaa43f18ac90f520f85ba483a43cc70110f147de02591f6a3071e2c8c151dd8f1647728ebc2b523ad473601d91cca3970aec8e54129807604a28e1c08923850a560268294852f013414b4299809a0a6214ec04d0539127e027849e8947013c251449d809e127224dc04f0935128602784a0a2eb013c8ba47b58f121ed23d8c7890f611ee63c487b88537013414d426d807a09b22cfc78b0b3d16763c5859c87fb1e341fe45a38f16168a2cdc78b0b3516863c585a08f3f1e1c3cf40af807202ba056c0390159095e318825688c718bc231412d807604b2066c0490199034602480d08ccb18b433251ab807646aa0a7c04b029d0546025815082ab012c0aa41538096054a067c049019d032602480c88197012406540b1807202c2095c03b02550536025814c8c9318ac324464b8c56192a331c62d0cc5198631686608cbf18b432f426b807a09aa139c03d04e509be01e826e84e300f41384477807e11da23dc03f08f511e601f847888fb00fc23e43f58f1a0fd21fbc78d07ed0fe63c683f887f71e341fd464d8c5619323d1c7870f451e863c387a08f3b1e1c3ce479b8f0e1e6a987c049261d007601e801ca48b1e2c92248e9809a23a28bec03f22f923ae47586a68f9f1f3c007531d81920244049c0930d814c6e6718b6506a22c9298cc49f0c5e118439653138e5a045498953178d760ba4173872d262b146c28e802ca6271aec35c809924154c463758654a61f039c2779306a61b13b4985c45f09394c2638e8774a60f024c0655305809201341a353038e8a18ac3248777057e4baa571d3030bf217fc571530395a234962fe8d24a6031b4412e82faa5ff0dd421b9226a5eb4bd497ec04f0ab14bee31886bb04de0c4a973c3cf25cd4a9e1e792a70ef9191e3a291970c8d4be62aa92f78e3e1de293ec02509a249f297ac5590aaa118424e52f39e4240540dc90f2a5ab05f412252958aee4a52680d2d5146a33dc2d98d00a5e306940dc8ed8a5df05cc0b88778a5db1c84975c7750eee05fc1e852e98aea1562973c3cd00f54b9666e848319614b8e97181bd03823af2971d02903723cba00ec063003a09ba970cee71f9a071c87952df809601341dd52dd9eb63a6c0d68f36a5b7171c23992d2a5b341dc82381eb1ee14b5e00c801b03394b5696a85c70b6e353296aca4b0b5e2972969d01b215206b479352d1879e04fc1da52cf8c521bbc3ac82790ca94b360b191e4a5971c7c2a78778a593189c46a885b0c760e2433383bd0eed4b1e42f884391f2210a962c4cb22fd4b0e0d68e00a31300ec01e8de51c72)) (q (ReplayFast.packedGroup 6 0x9fe0bc8fcd02fe435c85b838502e64104a4b807500b61294544857904fe43d434688350a8e20ac87782630cb609248634a8980de522a13fc1732082525c0bf90d700ea016c252857921ea1a342a3864f21de196c8638399049209fa3fec17902e64104a49949709c2523c7e680f702fe435c0378075094a3b9c54490ef094e43b423b847d28f600ac31990b7070a114c3fe949b0a8e43d2a4dc88b29365264327848a8ffb3f3402c84a50ffa0484970949d8c36142aa4cc05900a6014440387cf027209241c99498a937016402d80070012098c414888b100e122c09c864f07260e64a4cc299218d2a2627084f321ea3db403f8a88a92f1294a46d0f723aa12bca4690eca92b1eec3e18ccaa92701bc2528504a9230484a1a8136a91f01bc2b8948aa91b116423b47c98f9233aaa45c4a50a152a3603f80bc9513016402b81f901ee02ec3fb880b026a0e4c1cc91cb218d2a1e87a861b0a1201bc07380f31eda2a1c25085510f6a410410e81f915722a942f38aac950f433c7b690f50cb61964863834b0f720c842be8551208208740fc8a89150e179c5465489810e038406554878e520edaa42c0ed0159520e26785a2a9034c54a2e8553028e4682a3fc2bd04dd09b615f826ca8fb077c0ad946d01fe1fdc4058136a47300fc91c547b8c8611f2a3cc44b018e1132a3bc5190aa951d62f7919ea8e7148c3964bd38e7a1cfc3988bd2a8e346b4483546f86e621daa36c08501753f760198037006a3f72a35c3a7067a1142a34c5290245519e418805ca8cb0ea40a954638a2e143c6a75461a8c22fc43a08d62a8c31ccc39a8bd4a8bf180c4428810a8bb4c542aa537d8e764df2a2dc72b0aa95166124825e860f0c1c1365457880e27caa2ad4550802100c4f25455961a10345045453867203941b0545188222792a27c7bf19c5513616e944728154fe63c693f8a89705e4097544985ba0fe2a23c72107f5511605181d2a8874fd4671541b86ea506aa20c37d07f550fe2af811f0a1e14d2a1ec0e9016150ee0b78152a873038c06754378df20a4433254358ffe2022a19c089033950c607080b0a85f10c4a16c6f30f5d50ae42e838aa853047c1c5542786da4ef2a12c3750769508e15687e4a7971ce49e5542186ea500e21c940328094f6636793d8a83f1fbc401541d80de0d9aa0dc43505c60ff226fc4c909bd506608f8538a82f1bcc5c25415917e204aa09c1132823148c012819ca81f1d0c3ba540da62e0fd2a05c6dd082a1e72a04c2930775501e085814ea80b10e43dc54038d6e0ff2a00c2d322f54ffe2148c38a7fb1b743ce53fb8f8633829fcc3750e594e162ae9384a7ef0964232864ca7eb1efc66353f3814647a608f81d097a31d045e84be38de647a25e8cbe317a1197e37c84990cbd4fc608f8a768c77097439f863a97c71cf45f153ef8d4a0f9a9f6c7130f5d4fae2028906921b1bfc48653e98e861de29f3c74b11fd247e21282d3123d4f9634c8792a7c70b641a453e185b21b029efc48309d54f760c393db8a22163a9ecc4730c794f5e1f6872ca7ab1f2467053d3830e28929e8c22514494f061b9842127814efe98b83faa6f31d149bc46d58e761b549df53cf8dd64ef449191b497131bcc5c453cd831206829b6c73b26d94f2e3698792a7670dcc9d953c98da647aa9e3c1330906152a9e2cafd0f7e2bc29e1c16d02994f0646487d924a2249c48f869f2369493e3ac8279259e493c1ce53bf881e1e4a9dec6290eb223fa920c6f524814eee26584c919dd4ee63f3890ea46f48dc11553b78fc61fda9dac0750b094ece1b68ba0a7631a8c9b253af8d7e0c529d6c4cb016e1bd427453ab86e60f829d4d3a717da100c63253a78822102c5d053a585720a6a924c07100ea08f21f9c199032e0fcc92453a380de142a9d0c18507c14e7e1f5819ea0cb1cb41bd92149f3741940ef8f9aa73b05bc0a6536b8a1e4daa9cdc6db0c994e660378584a72f0dbc1f2539587d611329c9c2dd07e94e460bd807aa71f16dc2c8538d88ba11da9c5c6f70f614e263a088fea70f4aa431c45498eea197c2ae847f0a914e163338774a707008c1bf53798cf6198a90fc11f0399198e32f86630d521bec90f937905294e0637d865ea6ff093c135537d823e104429c8793115a24629bdc0e706914de61268648a6ef116424d537588e614c426d889711554dce0c2932ea6e315dc33e8774a6df495c460536d88221e4a9b5c5630a911a0636c87470f35191e3408646a6d31e04214836f0f5e23f4490536785c60d329b2c7d911d94d0636c9340a5f711cc97d5363811e03229b0c74326464d7e2628778a437131c90d535da6aa1dd29adc17102994d6695d802909394d5e0bf8584a6ab0b1c344535385860f429a8c5491162230a9a7c85900b94d3617183f4910310a444088c0a4430974910534b811e03429a4c66b250b1b3c94252fb8b5e4bec46b53479242485c46b51eba3d61e4a8bcc4730abe143c39e9178a68b04e49a1c8070fa14d063a39198a53b01d42ba877d253a1de299fc08f01954cf6356879aa677042c0cd53398cce15743be48f98b52132447c53378dfe1ec299ac36f07cd4cce31c8531115a2372997c2d3265d4cc626785cd0b354cbe2058793249a0f8a993c0e7019d45fe265932722fd4cb645188c4a657145c2da84c90b194ca635a87b0a64f) (ReplayFast.packedGroup 6 0x1c4284427f89561f8a130c0f30a1202f603c836680b71bec149866080b30aac01a804302ba1f92028c16501ee150c09c4017802e433c079827f00a243b425390ef095e43dc00b90cf058a471c01d8fcd00723b9ca3d90f1094a142c30d846921e613644ce4051807e005c867827f094a0144162807b094a02f2028ca9923a9007e27980cc802f005c77380ed094a007c02c8504803f014487780171dce129c87680ed292e00e4a3d90f104fe129423e84770afa160400f868325290166270805121de005c77384a721da03b4a4b827f00b2015c02d84a50a7a116c025923905760b0416390c7216e435c124847d08ee18cc012845323820bac3da8261105220ac445886f10a6122c1ab835b06360c8413c8f6d079203243e0814b181d116e252805121de129c876938d0ab5014600b8ee701da0142084c8e3104d014600b8ee7292e09fc01c91c70576431ca3d90f100a2154482082c721ae0e641dc81090f6a302c60787c118110426a3d90f100a212942b7850a80a3014400b8ee7292e00e41a7947b21e209fc252857d0942127c012846108be03b430d84f109e6471c879859b23823db415d93e3218e0c845ac8b550b5e2d42028c0171dce525c01c947b21e209fc252810900a21602084c0171dce129424c80a981da1412028c67f01da471a00bc4a5291a005c85b84a5058201448768643292600ac1374051802e42dc160803d069e09fc25390ef238e039c7b680510152196432d90c706960c845aa847116b902a60288017216e0b04252868880a351ec878809b00a2005c85b82c104fe00f425390ef238e039c7b68109094a015c02d8e251c4e1904054872d049e116c33d85830ff621641ab82eb04d5160e03f947b21e2015c25280b9151a1384250855121ea07e48204109894e43bc7e6947b21e209fc25285810b0a11a430d92e10211116e18d8321218e196c14b412382221cb2084d47b21e2016429e855121ea410407b81f9024650d448240a9809e1cac230854d2632126c33d84ff0b05014600b90b704fe3894713805121da12bc87b812b0582009c08480538c8209ba028c017216e09fc2528e251c4e04ac01484790c8a042200bc01708b63f3200bc0510136045c00b92e128f643c4252949c802f525c02882f328f643c413f805900ae129400b80070016092405480a5218e1fb402682bb100248e409090ed070a11a486b87730b09005ea4b805105e651ec878827f094a005c233838521ae0b1c3b9858508d243b4029923888d351ec878852f0c3643ca233c05900ae016c12f8831100a1fc41ebc121000a0292029c05700b61294024801f1eda11e403f86331575005ea4b805105e609fc2528053002e43bc25390ed247202f600f84768153016402b80070016507a00bc051292e09fc02782f300a648e487684a500f6004c00b947b21e2016402b805b0152200c0918127000a03dc07c8385014a410483990d70fda15443b983d7105a053c24f83ab04c2083c32790c708de523c7b640a980ae016c3f7882f015211bc130405380b2016c15d82c7218e435c1248385024e1ff412f4051894a523422d8fcd017a43b40738f6d00fe129c877807105e651ec878827f00ae1294028846f014e1fb43f4882d08d2002c07b88f720820e142a890d70ee61602028c0bd21da039c7b6807f05e6015c029805100b62a1c1308887105220b407a87cf0fda119c0534a8788b63f3405e90ed01ce3db425390ef00e20bcca3d90f100b612941238249218e196c14b831b150e09941c290d7158f1dcc3464a8780fe129c877809b28f643c402b84a5105220b43f987ed151a02942708a8725c1221e179805700b6098441687ed014e119c5634469894e43bc0298051094a18cc23487cf0492431c31fc65b0d11116e13f812e817b02f403f845a874b0e9439640bd817a129423e40bd817a116e0738f6c817b1294319847708b243bc22e8453005600a431f807128f643c413f80571c4a389c22d9041158e09248638acb21ea1394a4d85810d1a14f4327872d09160ec444382950fee0c6c05e549b8ade0544a4cc3b10e592b2e2c2867b0e5a0ec414c4ac785e6026ca3d90f104fe016402b805300a2016c2528261105220ac41687cf10de1fb4052812b1f9a4b8408c861b0b0a1d743b983cb21ad2aee052826110621fc222dc63305e6016c22d8261105209fc0298051094a11dc014845302561f3c07b8fcc88b704c4059807128f643c425282470016003412490c708ee116ca4c845908ba186c27f90ef21e643d410e859b09ca07e45658ac70b5e2aeaa4cd47b21e209fc02c805b094a15f42c2853d0eba1dcc33d949921ae0a6443683930791507e052941f0245524e321847891971fe4465548f80ae016c190807f04fa029c9378834a9170224056427f84fe43c4a3dc4ad21da12a48778a9988b2129423b4a89821204b23fec831100909fe03784a50a1609fc0bc81732082524ca4b8fcd02fe435c03a84a50c3615e4a3d90f321ea1a3487684a70a5e43bc279865b1eda087486383b903f20e6454c427fa9161ff40bc81732082524ca4b84e1291e3f3407b817f21ae01bc03a805b094a42dc1c28a8904fe186c2bc90f30d1a1ecca4f852f21da11dc012845308b2470487782eb04ca20a4015949aa93f350c6a287c11a81522e252863308fa43b4238846f18dd))) (q (q (ReplayFast.packedGroup 6 0x398c3168bb329d6047c6f0944b29c2338466994ed8cd2336aa75c62b0c5a328464d866b1939533638e862b0c5a53ac3424a738c5618bc23d94f11cc529ae5398a6b0ce62882532c66f0ce62992741ce8329da09dc20a862b0c5e1c7436e87670f361ddc2e6847b299a04b40828a2719a630ec65e8c7d194206242398e10a99b1d9ca64c62b0c5e11ec5138cd3177231f4a668ca09d0753b413b84150c5618bc38e86dd1c661e6c2e6847b1d1a53246fb8bb31d060c346e581b929e3285450c847314412ece5d58bb308e62e9aa64c71d0eee512c09694df020a289c61d94c9197953be3f980b8a9db09dc315862d0e3a1b743cd86850e3a53ae30d8778a9d312ec94854e78c5618b49dac2c70d1601dc1ed45678c5618c44d342d1a346216a13bc27705a21d7436e91f30a1601dc03c84c10acd09de168875d0c5618b413b84c30d1509de03a80790c5609dc9488a1f19862ec464c812f299a31d295fc0210159380e7048e03070a375a13bc2d10eba18ac316827709824afc9da868aa9cb13cc24e54dd82b604da95fc27709820b443ae862b0c621614a25807502fe09bca6e8e830f9a2eda733c0df257d38fe2d68c9684ef0b443ae827700ee01e4261856787b6537a13bc2d10eba18ac31682770d0a15a4a6e8e9084ef09dc16885671c7e399ca6e86171c65399e71f8075025e09dca6b82c71756185c1b84e3f80ea04bc1688ded29ba3a44a6b82c71c7e399c1c28baa8acf18bc31584790eba18b4318826f0d16159c7438e3f1d2218dc64d45678c5a18ac3ae868b0ace537c1ed817129c6325213bc6dd23e60b443ae862b0c5a09dc96a824500ee01d434594dea9c71c9c2aa54dfa9be53863b287671ccd537e73787691d215376a6e862b0c5a33643358cd094d718ac3168a6b0cd6299aa6ec62b0c5a19bc3398ccea7a34f4455954db87ca53663528592a9af18ac31882c104dd534e9788534a6671b3c2399332a99b047c2398de8a54f176428b858e85a30b449538acd0a1553260c48e1aa54f1b748f952918c5618bc23c51f380ce01c407680f323e50b4616886b119c21f143d88ce8a4d700eca694e8f8e5218b431883b5076e110414b4e839c8637dc1c28e6e94e718ac3168a6d94d229cc3348a6c9c4305dc0974d298c5618b44fc89f70cd227d24d2c921231a0f82031c62b0c5a0194031868885a3332416894c8930326046e181b91be126060de81c11b6109de13b817b00ce0912168c2d1159a259a49ec7e325210b46566893d05a21b746948e2113022692710c97f0c5618b403891f32642330c6628cc716b619a42138e82934b34a4168893d12fe1aec394862d0c621b7474789a524d60a5c710526ba64624f41688729057638861d98e20934b05fc03d82c313493a3e4bf862d0c621c749848779058e4b9c14b8e218c5a33145ad8c05084e09e47254d29927a1ca4315862d0e3a1b74710835d26424bac96f897f1a51388635886bb0c560c4c8f183449a5318ac316835f25ce4c8499149a5857e0c4a49ec9a5127a2b3638e84c324d526fe2fc8acc9377064c0c7920a936317fc68f49a58d621ae4393862d0096012402789bf0ab613ec4d88e8f134924f636e87a5082a18ac316893d089e1134710862b0c620e9c1e6826f13760d7c4bf92e693771ac435d8313068e00e407092e6927b18ac31894cd127a269e15f826e927b24f436e86bb0626259e076850a927b533420e82d10e3a0ffc394862d0c620b0c48094d725d64a9c22080f3127925763d28d351a5124f61de862b25ce26ec4b3893d12ba1cfc1b7890710f621741c5811f134d535e315862d26a95336315862d1c434c8c34480710a150dc67108e1d070a3762168c415186509dea66848a84970b4413b825b06e2092aa6ac2c707a1534e082808924155346315862d299f01dc03a8688a99b01c407780e923e55326a648ccca9971c743cd54c98d621ec2a63c8c924a20f82747c5f91d1d531637e87b8a9871aa43578348a983478ca5e89c58db646623b5c76b0c6e2712a5fc2b905315266a4c814ca97b093413554bb86f60b9c1fa54b98c9a0b048cc4a998e622a62a5bcf73209207dc87a54b581c64d8aa59c04b0092087aa58c195242652b2488c6bf05ce24442cd54afa9560feaa56c19529560ff2909c72b242552ae35f82e705d245daa54c47323a9529e15f8272a7931d0ca05532ba65616d49e451958c524652a52c6fd06c9528e0999048a94305c40a952138b461354909549f8a32154aa4ec4990aa54a2e3f1928aa9371b6c18a5497a452065435f83fca9270654a41548f82961562a46c37507e951ee44b84daa86b1f7441e541f91b2209aa0ed38d08ee11642a95239a55223128eac639232f136c44cc89911b943de23e84bf232d43c61608272a1df12fc23e50ed86da1f9a863c67b0ef542de45184e69c4f0ef42ae87789c4b09643264acb859e0f7a55dc24d05292a663398638951b05f4543c0f1048523de280850b01ce13ea445c621047904f60138021027a5172443c15110df043c086872c90a7021c07080ac9063038c102823a905b1994344482986f60b9c1fd47fd8ca209f23fdc65909f212723f4c4c30a15191603c807707a11906079850a8b0701d4a0e44d9826a002c13d448b82f60912234c36705861186162877c88b7081c3da44538dfe111c3dc435b80f2) (ReplayFast.packedGroup 6 0x16742cf85212b8f135401655c58a3e134c2cd4829ab7220a2ae1c2d30dde38ae3c28e2aab830b1c34755bf859a4c0241ec6cf0c4e0974166840d0fba20f48c555bd8cd64b3aa46c2dd291956ee25c849aab73008c013819c9f8b1e843568fc4ab6f1e0437982d3084e236443e88c507ce1c642c9543586a20b34a1a82fc9de7028c2068ef2a47f1b7416e923eab6b19a496755b386de100c9d04acb86de1004565552f8c5254ba9dfc78d277d50363c6940c87e71e341f9491185d22442acdc4b50a114f3e3c093cea62f1e3498b5319809e4c628f7c4c923dd564e0378128aa7b12c4acd5525810a549209ec069027922062fb8880a5f71cf497d529d80ee4a72198c15f066154c60b19592a4d3012c934430182be0c02a8ac4c30a09092e313824aa9ff0394a8a47fd854e1ff2563c2c7158d513e3e2944ea8af1004a2b5451881e51429e0c5f72781196e25c865a8cb312e432c54ef8986496a029c2c100a551960b6953ca8b31884a9842a1854251628f9c6ab23e52a663628a98a89b069ca7f47fb89721fea8cac6ed23292aee20a944c860f0af4183491382e25192482c7511225240e0ac890492031d4448148ef856e2402428c78511dd0d6606c835929de214215ac2b515754dde0ba81289c6703847195291897a4a42259c4b326ed4c3625a930ca3cf09348f351d7807a475aad8c701018e0d327c4c1df03c63e22ad7c439291956b60dc8ff8a75b17d49d655ab83121642ad4c50d0b19569e2f98590ab4b495c1f255a38a0e1ebaad0c4c50b09231e16188c6816303b4058559f89821602198c54301fe04e2049c0e5019a0cc4049465b8cb61272acec56f0ab151a607c8165036251a2acdc2b302d61f8aaccc0eb1489565e0729362ab2b1adc35f84faab270e14093559181e209123f5c7eb0469563e076948aa5ab188496a558d81e60da252ec8571049290e2d58a57148616f452e52d581e24b528d9c2c52365562e04b80950d815626078850a8cb31964278849cab0f45dc0cb802ca4d305bc934526786e60e8493383deab0b1a9434f90b6ab07131c26d5581a6da0db49dc52cb8ab24b2c2a9557f8c5e18b439385532afb12d424e434b82ea08ea1a1c34b0d6e0d0aabdc67b00b509a61348256aaf30dd49a6557781c64cfaabac40307c1292e0748a45811247022d5ca450b4e16b42d58a4a9a8f295c6a385c91b0952b639594ac94c3081c2cf4a45aaea29842d88a44aaeb16e42d98d52aae705c41d4814c91771f9445d856aaae31624527556f8936549c24f556d80ea01c4122556b80ea01c411d556980525442ab3c4b700f5559625a84f30935558e2708500aac303b495f555f870a0f2a091c1130245557630e817d0b090c661c9875d078d0c3e18786af0631556e2798504aab305f4516555780424702aaac07708ed54e60bf9538aaa712fc23b4479897e11e24e2c26b138a09baaa8c4bd08ed553e0bf8773098a1602aa6c0e90159116622c84b308ed552e163807aaa930ae41e855478d5a13eaaa2c203280d550e06a80baaa8321bc0a7553f875e1cb2a9ec103042a053a1d1c3a30e5954ee16091c6aa730b1c1ed5537820a546a13fc04704fd54d6127837e87af49bc1eb553380de01c41d183d0aa6313040788502aa5f23f446f8656aa5b1a1c16c8582aa570b1c34554dd83c65372a94c4ff2529549e37c86608117022c04686c0a97b0ad4a5e552583d60c8405c552383d651b2a90c21326c5547e0b994069a0327444ea85f313bd28b601c80e900f513be27784f50d8113e668084f9145a17242e28a2e945b13e452185cb19e113e62dc85b10b6a28b227bc4f709f21b02180c543026d0be617c86990601508e01a815f008612c4a11551d8216477aa8dc179025546a603991a8aa330a5ca8bc023019124f606f893c8663024419880cca36703cc8d95515866a0a5c01180ccaa2700dc25687e4aa2312ec23b550f810a02e2484c9091d5206a4759550d8e8e09ba13bc6dd0e3a09dc3ce4dbb9b7606fc0d48db286230c4418b80eb0159224644888deaa17330c3348cc4aa13023c905547d81ae51f2a83cc33084630126f0cddb1c6e397c1c38de0aa0b056407b8134aa071ca410682090775333e3378cce9b7738340d38dbaaa0300f401c8316a9ff036ca3fc081014938e6315863128fd37960c48c3a9bb738e46f283811bb538e61c183851c71519ea338264a9f700dc01a8e3ca9cf539c0dd81a91bad539e6f281a51c190f5e3ff83d6a99b00cc01b8de89c3b38746dd81b91bc938760dd8e1ca993006402f80ac9c67021c0664e1d837e36c2539c80d026d09de53982770e3a1b7430d879a9b8338a40d28e1094e729cc70e8dc09c57236443e83e49c3b1c743ba8e138c5618b46f6c4c326a937065398e210c5618bc23d94cd0ace539c6e08e1d1c5638cc7148dd90c6e1d942968d569b8329cca7e94e71c4218ac317847b1bda37045358e911d1a14b450c4dc18372384ca458dc12992372a709c1a529f6384aa7ec07100de0f6a6f6cded299237daa7dce1b29931d94a644e139d2237b470981a514d553e603b807907b529ae3158a6aa9ef05bca7ac20b047553ce0ba812ea9c30f840e6881710fd29ce53994cd84ee1c74741c6dd1cdf187c3cd4a739d0609dc38e86dd0f3629cca668e6f0eee5382a75c10502595386315862f08f6)) (q (ReplayFast.packedGroup 6 0x5c763a689bcae3714649fc5719ab16066a4dec7330a1e158c3f389bcae2f141c2c7571591861632978c53525e21632b89c7c1198d5c46462970f91464eb2b86d70d19953e2e0f38f8a8fbb1bd426387dcae1710e4619517b831616c48bd887f24a21f6448d970aae1b1f1c663568b89965a2ab85c7930d2e57ca8d6c511023e1ccc1b7818908065bf42c986a50d4246b41f25709818e0872b83c6b70629571eae295c70b355c163758656ae070fdca75900e95bf17bc56f5701aaf252ec14b56ff85a60f92b7ec36f0e66230c46487d911522174928853507160f943b186a311d95bee36288d8a9ff0adca7f426b84d65af403d55c38c52570aa00c42528015be628c919cadef114c8e756f585a20f82b33c3772ccd5bce3da87b107d65bc635a9182addf02bcae8808d0b415bb60ca91dca39f1ed48e787b0add71c843cf56e9a6524a92ae5c16d2b955b9e05194eb2ba23aea90ec6290dde09e490e56e58bfa359ab71c2790cad5b3e2f9931c937f1e148c696ce834306242d981a0936326c42fe89be936326c456f56dd8de65b72b70c62b0e8e4fe2b6fc50726215b763788b70adb712e42ac56d99c66085ab6bc2b706c15b560cc8197241502f603980bcada711143da520583124812b68d18d2d4d5abeb5783fcac3710fc0ca961aad9f5a9c47e56cd897611f2b65c18b20a15b2620a948cad8f4d0c09b5659ab165962b62c1c51d955b0e8a49660ab5f0b74ad750ed8e9e43b2b5dc5a72d754f8636e827727c1003e0078136ad831d1cb5fc6d90c995af601f803d0c995aee2ed931ca5f7144497d5357a9f24d5ab5cc259071d39a61b68e68ac33143cb0c56b7849a0c4a08ac1490a3a04529f3c62927cd5ad61ba84372baa064496f818d24155ace35c872cad130dcc39c9688ad6310dca5856af85ba106ab1fd63f07c95ab60c48592ad571ce43bf96a98a1e5932b53c6a30e2e0f7ab44c50f2d115a960c5818514bd5a8e2b79476ad4317b496255f38b6257cab4fc7452bb55a762d885c914bd5a6e38f85a0ad3306b4775569788e6560ab4ac1952ba95a4e25688baad2310ecaee568f898e2362b46c1eb1f39486e36986f524355a2e37a88d8ad131d6c43b56878312591ab42c04d009e1992b41c6bf0625592613d883990722032a37c74f28dd500ea019648ad0301e414b56478a22591aa01c3750306500a32ac6e30cde1d2c32a567f806600dc29c564d8c52593295fc06f257d59f6267859ea56f00a401592b6acf71104a04400f801e2032b3cc8992cd559de2989675915a23b2b39c6290dda2362b38c1892cc259be92b83e2acdb1464396566b8b5e137ab34c8bf20a1599e1bc802caccb1c0426786c0953311cc54c56638112068ab30c18920a1597e14983b6a1c7438c0dc9008a9b722fc8d194daacbb20640e6565b840e08eab2cc12303455056828941503a15696ad29050acaf0694849565590f6594e2c986a111fd593e0c4964eaca30624577564fa2924142b26c75711fd592e28886e905a61e1436490512c6e1c3c38b9148ac33158c29a51498f0a230c46488ff24a21a8c1f350518b5e58627c4d0511f124522b24c5110b66591e2658592ac6f16bc2649636ac8b44247ba81f92095590e01e8039061d5906012802903353e060f38f80aaa71174aa9563f8e2e2362b04c5af2c1158f6a7e91c8ac77028c36b82fcac7301d40378360ac6f47ecb0c5635a01e3c6c0dc90e6ac67434c83681ef207558c61618360ac5f41140fc8f6eac5b3dac81f81f921d1450e0e281c721cd41468a485290a5e450a81ecf71208e07e48824ffd9ed241640f38f4c9ed3078c0ef8f8e9e973d2c7b44f899ffa149c7ff4f69a1ba40f40fc8f689e973e2482881e71e9558ae7d08fd503f23cdab14ceed1d3607e47605627835e41bab12c5110bea588e2658594ac4317d446b4f4983ce3d22b0fd4ab24260feab0ec59d0b3e1cac35f83faac370ff435b87b8ac131cf423996092c331444b085617a126436c0d38f10ac2b160c736531fa552225c98f5613837606fc75f56118992164a045c08b0159583e0dd81bf1d6158361888089062d581e2d79606ac171f9c46a5609a47218f2b03c73d0d8a19cc2888473099218e491c8592ac0b19ec3305579886a55e2979d5db04d611da908c0252421192e3a2867b26f21164325513180e601dc11d512fa2623fb4294912ea5c34bcc97081bd03823ad2b01d001212606b47885601809e125c01655ff85720a5aafec6b50b4557ee8fd8592a3af475c1a2834d057a578aafcc173029d57de3438e6d81de08ea734ce6d1cd21f9a6cdc66f1b3557d637d828f04ae43c43305149a29240042969144abe714442c955f18096012410e55ef88b24664af6c4b9097d4fc69f88beeabd7363469d85ed1afd57a628886cb0b66579e05191eea48f0d14923834ca3b347648ef855a8c930decadc83fc897f52e4346919884d7576c03c84bf04d61922af2c0250a45496e36d83050c92193425f925aabc703941b455e1a956484c1fe55df8eb618a4241952f11da0e6c45a854aabbb031c10d55db8c9a52e413555d991c6195aaebc375283614640cc851f235e0a3401655d586ea10dc1fe51b985c610ec1fe46a789921a9c46c9251118a46e2ae9c7d90b21574604480aeab9f12e434755cd909621aaa57c195295d572e081814eab93) (q (ReplayFast.packedGroup 6 0x595617b97870e661d3c1b987852716114c65c965516b1452641382f708062eba413ca1d05ef0dcc3a7978d2292107c39985110b660bdc41393b12f0e2a8c2298b50af1b285441397870e9e1ccc28885af05ee5e32bc7d3bd0fc15e3639983730f0a273c9c5845313d64ad443d93e71445209e1ff85112f0e1ccc3a783730f0a5e342d788272f1e46b48a49661083a230c3d993e717695e3e51091b714515e363a78785142a46b45d353b18a221e140c4966127625692bc3d13b0e9e3304bc38bbcaf170f0c5de48278e66189ca4d84730d9e209abc4c7cd19c95e1e3c291ad145546ee11281850bd221448dd81feaf0b5a2465657678e9e0dcc512976716c15e0e46188c911fe494435183e4af031f1c89d8ce4aeff2acc17b8cbaaefb16cc2e38c72aef7169c2df8a1caef332fc2d98a28aed701dcbb557778a22143c6b75775aeea17242e28a14aeeb31fc2e38a28aee71b64b5e577180de140abb7c5192326186ca4e539980e64e62bb6c0c7234d5dae0378504aed3028c79053a186e610849d05767883e4522bb2cb3906a22c1abb1c3c316715956337965485ef108417b52b586e64ad2bb0ccd70ce63392a48c0f729215d7e16983deaebb156425a92f4aeb7331c2ee8cbaaeb3321c2ee8c88aeaf00a409553efa31a485c9f74b2b8d922caabaac04500860e82abac1892ae94fbe9f78594ad1f1b4cb4757538c4e1b3cba8c7850de60b4c46c574f8f0a0b3c36588d8a29306248a445bb8b7616fc518572d8f0e5cb28a4c7850e6614448a4513b8f821eec89d8ce2ae63112c10d5347a68e1ebab6fd7310be65b7aab4c8d70de6568aa37d2170b2144ee89d87c1280728942018bb6a2771d741c983d3280646dc3e08bb7144a33441e18c9f18f651bc239812d2ad244eaba6c22f1aa13f162e68fc4ae7f1c04b9f574b8e024f8aba4c5fd1ad924a6928892910fe1f6428b85ef0f5e1a742ca5747997e0624514574581465d0e36b84dcae8319bc8ca573f818e0d1ab9ec5cd19315cee3408cd0a8071f04a018c9eae730624b08c5b72c21500ea0187bb270f1f046714827904e1d949c35403a8061f0465d874f0f0a2edc8d68a24ae6726fc490540387fe5ce436e97330b9a1e6c38f87c108462edc512940310b6468c9d581830b39594e0c49652ae730f7420b57378932156ab9ac5f9194d5cce3e1822ead0f16ccb4357318de217cc3d7533d8b3a167c38f933cae1b1bc42fc87aea8071ccc1b9940296e71bcc5b956f19e1a43540d3908eacef0b641a3559fab3e05fc3114b3d88062cf2acfd59f0c452dce3788b72acab18a408492ceac7f238c967549b8c4e11ccb3b53738b921714518534985ba526a29bc537045e30126f5c40d11230b341a8963a90cb17249b9422fa6921074399822f1bd610f45ad889107fe287c5d883c306da047c1c5885f10b6238c432963f2ca92246b8691b7198608bc9a48deb087a2242b2ad38b1989111eb7887b0845f08bc1ff8deb18660dcc9a4841d2caa111c5ad938b05a633141ef887d11c61954663422f845e46dc6618deb26925954223889196b64e2c63a8891198959566f58537239d51be1e1811f08063fe2117cdeb18664d2420e85370e66332c50f85c9081651bcb448511195232d4b7b822ea98b525466651498b664524b2a94c4845f0dccb7e938b030608bc428887d10f6238c434963f1b261f1c6ca572f85a65ca2b96c70127c15cae316966cae3f468c48355bdae3e1e6aa01c3c32603047c201838a912356f4448930085ef0dcc3c1818b05ee5954a01572987be49369268792ac331cccb0c422f845e2e1ab8bc11f20515c4e2498462ae171b943788d30a85750ac48a4663a3321164331439d84f221ec434839ca35b16cc8d653f792461eba812c02703352e1608f87e727ed08c628c9025230908be3e38b8480ab08bc02a8230abbf1bb4aef55d990de0552459d5d911655bf62eb91dcac7f1d3c13c92cf0ece0e72af7d18d0fa64f941ef558b8cde214493892ceaa9b17242059688a9b305c40a847dd85a61f72a62c189280753641f353f790b60e2a9a4c7b51bd54c063999348a04b1264a4e951d0ab5195613c865485ef10841b9818b22910bbe17782f711b114de29b8a1f0b6640942888c332602107421a84372e162d6c5568ccd0de617dc0c387492e2e1eba980d713143e5c348128c332d922c6c29b85b3199a331ca628c892806231444b920918e94ac6ac581a2a04b14dc2888783143e2ec40c4811f0b66100cb7e966118e937aeb898ccc9533101c16786cb2c7d14de66387c10a6e3334b8587b48a6f331c29b8a1f199a24345ad82d31762100c1b787b5083a0f7c43e92a9153231d238dc6c506a218ec95893008af70224aa64537ae56331c66190252e525c3465a8bb106de287c201811f0f0a1d1c13b86dd0f0e1ccc3ae8a892bde32a42bd850f0ac61d346f5871b0fce218c453838f27ee14daaf7c74704ee1b743c385190e5a1ed49c583af2bde156ab95d72b204b32d4663970d0eba287c6618c330c561d1cb8d8ca90af6158c5d8811f2e5230cc31587472e3632a43c3970b298a2a2464496d3204a17ec556572b87ba5c346618417236d5ca63e08cccae4f097431d88db071d5c9698a8556934b1bc40c284290bfe26943d7572386de0b3c12e83e505a20e3ab90c403080e2c22b8fc71f0b35) (ReplayFast.packedGroup 6 0x588abeac4b5093d5ca61b7873b2e515f4e3a985fd0f5d47f63ab91fcad671e2cb5985a2aea7131cba98924afa31d443d7439d8eb20e729c4c51127114e5e2018189272d5f3e2fa8590adf7189cb7d57cd8e2a1c24387871710ed1a2e316862b0d1543b63a090ecab771b3c39b85b50f254abe078848a88bf1994330845f2b750cae20f92b504f24abc19557cb86f60b9c1fe57c990ba0e42be3cf0f1ff606e486b51fd8dda47f2ad3c4cb2b4d5f163a0811f071d510609694eb28815f0e2e586d326d959b63c5966ca4a71bb4241862924a55c5e2d99716af830864047821ca50734d494157bf81d6303a8a8d00d0a5e4542bdec4390f695eee9c58ab0a7bb16fc9ee57b98ce619ac66c57b7981208bc61c57b5987a08bc606481da4b2323231cc785103911c623886790c7157f6afe87b8af67170c52157b18a2e062c2ca42018402165240ec5f50316132cb45887d118a206e48f87190b2907fe0c584cb03fe206c90b918d0b2a1c6492f42019192207410052418c4e490230cc5bf044a18623eec7850fb95b5e2058a2a90cb1094432529b8e3e15c494d536b8e9a4daaabbc0e5066a5b5a871c2052aed22663678899247d088e37c84992e6e083c27d41cf844602840e74f17a1c63c5abd7c16f0aa95eb6213842d17e95eae2b48536af53235c97d88c50eca4aa491f52418da24902b4bc4c72ea5226644c9696af4f067ca4582dd06292d165a2842316995e9621483e2af47028c793568b85a65a2a962d2c50b6247aabd0c51108e616bc29c579f8e3e156a9f6c7810de2131c46c887d124a4fb41ef4815912e2052459c8b30a955e762399168ae231ef46705621ae22588290dc5cb24355e6e0798504af33496464757978b8a48fc9508792af2b1f2c6645793a31a1f4c9f283e2a7c3011c02293e08927124c2ad55a38bde568c47d49e986a227a25bac6e70dd22dd2bc8cc9f193619cc6505779aef217242d88a1caf1b4c9c7ab578b80ee01d4bc3c6890ef95e1646b88c5112e132423986cf09b55e0646b923927b14f762ef93dca677023c99d577f896e127abb3c08f03355c160778368aa97130caa555e78b6e579ab5cc4cf2ed9579e36b95e6acf316e49885599818e469c27e849ea9a7199c31d53bfad76047c28894d2a45f0b84ac0520786da1d0447e50ed823e5ae2734c023004e068a732c5192661397645184ea89b3202c41b84d89bbf01fc05c49bd8e5a048c2cb81a291b70c14a5e486190de053242fc7430f350e361849598824b200c09243179dc6071c7e44311804a008c97942f7a47e11ccb3c40ebacca30fc9f38ceb194a217c075978b177a0db46408a2b0e660bdc08f879d0e421d1c9178cd70faa2c9c16e831104b20e3446d93d885ef1b7436c9761164e0bdc66b40eb9456329466085b30f061d3c3ae839301d632cc2b183d32f162ef41b6811f137a377ca258e6481d7329451580eb020f047c5de40eb99822184652851114561e0c42f873327ce33acb328c3f0eba0e4c1e9978b177a0db42068b270dba0b7408390ed10b60e3412c920f062e03aca458aba820f266c4cb86271bbe335c09694eb020e1d1c9df4861994a3304288878310be1ccc3ae839310c2229cbc583d3177a39748764861994a144451585b310be1ccc9f38ceb0a723204239970490bf32943998a2b27ce33acb328c3f0f1a1d3c3ae839307fe0f4cbc58bbd06da047ca14885b10be33043c185b30a221f9c73486251bbe1e5c544485f87fe3294b328c3f27ce33ac5de873314565e2c1b6942910c222b440b885f112e047c20a8b271902171c05181d12c32060c65991851926481c66685cd23b90f561ea92ceae1b09e466f42f7881a0bdab82d1b719ad39a63a7875d07260f4cbc58e6917794c4628b85ed26215ad603b8244accb08bc89d8ca489bf16dc26f563fa40652f433051438372450a324c2e70c9156063c59664aa4b0364a92413d80c204f2a01c7532e194f6639e93d8a7c31d44b8252b38f0e4f82942c6bb2d6948fe39e92848c771b4431d51d5882a48fa563c4c5158d341e12789a696d31cecac04b5f8992475237fc0710d1d0bde368863b04ba4aca117c733045e1f1ca0182f71a0e172420586ff27160dcc5b486d30f26245448791a3256a2d5cb558b5e8dff1bfc3dc841d2f09341e11787c714490bdea0182f7045e1f1c39987b50f624dcc20e86b52306060c5b486d3144a102c92693aa96d3500c3da841d045e4cdc9c587c71462341c5b4840b2c7d500ebc0822ea7cf1f1c67252e38d9e5a5a8a4d2e3220a3f540e38eec845f45249f39403045d58fe3a7963ea8071f341ee83932806473c3a7845327162d8466c841f2c7f4ad41ce887d0ece58fa9f3c2f722924ec49c583dd0726338c66e976727ce4ad49388654aecf0bdc8a493b1145259562018bbaa7cf5bdc5b2439d86e60e7495a53b18b9a209c99495bca74311cc66b51f988062ef28a4c2f7227633ac6408a2b2f12171c29b85cd0d02571423d8cd708e61d741c9978b07a6451217bd14905ee1f1c65d514986e61d3c89d873305ee4524288878f09f21f1cbbf84532ecd45265158c8108164ec2413c6a90f610bde8a482f72f0e1e144138715197631cc3649259266e1ec46438b590dc2131c16991f92569209e8a4882705ee5e1c39983730f0a32ecb2a8aab274221ec9f3938b1971))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec458d8c8916b631d466184cb107910ce20d84328aaf331c3de8cca886700541ba843725be48cc0a5857f0f6e50344e4871f0ee2155a09dc977194a10dc32d897702765b24675413b8cb625dc21b923302960dd49688015250a4b7c97f81d50a7a0e4c1ee94bd15222b3c6758743025e28ac98b93f9023e575428d851d032200b4146829116ce33941b183511f463fb47ec843304ba220c66b880b240604ec563815f1fe12b3e4bb8b26952325dc5de4a81a3725f2c14b43f7ad5e0fda4e5c02b052212724e4c18d0322005497f843724660ae41f782e72c025c024c2c0bf01e208724bbc4370f69196e21b92330f6a4bfc15c801506ea4b440178ccd0f963392017c14b2b3a15bc8ce871f0a361dd48e384ff0cb500560178453002a265c135c7bd1311005697f843724660ae400a806907b50056499802f08a6265c21b923306ea4b7c97f82b91392060c01784532af20ffc135814b002a15bc8ce850d2812567423f8275130a25cc37587510cae4a4cb08401580ce0ef4245899112be5b243a180151306252c12e873f1fb6265c3d689770b664f6c08f97c9118509ae21b8375292e25ea00ac06900ce005436c826a925716fc9df402f886e4bfc91982b900d20f6c21b89cb291a0ffcb6489c903060dd4a4b89771266257c4c8977915021c7c01789830db65af2017c92b005e02744b94a81886e052c97f9233057223a49fc87710aa9272e21b923306ea525c4bd8977126616cc5408977126610dc4af811f129610341ba949712f616cc20d89cb2e052a0601d803f12ee24cc4af811f129610344ac80672c62005401e898906a23fcc7f58fd90f320974b4f8982939710dc1ba94970ba92726033801525fe10dc91982b906ea052c8dc82970432122c10c80670022087c06684990c4215624e1d42b0f25270638f937293671aa4aa349458a324dca4a1c4cf27dd240633d8c368a2b5f54bb6445f8df60a4c22f92b28a2757148d295c8871730e461e87c71875096e01e953a846308c461c825b0a2633946718515120206541c54901ac3a173448085e3136626d4b0f49019382270cb0f45158a2a32b42f18cc68a2b173499e819507d653ac28a8901128a250c6a085fd15a925164ec85fd14a5250e08f85c72e55240655f85fd19f5145654885fd17ad144e28c8513139627246d38515032a498cb7645159392272c28c89010e8614541ba930c9203146448096e11b3a29dc5f78d61023e250c6cc85cd1a1257148ee85c708e611eca75901a92875e24670490199c203ac604451595fa27244e585190f1614546cc85e91a7246140cb81992416468439645158a321e2c2e691dd254a1ae483245138a321e2c2898515099e4614914819703322a042f58afb099e48a48c28197128606644a2920b0a321e2c48093fa950327044e18d971aa2482c29b8ce112031d0c9fc93390e59145628c85130a2a0654b768c8d0bce27044e192631b2d145628a8af10bce2b3a28ac5eb0bfe34c2289c7ad0a2617fc67185192662173468a8a3d19de477495285c70d5a1e841f58415165a5744bb4451399c6173428991dd254a0fac35687a08a271734b7691dd254a2a444a2894313b22afc56a9215023e171ca5d84152dce2a0212dc23104b633942898515120248d29b9c04b009e156a480c5ff12025dbc64649018bfe4dcc3dd8ce10ade32348c28183176e289463d949f08fe3364be1891711c610449f089010cce1dd43a28c9f130e027466853738b4a4dcc8c98d14a673476402791a0a61b5c6cb6a96b2a46b096c55945158a2a4f128d0c37b2342476228acce50bd6331a289c25b046233941c5ccad0bfa2aca12dc23119ca30e412d81950f7633844c68513086e262466c961f18f61b4c1ff8c9f0b8a1ce43c9891510ba22a46048a25176e047c1b6838b071e0ef412c864b19a211ccbcb93390a75144e4c6851284b71efc3dd8ce1131a096c289c9892961096e0ca87510c52193c3bf84371812331c63d86d304b6167c2d185a50a1a28945b48bb684b7133c64685f9195a15bc986949e813b047cbe18919102e074404e80a1039a2454454891725521ce436984732f2e4f649be853b055a12c412d85130a2a05a491a572b8f5a4052b0dc5c708e6406aab9c4730b8e5f727c2c3770e5908c63da8231087e30e2118c231187135ee2ad856d093908c692c87b5191a3e1455985e90bf635ec11884469af735ec9d88d70846306640cb83f108723024118957319c64ec43a1974d19c155ce02785190f161cb4b95862f241601b424e5263ac3e484c3cb96b29f0b2acc3da8c8d0872302421e85e90bf632b46638b61016e289422383eb032e4d2c9318ce1176e0f4c20883c31f09498e9c5851924c655cc94e814cabfb0654b0d872b2bf925e64bb897900f55fae25a91db0a0a13b436053c382064f0aab3c04f2acd5fa63e28ce8afcf453479081c520295f963029562ab9b490cae6832e84631464a4f855b04225472111c519099e088c11857e386de55d2bf0d4fd09155f7e94991fca71f454c807852d22b90cb6264938e86530cb434f832886571bbc19549298ea624a2a23c4b50a092e163c185110e822e123d1c6dd082a0b74a2387a2afbb047c80d44eb89964c4499684eaafb706e478a57d983b23e4a9f7c6fd09f50f9e2f7851712524fbc1f389212faf1a7c3d756238a2e) (ReplayFast.packedGroup 6 0x335c9af8b270e7e1b449918667020e5c9a1dfc62d0c620aec14c40858e3a1aac00792ff08ae39c43ce808486b32ef423c8cd6810b366c72f891b1b561d6435886b90d761ca4312862b0d5602141fd8bbd23120fcc6758cd7198228ac36685b916d214446524085977a366c72f83710c5a18c41df83c11b6e392414c829d067a46f48df8075057637447298de11cf636a46fe808502523832042c08503d648cc1ac4da9820636a26dbcd9b1cbe0f0c1e083710c5618c41cc8dfd1b6e36a403a816d04de376a6dbcd9b1cbe18ac31686310c5e1c74081810b1bb63834a6b826f1cf601e43288e75093a127c91a8147230a1dec5808d8d031631a26d4c14d03aa084410582151c1a388c6e880d72a1e1fcc40f822b0256539a48dc04b009a4f8232bc6570822100c635465794fa1014509445788ae09dc5de8b27081a28aa22bcbbd19d61044515424b9c0a37e41cc8e08801f0dc4316863106360a74007844b2672392a007c37106361aec394845707fa114412583fb0c5a18c414e930d1c0a28ac32b8e1f041a373c042800f06c5195e0d38db706120d8a22bc62d0c620dc418d829d1336265c986938708a2392a125c31b06e218b499c93e6801f18b466f87590dde26544cc862b19ae18c41b8831b053a3814725845103aa36a46cd8e4704ee4fbc6758bbd122e245448d873706da092c1e088e310d20e849de865701fe151422b800ea7cf18b41b8863106360a74725845127ce0fac1b8935f0c5a337c318831b053a39146cd871d0eee199c96788df0fa612c49f7c62b19ae1ae4393827719d628ac5de86cd26da16942dc85a119814f9e35d87290c6218bc1fd8191031a266c4cb802ca7c337f41cc8e4887b301dc03c83d88963369467244af895e12c474353c58c5a18c4a5f53bf893a3a12932c71d25d60f4a6cdc5671b352cb63168cdf19ca18ac5964e5799ca395c6664e97858656326cdcd9b0586384c1b8871d2f7e4bac6744d9b9c260dc4315862d19ae337c67286691c86396c3228e97199a1f2c6758277164e259c6cd4e9786e25efc67493090c5a337c672862b19ae19a435c87270d561c7430d879b24ca3a5a9c3c18d0322482a9afd7bf19d14ce69868b66a62f30fcb6b8ceaa5231cf4948530dae1a303a97fc62d19bd4b0e61f841f181d4a4e1b88c0e9c7738ec6ebc1b9034e375a345c2c50d153a3e245824502de08fc03a8e8ea5231b34bcb4e6185760a5a71dd2c31bb1379e71d8e61070a379a944c4cb2f9d48d6316862f0aa2127a8d0c16f047535766ae866b1ac538fe1128a2a9b370bcc6e54d378dc61b9c69b437186e2339471f827723420f344cd89971b3648d498491f3252948d670983709c7f2ef42b392330c56335c3168b2704ba37b47214d9b86e233943158cd7199a48cc70987cb0ace33ac5de8e4304ee11e612e8b2686e30e4c394862b0c5a1c746cd868529a248d493187791c7e13141d983b70d120b0423c9289199a15f451591ab02962ae45de822506e14a2610582429caf1f2c67544798c5a18ac342871d0ef21aac23c861b10bd11e6316862b0d0a1c743bc8e570c5618b4342871d0ef2131434482c10c5e11e4a7d829f0eba1ae439386210c36166c66b899919d6329466085b11cd638b474480df02ce4a2272bc6b90e4e186c72b92658b3633acb4e8ca4a4c718ac3168d9980e6366291ac62d0c56366c342871d1fe1366e672862b0e3a1ddc6cd8ce929be4a446528c8127423a326cdc62d1b3548ce315862d19ae19a466f4da596ce0d445934d9b9b3619cc3348da49b3718ac3168d9a9b4f369c5e84d9b9b36367a914c7cd2fd1480e35886bb08823a3c1048348a34333a43e38ceaa0cb08ec1d9820b076d3fc63bc84c526413f6e27080ce9f47042ca844e3f8c5618b438e868505764d7c3444da78e3a1dda6ccc0710d1135569cc8d4d8982142229bc537199135069f88d608e370b3438d4d3989861a2a67dca7b17e2047c6b141079456041c6524cef8ade503a5f9cbf314fa047c6b24bd199d633943e38ce8965b19a466b4af194f61f1c53e4ad59fea1eb47f64acf8f765c42521c4c91079005621b802f25fe48cc15c814b07b6005452145378a6e3552548c7c305d11f263e494c51991290e0bf817b14860874279855892ef25dc673971119d125de4bb87bb27cd25de9c38cea8f931f2467387bf19d11f26a4a87c885d314dc64c413b85d20644aea4015802a0dd421b92df24664bfc0a5817f12ee06440c6813a948701dc5214a818992132c6364a4382fe4bd24e4c4c124c9261625a807a92ef10dc919817702fe005497f82b906ea4b7c0a583fd15020454174813a91075ecc2d58a430b7e3532219c537199104ee14896012e4900be21b801506ea4b4491992ff057200bc1ba8437292e10ccb6484f925a204bc09d85d1110625dc50f8cb51762047c80a87ad2e2d25de21b813b08665b24a27488399461efc64c4433802a10dc919837525a24bfc15c9497005e10cc424c83f143238fc64c483faef6287c2d98cb48aff20fc4244433886610dc9198375292e4b7c97f82b9002a4a1409d92d1005e1d0c9fc93172baa146c0c8851d005a0a3414885cf0afd196e5ac8351163115fe3a186810296196c2ae857325ce26142bf87c519762edc64f8a25191a2f449df465b8eea1a2425c948e8aff1e04b6e8a1f196a)) (q (ReplayFast.packedGroup 6 0x4f141d583a7072637fc1218e7c801b003472680c91bfe05643bd8033008a202433c87df01a603dc028831b01a6202444684c1096a130c7438e851d1a0c042a1865103aa02d42448fdb1ba5003672680c91bfe05643bd8033008a202433c87df01a6202406486791bfe393441a888d00a2130425a84c31d0e3a1474685430ffa1944006848680a339340648dff02b21dec0198045101219e43ef80f70e521c8c316871d0ce23a1ca7193191d0a0144180839b03aa39f413d8e5501be0dc2338ce4d019237fc0ac877b0066011440486790fbe19c40bf80f702b2240c09c81d5073639f413d8e5501be222c71446799bfe18b431784a50492115c74684ab1d0a127424f84f30a7a3a2c6e981f91205115e16387731a71092625287290e4618b438e8e870952538c6d54243aa0a07ec74540c98192395416181710cf20f42064c6b10d760d3c064834701ce19e40b888331cfa1aec358834f01920d1c10a8153029a00841248e4d0546011401982431c52058443687de848705c433c88331cfa1aec358834f01920d1c10a814d0042032c12181528493034c06f80cb1c52090e27982430c424aea064c8331cfa092406980dd01be03646df8e291ba6021c10580c88493393415188331cfa05c433c80450066092441d886d0fbe05840b28e291d0e082c22b824290db18ac31684a518364d54746483b906639f47268045006618ac316883b0fbe129460d952b1d1920ee0b8816129ea38a2124ce4d106639f433c80330d62498c7468c1b04920584714820b0f621142419c41d166519e6358867907521f965968e7c8ef70a9c345ce131d1919e61c988091bfe056407b81390ce33a2c1e3c53d0c5a18bc2a085471d0e5dfc742427b83aa09ec6e980e50672548470881d706e34724714427b83aa077c714817b1cd9092602282a70fbd05b602280431c9a0eac6ff40ab81ea03bc0558393073237fc0b78249047502ae055816c8493082c1048e7d06e2374a0b6c0ef077a09d4394871d1c7205b4124877720ca302a124ce3d077a1c740be817502de1dec6f49487070a2e620b6c62b0c5a130c99040f5854a011431586310d1600ec41d8671015619e44c28e2901de05d407a816d078e37fc4368873100e20cc13d800104921f9471e82bd060e36fc06a8dd3009236a44e4807b1c223a1c25a83311d0926163388679015620ec15280450c5618c41e4886d10e620cc13d800104921f9471e80db060e36fa0b6c68b02da012c3388679015600ec15280ef01ea0f1c8d9886d1d1a20cc13d82810492194471e8e85057a261233cc15702ce05747148dff01de1ac474587b1001e1eb433c467190761a2c01d82a5008a1ae435d862b0c620e4c1cc83951bfe39f402581032786482c33881d5042a084404c8e291ba6384418381671b4e543ca7d93b690771a2c1de82750c5618b438e80ab107637fca4383991b9e3a343bb8c1d0cda30826e7c4a50c5618b4990483b8076012c0b68c1b23663a32345c62b0c5a38e434583991bfe20ec2528c1b26423a3241dce390d160e646ff83951cfa20ec7148da71bd238f41c28163299a0a9402287e510e6373605583ca9b4f035c06d8dd31b7e085419c808701a6032260dc4a5095e12ac91a8e84907738e434583951cfa0e646ff80ef29ed1a2e6f48163054a38f4124838504f620cc43683c481eb38e471e83851bd20924077823b235604ac0ea8dff01ea0e640ae8da7107204d2055c0ab0eba1a2c26287691d0d19e6a7a8e7c8ce30e4c1cc83951bfe39f40b7820b029902ae3b38e8c80bb373c1de82750262521c1cc82a5008a0f141e48dcd1c7a53ec124838104f639cc41d805d01ae036c06f8dd31b7e395404380aa80bb1d74315862d00ba374474686710cf2306a6e8c62b0c5a1a126e7c39910da201c4198da7001604d40f18e8a9b9b0e6415280450c5618c41e48e3904e2535c72a82eb1d1a037c1ab8855106e369c14080010ce21f8a6dbc07f0c5a18bcaa184e109ca55f47424daba6323a126d3c2a5073209ea6cdce7d16671ac4596ce8b0f721eb400743718c5a18c418d8327053a39321acccb704ba2c62083c6e50dd62cca042c2bb1a71003e0838371010a003c20e8b2d16ce041c35886bb06b12cb6949800f083a1aec394841f08562ae461f899b132e4e1c1fe4359965a0d12083c63104ee18ac00782710e3a4a4c6cd837126be0d643bb86671c6e390c1ca83bf1c69003e1b88c0f001e041c596cd9b17a218ac316871d1fe21dda007c00f17790fce1f98e44932b1f1c57e424b81c60d2a042c3bf1b36369a007c107010a003c1258b2d132a060c39387290e3a2ae451581872d663302596c24b0306041c04286bb0e520ff420c424b8d761ac40079305020e02146cd83710c5a092c4ca83450692383c8df8da91bcd265621d841884971aec358800f260a041c0428d9b06e218ac3168631165a46ac125834705320efc0388075053e04a47048dcd1c0e386c1e08041083608ec9198cdf19ae0bac700866d132a399a125cda91c1e0cf41254da9807618c4317808f020a00b2596c00f020e02141b886b10d7618b46d491bf29ae0d1420c83eb165a386a6d4c107010a366c6f38e0313bf0fac20c491b8d8e1b346ce4479ad4a59444ef44578ade054a1f9c3991bf5003e0078b66820f09dc315808507fe366c1b88bbd06da) (q (ReplayFast.packedGroup 6 0x70452840ab81563a2c0018de901f2049c3088e28824f05e4ac840f981563a2c3068e8681573a2c0558e8701fa000c6f487270e521c742e785872d66563c6df81211ba603e403a8128824301246d440fd8a7a14fc07dc0f51d0903e6745862d0c5e03e4abf8d1f0946139474240f981663a2c0018de900761ac435c84e109f612d407a94e324d238a40f38db71196180207ac62d0c5e5f52055c0031bd21c9c394871d2a6e5acc2e7408581fe0f1c09b408182ea03a4122405d82b646ac6ff400d800637a401d81e303ce37fc6e9804b1f45000e00180811b7e0034ac78dc0801b02046df800301d200346cd805d040e08dc13d8e1080bb003430f8d9b00061ae43938e89039206c47398e1107d6166c0cf400d80ba39540068e7d010236fc07486b10d7618b431882451d1e01d40b782991bfe39341a2839b251d00360408dbf01d2017472a800d1cc6058c3168631047e0754103820b041a38446ff8dd31d1603e41e38137101a091474787f900ea0a64a928e4c8103000c0d681b91c2238a40408085040e08fa042c00d000601740d68e11037238a404080851c9a395473186b10d761ca473e834507660c7c052c3951681021635886bb0e5218b431880852492081c102820306920ed414e40858c5a18c414c88e9240608fa040c003038e3a240dc807d8c3e38a202ec003001a398c316863100ba36fc0dc807d1c5101760068e630d6218b4318805d0156393447787e480bb000c7148dc103760e34739400b856e0cd447440038006384407c800d1cc6058c00581210ffe208402e8e290102395406f822b03ba3a2a040c00d0006384407c8e6302c6002c090880510ea03ec6e6405d801a398c316863100fa020471e80031c2203e40068e6302c6002c09088030fde39540428dbf05e60172042c0b1010238f40018e1101f200347318163001604844028875100620bc07d862d05d609941508e4d13ee0294746808506320efa052c00d1cc6058c33583ca8103000c70880f9001a398c0b1800b0242201443a80fb29ae3a343b383ca80bb020406e80a48017000c708800d1cc603ec0b1811700661c9c39487230c5618b4318862f0e3a0e141c18e3d1ce600f471c826f29ae007413891e3061a395403c8e8d05d639346df80dd008a51fc3f687e304fe306c74294e52625000e0068e6300060e1471e94d702d9000e006800b2b1e000c7148e630c5a18c402e807d815639344778d9a80bb38f46df86bb0d56395418982f313c1002e0018e292b1e36fc005800d1cc603ec0b180330c5618b431894d704e2478c74682eb1c9a0f5c02287df13ee19b44fa405181e24682005c00d1cc6037406a8e551ba602ac1028e4d066a52d2001c00d1cc6058c08b800301be036c06b8e551b7e374c71c8039071a01247d18de11d1637fc1e381e32921000e0068e6301f6058c3158631000608ac0288e7d01ea0e141c18e3d1ce600f4137801d04e2478c186807105d639346df800b014a01f403f920b1ba6042ca908dff06360172005c7ed0fe2216400540fb8c5618b414f82b31d1a130c34440f5801a398c0b180030456014473e81d5046a18b431880fb0fda215407e812711de393407a831b2b2e374c0f38e8a824f003471e8e6302c6395409382432ba236fa121c03305e602941eb8949000e119c3ef41278d761aacac7831281fb18ac3188e391caa09c48f182eb23e639341ab831b06424d8c6e940fb801a398c0b1887110020f141e58121024e0e4c2b480f71d0e54746ff4003801a398c6d686251046209442b80031c7a002e0068e631c7239541578163006618ac31686310c5e535c13891e304de3a341758e4d00f209fc1ab8e85064212742798dd28007208c438882110561ffc0b1803305560e14a98812107960f14001800b01fa03ec3a787330fc6097c13187e70da22354238416d8e3a3a343bb8a6a80a307a4745400d801a39541368e29048605b435d86ab2b1e36fc028856706262792183c0ed01ce36fc6e9805100fe0292136c16d01e205ec358826c801b05b435880f3001a090c714817b04db596c3f2424382da06e4ac78dbe801b384c746816d0c5618c40068dbf060e0e3471e8e73070e34a2006c0f302da003406d80d51c524ae46e9400d81e605b4006926f0d62090c052807f1ba63a2c3d8800f0f5a39f40b8c3392a4105b67098e8d001a49bc708816d1b7e06b413681711ca909b606e805128fd05c60b88e290ace199c078817b1c2205b46df81ad001a49bc35d86ab058648f41e8826d01aa374c1b0827706ce506c956436182f655dca8193090c424952136d47f04870bac74b41719c2205b46df800d24de0584a26836105d601447398e55058603cc709826c82db38440b683710ace38f40b88243055a1a2a0b8c62d0c5e129402b817108ae3a3460d84ab1bfe19e4742880d093a1fe427084f32a46374a0b8c0ed00723a1c257824909523a340b88e85058e471a0b6c04502da4f14726437181da00343ff848b0c42187c74394691d110d8607c800d0ffe06bc09083870ace38f213dc1b1048a187c744424381da384407c800d0ffe38a46e081610242159c71e83871ce6090c72a82c31c260c24136c36124ca506c20b4243806638a40b080df1c22370474581dd246d03260bd965a816b038c8e440518c5618c417582f304da38f2006c809001a) (ReplayFast.packedGroup 6 0xb341a888f10afe58ea337c07300e21a32329c74d0dce120c33786530fe3238427347ef80221dd497b82c727211fb6063870108764d9a3f5c1670c2208ca3f2c0112daa59b23f1d57b26f11f7e26386e709cd0d5604791e0869703c41a542fb8d960b341a882fa813f027c1aa82f88ef7009401481a2803f039c00f470b80221cac9b99713005914ee0af8136818b069c3f5944c81330b9406280988a6714ec38585328ecf004407991b3118e1dda391c6fb2af65814a5e864a8da30054b4a85228d4f0044025929e8d171ce42d891eb2be519e69d6932d2c49189639d84052e5d0f9e3338706878f0d44adf438d8f964f52195c50f0ad109ae0dc81a51d9d01b63cd86dd082d01ae413879a80d30b4c195406784f247f201fc3a325da1cb2008c011132e019c036803da4b2141201dc7830d4d004600889888073109c1699204802716ccb67401180222564135899100260044033806b06cd004e3e287c100d2019c01c803d00d601b41e380130dba590c907831307fe263c4bf896d059624cc42f842712f225cc2e6967112f5004e1c687c504d600ec01f8013128e254c362873f129e24b44a6811f0b8e11cc3128fef0b9a1c145af8950878f0d441c68039007e0f1c33c825d12ca24bc1f389628cf300ec01c8969127e26a44cf811f01463aba1e3c03b007200f401f8ef1221a3f641e380a30cf224fa1e3c3c7133919e623980a3127519c63a1879c8cdb16640d1466b823e5862300c36d0ad111c62d887390da647ac46b43c79272047c4b143718a225b7a009c957071a2552008c3c70c0211c401d8013002200fc336838d130619c44a583710dba2624499896d12be217c3e2811f12fe17344b9897b034611cc335467192e60f1c336838d1306257c3ea89328cdb11c413589908cd706247dc46518dae48ea31fc11f20091806300898e8c4b00ec01e803f0c4a11cc88b901b04ba047c4964625807600e44aa893f0146047c75d460b88e6097488b46078a5a45a2300c9890f8211c22d5c04326891686171941b06ea48b414995b1235d15a631392748aaf097477944b99fa23ba40d69074895f2434b7b448983e607ac82444879ee607bc7a34471a66e265a233c5e52945115ea63858e88ab3f4cb4c907687cf11cc0518f0687af3acc7e581a71f690f2e0b38ffe878f01a4033806b00da25e21b8c41506e10f1639e9332877f12742ad43ab8f5a3ad21d3c14b0aaa4bd4395967a871b1d1cbb9437185b21b74a804365809a012c39583ba866b039c19a4361857612e431f422b845608ca1abc18d06fa46e219ac4b52ab50c6619a84f729fe1974049430786420d5a179cb67054310a45a4427f8d9e52a213dc8830b56351a07dc621159a03ec984426da916085a131c4f304c509963aa837307cd098e316862f2af9097e22a84848493592409a417181ca05c2121c6b10d7618b431882b9052e0a648e883a701e64dea11ace15034a37c2116c22d035606a473b422d9c2a070c706422b94ba0d5a0b6c0610489049e38281218ece3382081c76519c103f6078823a81f718ac316871d0c421a149aa8778810b143c29c408181d20d2a03ec0e902fa08ea001d4e900050176940895c80ab05bcaa2400d9bb238b40e38db4800701740068e11000654dc6f4400d801a01f46e9805d1d120204302862d0c5e3a2c0428e290356130402a84e109ca4efa02ac0d703e651b43f98054810b0174310808080fb003439386b90092000c6f48da90b42384402e8e8901021ac4355871d0c4238a43d8879b1d16003c2c481dd0f5a39f403e8dff042a5194576856f0f762baa03ec08100ba18847148049000637a46d48e111d1607740068e890356181407f83c729ba201c02ac81f00a90176006871d0e4e3a2404080031bd21ae4355805d020a38442d0807d035638a473784f880fb3a1c0068727000637a48d58dff00fa1ae402e81050b4238447448e8b0aaa55c203ec53d0a8603ea02ec003025a37a2006c08100fa000c6f480851c2254dc0908dd300ba563c7458dbf001a36dc3fb92612356040a042c0031bd246ac74580fd03ba01746ff8085102222f4081ce8b1bfe0f1c74380810c0a18ac31682490ad61d743b487651cc64ed474640fd8c36020202ec00300ba37a207cd44f0aad02ae35594ca81031ae43938e8b01563a242cd80f91c2216240408dbf036a182452b40819d1602ac74480f91c22162435c87270b36000c6f4803b0c5a18c431780810092021ca18802d04ee040c6ff83c701fa156c25a94e481fb359c52785c31ad9020607c8e11000637a435886b90e4e374c07e84e109f603b407a853d235637fc040855528fa05e411e8e2881fb000c6f491ab01f238447458dd303e602ac74485890d721c9c2cd862d0c5e37fc1e3808115ba15542ad84c10939020607c80031bd2020410b40f98d721c9c055859b1d16000c6f486b1020a048407c8dbf24d60224025804f25ae4dcc0d18dff09f60d941e38d35135d03e60018de90242374c06a80ab1d123a2c07c80f101e638a472a81e70c1607046db87f50fe649bc40f8307045a059c73140f9800637a407c817909821ae405581211ba6035403f8e891d161ac428184e109f648d46ff81f901761fcc40f80fd048a38a207ec60b0382056c11640f981563a2474580031bd21c9c74380fd0c0e4ddc8d58e290aaa)))) (q (q (ReplayFast.packedGroup 6 0x1b02576c6011185088e8c692170312088c2c786a515d924ae3a0892a9b535f6c803425584aa1b026d3c5192389033e06880cf004601c414a4d9b85a6109c1f14201826608026b6c4830a1342dc462435b86b614246b3c06f07a1355e37796e29a8f3f340df8eb4983b07147714be5a32e4f625e9c40d1713047c051883293db1e0cafd45a180761c5cad2434d8146047c2e38eba85271bec17184350526506c2d09247011e0d3228ac07727450a3628a84410d7e257c14695b0828b0a4c0a2438197a62f943a08d5685e30bc41c08b0691df1bac3728b8884d30b6c13448b781da022a439c043066212a49a1453b82be15ac45b853a844716b4ad541498a3246140a4822285ef21cc47793b116b218cc17b8b5091df1f345ad42f796ba2d543399607247e0bdc46e88ad119606b44f548738f822d9a422d7ad1682108c5a4480198f60d445a846a18bee163a34ec62b0e8a1cb226cc75109b2005455844d98ea61d44655424990024e1497d4007918a23249288872800b0a8c26c87f701720014003824885cb0864a3c8216828b1be43328495018e11041a682e505c2294401681452cf5169e213942c8b1b13242db858c805f1d5401787d90bba1e042d385110b1a1a7435087af0f87481c490402fa89e249c2ee802f0f5e1a7c3e187c519c23074422874310be1e7c36e973b164231ec1ff8bb704ba462c512402f8f861f146708c1d10fe1c4c477944f0e861e7c4f68bb7005e30e269cc67b0e8a1dda4f6c3ff13da0f82477c7550f8a30242ee89270f861f146708c1b19b255ec4778d28973306245cc4d298f8a327a5ccc92710fe0f8438c8b9893db0ffc0c4975f13d9347e3e28c3898431c4c1c74c1d8b0e18142e74c1b8dd65f42477ccd111de31ea5ccc45707c61c4cbeb4b75914e216c3a0811f0f4e389c29a4b69acde591a148d7c114a1052632f922305760a4424c86f92d0a154cb9b814902e6257c4e484fa902f205c4764acd8112066a4a5c03500662b32450c6cd1142252a40ac81503a1191e323938c96bf1b5c26f4b458e8a1dd2599c237047201ea4a4c42d12912cb601a80370e7e18f2576c71907c92bae3a996de85ff0e3c96382fe959b22a442e967f0e320e3a450d2a1006a00dc39b863c89cf0a6c14e807900561272121c75709061bb42f684cb0a2e228427340118022090a4e4c01113912a66008938694e70044ab34a6b80225782289c0110a252976008961e94a30044b3349f7802246924fac0112b8d26ee00896b093530044942499f8022575a4cec0112961265e00894ae93230044934498f8022561a4c4c0112a51261600894ac922300444884983802252aa4bfc011236525ee00889ba92f300449094973802252024b6c01128b925a6008931492cb0044973496380224a524afc01124492576008921492b300448bb4957802247424aac011238d00b6008802c80f7004403d49538f1a1e2c0cf49518de624b24a7c0610475252613c894885bf0c5416f82dd033525365a2842d084e2fe226bc09709ad252e39b927c929347f49069402928f0a6c9d282bb0ef924fe39387250e3e576228fc51f0a32128a49dd50d0f3904d60ae813490db1ba443643198f064e22062c0db0189002e0058318860f0364183462586de189249cc4052e5124ce39591d883ff10940ff492f8c0a4a0a496c7532b4523c63c1968a91df169cbc248e98e724b12432c73910c913ae2df84ea854310c415048e18c623e12465c73d2f410bde36782f6873b107c1ce482b8f865e223d3c7411055100620087a68feb1b3cb0444a781ce1fd212fc4a704bd026626880988b4310d42d048c7887e57f2446c51b2e25222e3728b7486f303546ef411586f204520bbc17702f21df2441c73d293521ce3c28a9890db1b2ca1a48598efe2da242bc73922f520ee17095f4906b1e0cb1b48338b6e5052417c77f2d1d20ae1b79300904b1d04a1447a78e7e5c8a388c7832359125e2e4937c890b1b24ac140bb83f2056407b8547017629ca1fcc3f9157217a464943f98bd6179c55240c1890a104c2088b06805f1d546048753195a1d24670870f0e2203042ee8781289e1e9c01784c918f500be3a18c9f0b4e00bc559858d118a232446c88190d861e741ff93d3092d030651286050b0e030461c85dd0b5a0fe4604875506da327c3ffc6a50d461e0c28893892e290fe6663858727f65d6c65d8cc701f21d0c1fc88c3119222a440c93c916420b345b0957928360ffc0c18bb7144a16b424b8cad193e13ae3a0943e892f289401793d1243e327a1fcc3750f1a1a941fc8b61059a2c8413b84eb2b521cb21fcd41b030628942d6859081830b3c1698b2116c25d6c6638cbb0f020b649fa8ce30dba13ac1fc88c31192125c9288c09144a1ffc1ff841518722edc0c488c106de2acc1f280c10d4633643a89389193d1ffe3e1879d0e863382275c5ad1449125e46492510f8633845db93c906da30e4211957514490fe663d84c905b216440c18a25030e06245598c39087610541fc40c1848211fc14986fb131a1104ad8834d191a02cc06086f109d632b424b87fe903f0044b6a9244900f07647aa480585464d3c183480383ca07847ab480191ae48e491f47ff8022599c91347fd8022552a242d45113e502ee3fc888f01760024242430181ee0c023fac4f301951fce310835a8aff) (ReplayFast.packedGroup 6 0x75c84542b186164b02156cdfd0562442c15691249213242c7de81a71d750f5e48483d71d1a5b147d64fb184d63ec2809ced103723eca78fca9b044a30ca75fd6131e3e06e48094e3b834a069c75f4dd7870a148a6d8ce3b1b6a375c6d881a51b6546660e081ab1da5465e51389f3078627fa8c4c1bf1db145ee77581b320ed45de76381b91f5145a682390f303da41da8aace2d1c4606dc70051438806104461e5115a1a244547e34e27856e389a8a0c6ad275d44763549706a1d74504875911d1d56072c7e95141a28206fc0dd81c31d754506b1a81bd03823aca88ec1c922863baa875cee522863f2a536d0eb1fae07147774a6594ca29b288dc1bd03823afa88cc1b9037a3a9288ac1c71dc1444e0e38eee85ef0bdc5ae4d378dca34da6d5cdab222942d635696829efb4b9464843b18762094c14e4b2b8d8e1b2c5954eb7808e01140208f7c999f1b64aed4037806600dc0188eb681c303846678cd29bfb0ac46fe506983c2405a1d6ca8506a229fa1bfc253075a0dfa81cd03903ae07748345039a072078c85a4f919f221272861c2af0546430a7c8c62f256d038633994ec819b3e9c7c8408781c2021c0669488a223079c7a2510d8d1a1a1416096bea05f40bc0ee904ea0cb075c0f081e321490ac615882a9055e0a7c889424d938a00ac126956e9fdb034c2854dfd853e3fb2153cdfd04e218c4396429f853e53041534fed85560acc88843cb82d60f2a4afc95f234d035e06b8f6701aa3b827f0c1df03c63e0a79ccf67207607e486940d781b6035c74e40a59fc23fa47f68f39014941163de899a9fff3ffc3e397949e733f841938f38a0372c8c1a88b62a0332f4456787c119cd03e607c8e56a00b1becb424fff99961f34673415982c205627f8c0d901ba3a6a066c45301993e9e0f381df20d105a60f381df1f5505960ef8ec882b305940ac904482b7056c0b48fa69fdf2c6c1a88b5a82a3042c0a84395883a0e541a18b409fbf21145b34fdb8db63f663a291988bb7176c2f38cc09f733ba40d99074854f3ee415382b105464472153cfb922320a9c8924fb9854a0acc157911a9f6f0ea4a6c4fa3a1920a9486d4f858556557a783c7470db257b49a0493386fa24ca484c3d7037e242277cc02b2bb53bce7b5907103d640fa747d45513e53a360d781b31d550f5e95e83d6800b0c840024e898a9e54fa244c4870912075c0ee8f568c8728244e7818b1439159e1698b68890f159c24484868acf3d6c81681f920f1148e5478bb1044a27ca22dd2d508b502ee25480ba89cb3c047f481ad2109116e22d87430eea1de40bd82c701e2255222dc4e50e86116c74487430ef21dd4163817b0f0e0f442b386431a0e09bc8f1872d0056009c29188f30f69148e1dd8445047e4ec4ace85228c871d0c3bc87751d1a1e64321861f1d1d3a363cd86810dba43c2272c0e90e861de40bd87751d1a472222dc4e508b53a5e3a1806a89cb1d0c3bc80ef2392114c23443698dba0da222dc4e50e861de40bd877508b61ec435486b70f3a0c4c74b94d49dab554c39644e58e861ec43548e6e8177139405d4e97a842105a22dc45b047d3a3e8cc823f02f63a36b6994d49d1744ec53b4e89904e1e722d4ca150b522872435c2790bf6120c4354e87943e1f2c5144e858f9a287a73ec51726a24c4273dc741283139de3118e7582f603c43fe4e738a2e17c42c74e7185b218ac36d86c09ccf1ef463d44718bee1ef42388c7a9cbb1bec959486b816e1bd492195cd10d61a9472e4e6382be150c2b549c98092272205dc0d5017505ae0b2816902d63f2272fcaa9157217bc555430386060c2c27b448983b21222127c62b0c9a5a7c013824f28e539563a9836f0bde1ffc7224e4d88e63812725d5b3231e5f4a1e2c5c7078939262e6933c9c8f143c3ad93c6948f0e745234e4583120f9492b88fa9c873edc83981b91da938e628b8e389c7b56149294e3981461b2c2f791ee9c6f17bc46b4e35823e09747ef4e298fce4882713c253053137ee09892d903ae077c7b14aa188f22a826c3c1ab034a40a22bfc2790afd35d63aa87510ea63052579c1ad034e3f32577c1231bf52b7e5778adf15e635d42f88d869c3f387c7978ebd03623b6a70fce1f2162071c7df4e1f835a06d48144e1b8f5a3be210fd4b3043e0864071807a9c2717343114e1181461b2c26491ed2cc1383e44b84dc9c1b16cc703404d809a0aec03d4e09844a4f740c3965d1191381e1b785110312536c5ba4e058a1e59d40424e038de620f2573cae725f12e660c484032ba62e626ffc5172bcd37f612782709bf74e0c0d14df98e86173c3cf4de9893212349ae4de7838a06fc7ea4de189fe13f403d4ddf8d5a1aa49434ae78ab237043ba849926a92b7e56f96e515cd2b7e2fb8ade9bb734042fb85ff147536a62f785f31471351e6a38ee721c207147e64d479b5206ec6a34dd3885a27aa6e8cf1d202206e48744dcfa2aa4044296915e9b9b11cc46288c3112e22a4b3581c511950bd617a8637163914ee2a0853a9b5b101c6d64aef95de17ac2f285df1add2bbe6e68aef0bb22b926e6c5e30bba2b726e0d6db0ee934d6a8b8294959319ecb1f49b1936217ac2f385e31591017669a805c9b7f1f9c5ba4db788e63f3a497d03703be3d9202ec05d125e361a6d6c2cf0dae00ea6d5d019070a450219dc33b261e)) (q (ReplayFast.packedGroup 6 0x3ff453185f714ad3ff62ef85eb14bd3a264378e89029919462e386509f0b3ff4b164c258eba3092485c22112150e5615b8394879705841e5448983061222499c37512650da60b18f84858b0b141b44e638952398a336c0970cd9252e3a0894a860f0a8c18341ff8bea07fa4cfc7732a71056e0b0815a914315bca4f488d899a223204ec8a10139201602288048ecf13043b34435886a267a4e1c73b1385433e0f181e71ea915368dc819e85e74834179877110be1ab435480ab0ee615cc28580710a9a4bac9fc806c8a9b153447b4f818356069c6e14e6b83ba079c7b142f3a41a15cc285850101ce46f2150c2f30542109461f4e419f0244ca6ebce6b1c5a37c46eb8e4085a30b44be24f819f02433a909c0e71bf5483e10e95f1021600b2906c501219b496407c46bd999a32242f98cb48d671acc35e84fa87d30fa412990cca417289c901c7c1145542ae3a286830eed408681092032155481625887c51fdd480e0d68f2aa3e74e3422c855aa3d71ed407c51c5a45214de6648a910a6d46f6991868110be1aa435684fb0fd212646cc4d4d81ce3532156c787082a0ab2273c5ad0b8216fc67842ada38a068a14fc29f05590b2627382c8a3731e349eb51b39d82071c7d051998f1a0fb454c872ca2733a6c0e38f368bb7176cbac8c929b5359f4983859e8487090c56185c715b130963e0935e929b25346d48c69083e30926d4c94d171d28ee89c8da9147617e4527513994aa297c2f68a40a25b57ac89685f30bde348a896cd2b0bf235aa765cecb225a06ac0e08edaa25b41e40da8eeca24b28ac50e85ef1435439e1af835d00f5094e380959512be094c1a350cd8436085c1d7844aa0d7439c83590cd1fa606a47de50cda19a06dc7d6506ba1ce41ac0dd9124a1cf439c7e590cd201d439e83590e7034a42726c3d12d1b0e41e40d88fd49b0f361c0de8fbea25b42c481481a522093b2e79790b1034e441222ac455121644b476581c71f5944b60da81b11d55444e51587c5143d3d0636286cb16393a967a08ea5035a3d8a769c1b11da5443e01180aca21344248de81dd03c640d2884d077208e07bc882510781ce4d8a827c705221d40e641387a09e73130479c42f5a2720bd478440cda896496426080a901993fce3828ff19fe6441c8898fd69fc32af43828f599eb259127a4c4c12f35160681c9108819b03342c084c100793ce6073850480db01b420c4e8f8a22115a595c21326952af655e8f3881af3fc406b40cd819a4cdc92c80bd2f352bbe30d8500957b3f847a4904e937b45244de903d03c645da4dec9bd03ce078c0de8f32937b58a40e3962a8487172c2e48abc819b1ed412187b10d621adc354938b24b21e2406684c50eda2cac747879d07d6105c18982c10d1226f457793b10a0126f6091869d137a165caf24e8f9d1e2cae3d886a910be47cc12186b70f6a107499b925913be0c548758b2b225a10fc8dc512da0265dd450c40cd84861ec435886b70d521ed43c480cd0e86217c3ce932302460fac0bf84170626234c15f803f088a165ca0840cd819a3a3e30d85d6819b1ec435b86a90f6a090c4ef831523e6466492c855d21d63a1c2bb850500e2039c8d991b9139e3a3c896962d0e0a03328d9c7b10d6a49649c596d325d61c7c2cd91b28487496412187430f621ad438f85a323e64e2c2ae85d509f211548d94243a3d6186c1215013945227cc4f586251411221e80981a7034a3ac2121c7b10d6a4e2c92c855d0b3e090c8f983d72365090e3d886a910be1ad42cf84f923d615e42bb86b124b21ed49c5855d23e6115428280e708321e24a10843f110e201c12151f3a4b251628f5d2590a012bbe1f8878915de11140cf510f9bfa58ca17ad12b221e0bd489a51d9880e102c592429999461f1c65042978532243414b51d18e3a53443bb4f01870a2eca77dc6b70d5254d41894e9d960a2c945868625160d0c9e0dc8e9d1e0a3c041938efaa183432c8608f67064e433a8e3c37b005921ae215886aa38b09dc091506b839243340d89070852b094414a426b84d641aa474cccb191232d44748c989217242c22a81ab03823aa27f8c0df1fe13b4e0e381c91da545ee61e87cb186540be3a193fc807f00fc3bb49d78e861e7a19cc339249527464e88a2693ab446c8bd90e693a31f1c514424393a227544e9824313ad37ee260850a92130b049bf445592121152403d02f1bf6201c96c51bda162075c83350cd837a070c0d58fb48227066c08991909f4f189c42c4eaf9f4e46f475781bf1fd53e9e8668ee1038a3f1a7cfcb9f17562e4c1178bb89eb33e9c7cf8f58a37f057400251bd837206ec78151998422547a88dd11b23323c6c0d3909ca31306dc0e58ecaa23706a40e19188a22b4c1c2d14ff3a23640ac0dc8f309f63445475fcff3038206f47574a6d9d7e29b2135cfb104d6069c75751b9a46227ac8dc89cea25b44b486681e3209946e620d8a29142e286c4f280c10bf60d448965119a2323d027f9cf0903723fca7b4cf69206146ce5118a1d142e090c50d51ad93ca0d444f551a786a227928d2d7b51945305660a8ab4a24b06bc83b5109a09644240f7907a982b1f1c55b474f8e9a1d3c3a58c14a2170194030857c800b0e64002439586660d9a193c32707293e7e0f18f9e8b0301cc0378580a05f37ec81a4e8d8b2e17426fed02f03c6) (q (ReplayFast.packedGroup 6 0x10145074b3d92fe1df237fc0730dfd1cde39c87370e762f3a4f8c4bb096a118a207c409081e27c24f7c9ef167a2d3a497ccc3251a3262219c92f01f232644eb84329723189c3c2836f2c16461a594c74327f12b1e3e28cac94c72c542d4cb1d08e62c42273c4e70b51281ea2a9457160d26963e28bb692cf100c5d4432b98de0cac63b47e99b321fa2497c0f913ae47142a846179996287c2088bb08c27172464c46098c12184a060c0c114522c942068bba8c2b1854209d1d9161a104c61e4615941227942048a2880ef01dcbb846138c2a183430891008c1318243094615a2e2185c88246138c2618548814265a4e60994606492b999630cc2028bb091ef3dcc0fb9048903b2e446138c6a8d771aec67045678ace33823f2ce2f034e37123b6cff503723c2a385d177208d1aee5078e8b140d1ace61c818919751a366708c0907862eda336d1191ee119069af8c31180644ec65e45d1a02a428c0d68f208b0316047ea8eed035a41e22ddcbc116522b2c62045818b023efc0d38ebc8b0306e40d28eda8acf5edc64f43b9829611041dc4551905633822a7c17f2479148e833968d216113168b484c503c2075c85144c5a06a076c82d40dfa0d23eaa06ec0df21a2037477540df81be036c784438d97fa0f0c5d44011871a338a002c00500221226001862b07e7327c668847318f50fa635c897b23050ec611f8dd6874b1444978437f9f3a0764858434788760d8a148c18916d1001600285730c81098e14883b4800b00140088cc6800b00141a396f3245600441ff8262868f0d1c0088c9e868f001420c874324b215cc1a38519088e4e2c1bf83a52c820efa1bfc7b524b2111c3c4874327161464b6982111f22156a1a3c005083200441a3874324b20ffc03593370f6a169420e8c3919762acc6468b610316159a1a3c3ff08a630e45b08cbb068e5aec40e43479192494495a96d318110b46073933e845308741f58216844f57bc490402f823e2eca002c01105a21d0c01785192cda00148dc898d12f100161688743005e59b41b58347002200141ff8c9f187228946638ab30b7610a49e8818529c2047c5db4005805e0b443a1966d068e512c3a1806d0022289464f8bb7023e487c2cc8183082e331c2df8c39000a0bccb968500800b0dac1ff94e103aa15cc3088229044e3fd480b850b2426487ca998f43031e0844801837f1f5600147f3402f80220ffc0178263993e32ec5128cc715662edc41f8262805f0d1c16880110aba0ec400a8c9f197628946638bb7181224ac0178c8d085a21e45b043b18e8600441ff806d0b4a327c61c8cbb144a381c5db4347802233921a2c67b1fb50c9e36c8e2485a3004416842f39872109c5b042d1a886395a131c11f1c1109568c785a684a70dbc4d2424580464092091c36d1049029637d965880c7541c666401180221304320403fa07a433c83381df1f39005e0f98f6c8023005c01f80631aaa130438e857500221dda031c01700c609dc01f86b10d761ec49098347001e18ac31687c5240a542c72d4063802e1ac43d880f8807f005c35887270d761ca4316871d29a2018c93184c5158e013401f8277014a105c1f5919907661ee41a2951d290e003c90287c51c9e0fcc60240a5802e498ca6886b1014a091439387b10ab6098c243821714c5029600b84c529a2498c35891ab0f6209144b38db1222500fe17980170e3a018c394803f0ba21f9420c4017a5aa005a01fc7f905e5005e01f8017098a568403a868d2716471200bc03f098a259c00b4097908a4b0c7ef4017802e025c0a581470aa20bcc8d5854f009600fc3b68773098a0954107821123721ed433685cf2cda140447b814904a63bec1d880a5240a4302052c147029623dc77d804b0a02094c3da92050296051c02585010292094c1d880a5064e048a12ad213007e005c04b82f30eda012c2a78551028e086c57792590d660fa4396409785e6025c00b803f0eda13142e785d70a021e2c28c818f03261664b3687990ab647cc27882550e15048e3da9112812f3f0400bc03f0eda1dcc2ba875d05e60ffc244953712a616040918dfd0b9e175c0128097011e02540cc85192cda1e64aa880d70d820dac01b892f0aa20e94a8e8e8929320e4c1a18eb7082e0c4c12c8a630542390488982d1002e435c7e690c325990b4629182251e3e5cf416895b2925f146432c855a8913487c17944878912121c49781e3222137f6044858094c746f4556480983163a3a3fcd6fd0ba116064a98123033a066c1f6966c874b298c3da403f9aaa4b5401f85510a9e0bcc6fd850100e2039c35985d70e864c8c1d292ea86f302348c1403f86f20bcc6fd85010b9e175c03880e70f1614643a18799007e156c09191b9043a13c4b8c4379a89615cc29e8dfd1c760de4827858086f3259c1bc906d1f8e240c40687f91fda37ec28080e709c2548c7b3437986f21c1483d43799dde037440483789ddf1c1477748098e0a3bbc0d68fd686f31c147778fd712062024406926f0ff251fc1a88dfb06f2039c7ba4e3ba0961c1481d4dfd9c7637f438285809c77512c2b989671c763f066fd80e7042d38ee4e7826b1f8248343828e3a9f8306e40d387051f81487e2e79215a30a1402906c7051db946f63e28ab89ffb042ca1942e985d23322179c2f31aab355492c91c494c71e240b98e8894af) (ReplayFast.packedGroup 6 0x3364665d6ab06de2eda4f8c7bd1995147e6048d15193d128625191750942147c4f84d1588465532665c40b19b2323464f84830bf210645db915b023e45d428f901129d6168a02dc05b199533ce3e38d7e999732cc65883458f7a32b202dc05b19d630fc5e88ce5192632942e48ee7122e225c6409209090a2c9c9718465068a335a664d6ff044f0dbc5de405b844e016c44cd01919c5016e61e8ca319c6324402d96551991016e6489273084e2d94abd805b19aa199c63f9775113133262fc9403124a248444b88a3231a5a9c63f9775098e1b243ef975125c611fc5b287e319a931ae6488be1197d089e1138c5f8f7a30e262ecc2b2cf230c2113cacf044e0eea12ad57b1935089e20c82550726089a12ac40b0ea61e043de8c09189e32345db8c9f0bf20dbc12a85c9023e39e45b08e052af60fca627c7390e762eaa60cc7bd19752f862f69024844f09341134bc1921e22fc48a877f0a2e16e4b29492b8a2e06242f6903b204923a620182548c97047cb8e46179b161f1c6c642278e6e1d6c3de93b31782185c2878d15189e1bc42fc842319e61ebc2e582268c2f4ecc39b875b0c2e313c5d08c5f0b92402230bc75b08463fbc4df8c6b1a2912ce2ae92f6849b1d149bc867b0c9634e49b884b3057e09321ddca1f00c70ba403183bb11d2231c21f923124b24f243d987b90d52217c2d28cb50f06331c6448cc516b62c6c30b84cb0d960b34b3988c491d30ba4031892b11d20eec7ba874308a61dd43bc866718660ef43da841d180a2d6c6628373249d24aeb69806291d34e2c03146258a8214fc830461799524c4464443bb80c61894463843f294a185c6b88d971b063544698850f0bda5a8446288c311c622c43d98d930eae120cb5591fd17c2152c1b5836d04ea04c41dd8c188c2f018c31288c704f6529449586171ae636146a98de71a663654373931d099635b230bc6250d8e018c46394a50c2e3324474492b9f22018a312c06312565b4c22987b5083a332c62e8625186531766a885c918b9189636386249bcf3f7c6b94cc99f9a32a2031c063143d2c261ba83f695231d6c42c406380c63332171c4cb23f64c42031ccc701f2018c3e08cc927920b8c93f8f5685ff57fc1dd42e381f21f04664806327922c6c5d88ca90f020d9463a8c990faa330c31586d905fe2d6c17195810a010bfe64c87d51986047c3a0850f180a0db4051840d0d960b346f582ff10820964b26864b19892676206871a930b19cc31d4365886e26a459483651309241e15b958c907f0654a59899c80c730cc6668ca900c61d4c64c8cb5176220fc0c4840306de1d0481e406380c633322ddc73d04fd018e654806315223322031c063193203e43c2972117620dbc08f8741082e1d0c3a987870ce240548db86ab0b4a2a246f1892f1c09018e2dd80f9120e018c36e827705b25604b8587430ea61e146f3885f27fa1ebcb9e83ff1242143c8c696a7180a481c5d8490781f21b7413b85bb05b2560422f87430ea61e1464c8bb118ea3314287836f0e82171c3148dbe8b770ba465480f91ca62d6c3a98f671dde1ebc8278eb505a624848c6892510865c842dd89072c762c22729d05b1d6a0d8c07c87431dde1e1c7ba84172e42449c7299129151215048268211041602c41eb505b96b603e4827c6dd1dde217c2d2874327fa0ffcb9e850f1762412eb8f8b74a08749c48fe503d8a2e40b447d503b86de1cd4816c7852f0540960c49622a02b01b44eb50098c4e1b3442c4ff586de3fbe2e491b08c4b32645d88b5b0b921892084c50f02113fb62eb859c9fcf1d148634f91887e1eca443c8871f213f7e6c285ed1a653f3665a85ed19113f1ebe6921a9eaf32d47ab8ca8846b08d47164fc1a9ce388a12ac42704aa241a6fac0c71be93d9e37294169dcf102c36387390f253ad67f78cc69c0713247014e319ece500a6fac70121ce4f8a6e4ce311bea06e46e44e4387d6112a579ce4315e63b9c0d28eb49f27086c479821692f71c9c4bd4f919f923b8c0d6906e9bcf32a466685f9191137466f38dd09eeb46a46fd4f67a31e366a7abcc751bfe2c6a6f3cde71dda06ec75e4f1fa8620f5a1bdc2e706f6095a131d5f104c525ee394897b2d653c5606c91be81eb1ac407a84fa9df70a2ca934ef9a1163c2c0d68ff49ddf30cc666842716b51dde38f87769dcb425c80381ad1e293ade7868ff9035a423a62ecd711b2e317460c96891aa13a3e3c586ad0d6a022a4f3d07103de40fa0ebc9e703ae43d2745c5410a7e410a1d7c3af20e607ec8164e899ed607cc8384e5ba66e11a2008cfff0021393e0ad81591fa138ee0708cd12f7233820f6ce3b1c5e07b47ab424f9df2093a720c4bb271938ee0f88e2e93cf075c4f34e2f9f2642940f5905c9c4b1de439083b68aa348a42a84e07885230a2253c4a7004a55920edce0703b65f62703d0a503ca3d920ebc1d720ca40dc0f490328edf1dbc39643af83de07d4820410d821a0ebc0aa41d783b6075c82e4dfd83b2075c7a64135872e04d26ebc1691e85059677681651d4d077e7c9905d03be43d2635c921280519f6635938e891f19f424793809b8b1df43bc874521dd355677281b520e131ae8a885270a524022507c7c11a95279e83c81ed209110265078a750812279a502c7530eaa2812620c5c30b7e2de2613c26f061d2f069d489f914ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fc5ba8b388dbf1d0c44584270cfe0ffc20393fd16222c5458c813f162d19fe21382d3096600e43a985f9280632ac49086c92da24fb2259cc6b1909123e259848f0b9a1e146748c811966266c65285130b8e009c5de812d0c96047c6f744b39116173424784b3050519861ff8fc489670b4c24f87c10f0a328463e8bb9195e143c2e386c9098e0dbc3a087530bf23a4ca0f449f8f82323a247c5cd08c71d0c80a42e18e9a24aa141c7c116c500ee01d82658e121c5202dc4b300b630f209fc7530bde4d1a02dc13f24b2016a09fc4b300b60eec09f846311320a0c1328cea852b1c04b42848e84cb32fc0c482648513085c8d5906a850713f438080c7099e5ae402782890c3e298459982830a250a2693c96b9009e133c27e84ff0e02031c144849f23c200acae289590c36031c380841923c202b414a82110306328c33094eb0efa060417089550d0631fc5928cd50faa2eea330c3bd24ee2eec20196f50f4d0b86027877d0302472c4bf9676852b5c248d58d4685135ae402784ff0e020a246a98de119d6031c26780f5083249cc6a8867f052a085c8d583d6852b5ae424a804f0e02060c0c789f7042248bc170828f0d861984b9f8667069e49dc09681811ba20ef43d582952caa0f8214ac87d10f6233c42e8707052919fe063958f015a520c10b80211f6e4bda247c701091e0a24599446380b604fc1dd84b3113213fc0a280c70e0213f48f080ad0882118c27c85d5125208dc20c812f2fce19fc98b8bf3201d19fe3d68cbf19465c5c5dd446389fa13fc0a28441099e5ae4acc804f2b8a259430d87790efa1c843a28361076504fe259813f11310ad63d68580852b357c3d38bec827f12cc66583bb00b613f427f84b3027e187c96a91910e3e264c3f7413f8776016c27f84b3027e118c22582b508320a52231cb47103904fe26784fd09fe04fc93d8463083219fca4192f7079a25940248f928cff11a4ac7829529d63abc10882132636447427d804f093e2594015877d1cc23892231c61b0af259f4094958f083243aa15ac21b043246ac4298af2852b522ca758d46827f04fc66542659962099465f4151843a054410d413f8df25a1427e8295166604fa14acd530cfe549c15c877c827f13fc27e8d53027e118c22584cf0f161be431683671aa213cc42993790cca0ad414a86c10dbe10641874d51843a086c8d5948b0832351a231d273103904fe26786f92d0a259468a8fe700f611f409f81811ada030c279943712b2144c6a8859708c535b6a7582169aa71be4b42861b1312144c33f82852a4d35464fb89589a2b19fc77d49298882031caf8821b12520872144c2890cfe1982665d74719d632c45b28cbf18fe109c2db89508967016c92c84b297831b4c2e587928a3f17242e58c6e8967147c672851f187e147c259805b17a2303c6598ca506e61d6c39c85c90a1e3b9caa68bc11a2a107c66086270c522d9c3c584cf19ae337c3808e710e45317e95a8c0e8a3f12cc3de8c5f0a3e32b260fc10b034512ce2598c1e99931c841b590ed2735307e62f8c3e896712cc4e1cacf17a124a63bd810b051912ce259805a8d171d5c2878c1e896712cc3458cb319be1d5c3148ce5194a2ef4287836f1a291a2e20587bd18f632b466c86d30b96327c39c879319962452259c4b3068a32ca259c145081612cc4948ce519821b1c0c48ca50d161324640492988161ef45b086b319760bcc4948d9a896705142058c4f1aa233945b38ca5177a1b1c2e4850f1dce0dbc08f8915121e270c45491a3077a14d42598cc89aa3102c3de8c9f05e63fd45db4145a00a051269bc7530eae337a664d48303063322699c27920864ad2698c62705c51c5638a870f0e2e40b42c94039994e2d5c64a84cb0be6144401c4cab98e6467c5a84c6b8ea6321ca3a8b5298bb30344a48cdc983f1e141b7874128e1300639c86d30f26245c44b92e297c34a4466b4b97877a20923f0c4271c61192e1b7864a8fbb102c2e58fc680b7016c3ee87e08fe309e43f891fc90ef0624ac547e18fc230f2417d1a519cd1f866588ce30f621b84b69938b08a61e1466e8c9116ca303463f862905a609e436484c70fc248048fe47dd8776016c3ee882f185e114c9c596d3195a102c3638ca7195632145ab8c010312132c1b995c2905f30bc3d884530f6a1ad4656841d0816033463585a52f9a321464a8c7116ae1ce490d47dd8776016c3ee882f08a65b4c9c58c3717ea30ac5a48c5d04f25f7a417cc39271630dc3ab86290f6a1ec435a96d3019a1b1c63585a517ea30b42878859173d1f761dd805b2da61f743da841d27162f8469884a11806553464b47dd8f6a1074b69938b08161f7464f87390b92143caa68c1f0eae21dc1b78b968fbb1ec437086b50f6a1074b698453081603343638be118d61694be6882f1dce55344878b410fba2fea417cb5517fe31bc16992b5105e21f2698cc9d2a9a301a635ca610c452f86641954d17f9016e02d8cb300b632c402d83448943120c37685ed099614245f0405b894233ac02d84a119ca31ac61f4d158efe1ce42e493b91dcd31ae66f8ca50b923b9c48a82272d5527c68ad91570a82414a250c9f119c6016c4f88c3d1a6e12846968c6b1efa324465f88c5099642da250cc912caa337424185f9083212848ad49f198be016c4f887bd191a32ecb3c88c3193e) (ReplayFast.packedGroup 6 0x194c5078d4e8ca717348c88fc50e3e01b2326c4630c97173464b43c5828a24a20d0ccbd0f823302003c05b0776001c0d0845327165b4c61b83c50c96311c62b8b4b17ee1bb424184cb0bda1fc2325d3b118610f169c58c372da6114c9d880cd078a30c432585b3185630bc3ab84830bda4c4473e88c50ac6238c5a6806717f1192e6268c4518a212862f684cb0ca506860038c39000e016c1dd84a10c96312c6348c5918aa1ccc2b181a118b6132c2f685b3074a047c5d241a198b2068462a464b800e0eec02d84a10f8230ea250c4a11896310c62c8c550b8e193462d85ed263a231444b88a3090a4b8c3ef84650c96318a326cc551886171c2e695c5267a1a0442f847b0326318c36e80af08e65e8c58744a1985630bc6148c2d0bf2171c2508c311c6e231444b88a3090a4b8c3ef8465186a192e2418901268112866168c290b9a5714340847b2f3a30d217ec6cb06a20b3417e400780b60eec00384532da612843258c9f0c9a159cb4388c924a206243da87b1083a1aa433883ff05224eac1698b428c9b4ec465d464b991a1286b69938b08a64ec406683c50c96128432681892d0e23249288661045e21445b14661ad0e23144718c0b0e9e1c44603974117291936601822f1979128664b818917fe3274326958b09422dda326c4a11a85192e1e296d32716114c9d8864b17fa08bc647464b96da344468b8c1110ee344a1e2d6d327161e1c3a187b50f621de43ba86a90d621914282935500de54cc4698ed50c99001e02d800707750b8664b8c6f162a16dc20382cf1b5a1c5c72241a18a1e0f1201cc5c72411004e05185c71e4d001e00380390342004ca3082e11a4e35146bf8d6f17b25ddc38885b32d0e047c46188a910ba12ce29a87630f4d004e00380390342004c3518c95194e06242889687175a117c3a48cae88bf100c1b787412059004e00980070072068422f8bab175e06242f785b311f619fc46188b11f3e2ee49b5847f090609045da445f800e00e40d0840306de117c3a08cbb0ea606242d9903c88bf100c3a98c83192e24ac65041a1976e327c3a184031c1a32ea01cc0070f0a17342318ce1007235846be8bef0d02143c3a6856306de34246ce85c7110500e66568bb7007217e464f85cd2b8a047c99e868129d611ec1f9901c8073327c2e68463178e1d4c2e6878506de1a042878c6d191e322c2e385631105001e0098039034219841708d271a8a35fc6b78bd90dce08bc38881892d0e132c60b874b000e35e422f8b2e85c3518417084b3177a1e142018cc10312132c2d987150c9633a2170cbd51ac6353c68d840305c119866528bbd0e8647e47068cc0834300e42e684631966329428781a1078b158c2e686812ec232041e28cd683431734ae289cd19f6144c0138681025a342c6cf847b2c3500e6009866103421b7c01c81a10dca1f842d081892d0e132c2d98007125a108c3e08b231816128422f8cda8fc31f0465046df802619840d0849e8d47343c5e28d23091e34720d0c4630b4a1d0c0d08c95175a329c12ac4031c19068633f87430f0e068420b8a070ce21aac544825517562c1c5d786639c222e9a12ac255023e378c36f41a18cfe1d0c9fe83ff0cc62eac5d781a10942108c5da845f1725198e3a193fd07fe1b741b782550dbe189c35186291c8a32e465b845f0cf6198a36fc7410a1e0dbc3a987851b7d09561b78753192e06249e6903d0942108c39f8c9d04aa2ffa33fc96719062ea46438e55190919862e684630f821734ae28681267a2ee463e8ca108f6334ca759572844f320c5d48b1318da1f5464540398f8232ba009c66100722d9c5aa8b59167214442d98b53002622fc113874316e9089e28885b30312100c1b78741205a1d2433f40398cc200e411344b39a4e12cc6974227994a0b4c8fc8c811982062411395a4896734ec5e5874d0e210a462d98290891f1d2438840398cc2123c01c85a50d0212cc36f85b30b8e33f236fc6df0b6e31ba36fc42719e234f46a49753280512ce64185b30b8e33b201cc48f0cc200e41ff8403236e2ea464f8bad084e1d4c28794032dbe24946399697196d00e62598039084e1d4c2fc93cd11d22f6a330c48f0cc22e3433085cd2b8a1a0423d8b5316aa2d442e38b5716ba17e4bce4661891e339433085cd267a060c64687e1195919fe5bf8b3b0ea60dbc81e4401966e367c5f88cfb080116863e08cbc891f123c33f85a105062e045c78b8316f61d343888b3e8b43222c16986df0b423204364840307fe1e148db8bdf0b6e2074b308dcd17cd207668d8d451a623562384cdeb2432482236fc88b0dbe100c40e86c908060ffc21382d3236e29844cd81892c961c2441a499b8b8e1b24213899b098e2bac3e094031ad52bae21389251242225cba8918d09ba1c5c0d9925e94c3109c5e68189099216dcadb89510c4e34fa40ec427177e31cc6368c712efa144457546df884e0b4c36f86c9103a283c4cd87c1225a35ac9f687532806143c38487172e65266e3e08d2a903b062426485b704ca56da36fc6df103a06243e085b3084e0b4c4a88b691a4520763e08cfe8dbf1f0467a467f891e222c3a1867f23f216845c08b6b17062dec3d594632cc222fc5ba8b3e8b430b4c64086c9198232940c485a08cff1b7c2d289d707fe19fc3d5d77d16a91b7e36f874316b22d445aa85112cc2)) (q (ReplayFast.packedGroup 6 0x18b44c98bbb0f1a065426789830262328c3608c7f08365dd408f87410db633543138e4c851b10dc1ba83f7031a26a443c87012af20a3420d84cd0616474a191ccdd0c52481c651431984f210b4375862906da1d4c18c88fd2a5e219c2a383a0810b02144e142b9975e300c1e18cbc810b0eec0048013057202143de8345176e17bc208873b265631ea042c0850f7a0d144c68bb7197633643a98195099e520c4dd859f0c5231ec2868c090b4a1b4c42c4085989e1ef43bf878d0c5a1be417d9685068a2edc65d8c090ea6065426794831306167c098836d193e1b0428685a5083603ac08f86db115a0fcc042424d8df25a1412642b9977a339439d801300120ae419185b90efe1b1c9b68cdf196634dc48a890f0c52145cb2688bf10b20dac607843707ee060cb088c80864733943639045177a337c6598cc11a6e18a40ca84cf290626ec2cf850d181e169442c42b98776002437c968500262ef419185b905f60cac6be8c230a2e1d6c15c891b1f4e3672195c5b90efe1b1c659936d0a2e245414782b98e8a19ec69c960505724baa191cce5001e1e343638cc1032a133ca418983194a29743608c810a1a125c20d86db27410bee37c9685052b10dc1ba92d11a2a3782147cc0f0eb60bea126c3570876031c3f68295051e093410d42fd88222ef217dcbbd0c02335a126c191241e12544af4241a456004a004c01324560022033ccbb0f8e32f2004c24d19d60934658824d00ce029c033824d0b0e34b40048c91113231fc5dd9311118a228c46187530a2e1e0c12042ef890638f2120cce30fbe11fc97282410fc630343008cd480130934675824d001232c2119c735023e016a004c067049a0024053c5b319450026033824d16e61e0c00480a709964c44462931b06c6338c20d884316ca030459282fd05f6394417740a7849a3242004c75300ce145c1268b730b0e34b400982dd19225b7c5dd889900125754041cb65085a3032004d3111192206446188a9118a132c3a985172dbe1e0c0c1841d05d607545b28ce3085a3034a4683ff0646328c08f87411cf614d40e881cd0aca158406d8233104249bc44480a70012020cb7d84748647233c4518897090a1b24274846506460c9438396fb0cce3f6c66a424d80ce09346598bbd0b721cec6499679118a230c3ec88e31152246436a936d17a21b1c48d8b351a82358404284651fb6199c33d91951b45093e3a2824e86331bcc216836d277a4fda126c067068a0f14b3c87d90f7a24645db97c318f503ae48c873b26da1a4c476406780260eec0338cbf107e107421d843719d61e046588c911776328c5b28c0d0ea6500cbba811f0a1e31741b689230ad222a466a9619049a339a033c01307760cac660883f087610dc18c8cb31926101c59f8bc317aa2e742e586d301d61ce40338792880f1cec3bf8c81194a303c9af97c30a1e1d6c1b689150ad24ef466b824d19bd019e48b8bf111c630045f3824d00ce2faa195c01307760c643de8cbb0f7a1eec41f841d087610dc1e28cad189e500c49189210fa60cac5e08ba686571d4c3bf97c316a231f45fd894906da31e4126832a878b1ef464643a5990a25445a9431987fe10444b08baf026306544bc899680b7158c1d24013800e49640098c3f002630bc1dd805b000e004c0988b0d185230b42878653186217bcaf342f3823e0e92170cdc723f504c661781310ca630c461f85ef187630b45cf87330ac616cc08f83a5099230a2098c6dd10be1734170813105e65cb4268861f185230b41e2841d187e1d4c71b813f04aa230c34d8318878b5c2460f95dc85e7112c6168c29187e1d4c2f78e37108a0bcc74088c306332e845fb93b306310bce3a985ef0dca21149a3413185c204c46148c2d078a319c5a587530bde0bccab443c58dba0b8409882770f0e1d0c5448c29185a217c2d286c909921e0c61f8b9f16921d4c2f78e370dca047c3a08df3118a4d1c46c83a5083a0c741afc55d15aa13fc23442e18dba217c2e68c3082631b7442f85cd02610956372813e8027001c92c8255196609541dd805b000e0b848fc8013177a32041b7851703125984ad2845f05a61d6c69b8b67028a303a170cca504ab0b841dd805b000e004c12a835f04aa004c2d9851103121d4c47d845f07890f9e7088c7c878b16cc5838663176d095600983c504aa1d2438887c117ad09566578bad0e8609521e2c6dd002616cc28881890ea617bc47d87d908be249c2d38b39176e1f042c38bb9176e2e9c42f86e5027e187c21183c517250b86170839f8f82327a1afc189195a31c458b86e50b6e13246d6840704c90d765aa88e917550b861dd805b000e004c1ae8c95193e161c37282e086bb0d743f08ce086bb325436e867107fe217c2d280130b0e1d4c2f793cd233e108c5ff8b550263187c1e2401382620d7465d85cd099e59f4ae286812b7a064c23d86dd015e31ec1f9801316410d760988c9e85ef0d445ab41a185ee2d8a098c1310ca6329a098c653034219343298cc108c616943a186530a1e1b943a98c73175e100c3a0842716b204c420b8b19236e09d63ea8cb682631c040638653175e0dbc63986c912fa118c3a193fd2e5a134430f86612bba085c20e8441026226fc601886711ea0e841cf8275077a59dc1a7835d06be258c1f3877c8cc31d0c15644278806109c825464d8c9a) (q (ReplayFast.packedGroup 6 0x326a213c49f1919016e02d977d18dd08ce0c68a810b6e08ccaf384078a2e144464a435781560cac3c6874315120ad40588e1e827f00741918013027e0eea170c8c50dae028c707405b98de2e9c6388c7318fa1d0408f8a8100b509d65d58ca107862ffa119cb0716462c5c58a82ef0e82016a0c6cb19175e09d464b413f8b4a0cac16583a5056a0ffc09f8233031a060c1718325118a225c3e08c8f1646482463e418d856a1694119861f031908ce5db8cad1976327c9dd823319c1063605885a5031a0d5c21d812d0505063615a82e10f821f8459195e918f904fe3cb832b05960e943c683c5080e060c0c683eb07de574409f42ef960e047c58a413f86560ffc1e38797074a0bbc09f43c7976e32ec5908c7b1712327a177c5a5056a1e041718a81064a231446192a9112e228c45883c718da2c446378ba718e21b2c288875305de31e439186fb0a92534c63b43c7878e482471c8c84878f2c4c58b831d0fbe1c8c2418b1e85c7321c58c8baf18e6325c90480a3023e205209fc5a506560e943c082e30f32169419583a5056a0ffc1708325118a225c421813f13522ca4368845d00565a7c113831d16a22c445d383c718ed0c769048a6309090b866438b19175e31cc3848b58827f0e943728363056a0b8418e813f160a37fc5ab44078c3e1e341e280b1056a1602171cbb7195a32ec5b08b21191a31ec64f86f3059a028c36b811f1b5e0b8a1e2c12f1c42474454443a599262ef46598b27074a1a0466b825d198217b4640978119490e962e68c811982518c2f695e68743400c78981c722950e7e1a88b5486b3400c84a81b122950ad615a85f30bde3212192ca810b2216542db851718e10c7e18f8325038206ac7674325a112069c784431fa0da43440da8ee085f7585c17d81c103563b4217dc2fb20dd0c6618c831f037a06ac7d9431facae400218cd06f21b606c47e44317862e400486d81b91e210c5e18b81bd03823ac217dc1b51dc50b2e20a82dd0dba1edca208fc52792475455d87a1083a10ec10381830b4a4d7cac78dd1056a17cc1d242b7873e328215ad735190d0a563e0901a803b0eec191801d00250a0e15a8af2849b3c34ad690d4832353ac875413b88aa0fac970401d803a0a540c8824d086e04ec05782b706320d8c14182e0856f00740c8824d027602bc1ba89a9086e0a5459492d10a1a04bc17d887905c20adc5b38b0516c22d5c5a886cb014617bc1ac42b78f0610dc15b88ef063a13241658cad19b22c842f7831e863b2c445d3880115aa047c63742cb83aa13643c184c907421b2458f8b170c5217bc2c688c50fb2236449382cb0f5e575418e83250eda3e0c10290d285c3330465d8b1918e6196c0518f0b0f5a3c12126c01d03220a5404280b1049a0b845b38b0516c22d5c5a8835f8d96028c2f7851706b316dc8f742e18f060d8c15b88ef05c2132409f8cad19b22c842f78517063f18a416686d7063d0b866ba8bfb162231c463c835f100209e416685ef17c504fe1d08b0b162e10b409f8b14849b09345ac42b78f06337c5de8c81164e3394314840d051909365d78cc119762c646018cb918e61034216857e8323105416e93c923aa2aec8db9441040e13fc3428e3b291629b200ec24d052a00740588191028a0a9c141c2b716ce0a0c5b042b78f060d8c15b86f306b232b45908c7b0bde145c16684c901461b5c170858c86b31f0459183a118f90a9e0a88cc0832302140c88b61184a2d8a0c8c36307a64d7c0588191054e1a346568b2118f617bc0518f12854f4d7c1ac8c251645064665d8c251979007637c862d0f1a105416e86dd157646dc360818d0322583400e91e3099a0a9a15bc783177a32045938ce50962103415b435987a60e841a88bfb174e31c463e83c30bde448a153c02d2a4e199413395ce852b17340ca967c849b1be43c6874327922b2412680b12d0a0cac14a82a716ce2c1459c8b6116ae2d645a08b5d0f021d5436583c4854f0d8c153878306b233945db8b2118f6380c66843598dd20d642038b0b07422fea203cf410f061d541b583a1174e31c463b83c586da103428b86270e7e38a21d0c3510f06028c6dc8f0b051a17bc2068bac86d71d543c18b07162e2c4458e836d0bde145c313873f26ca16321acc783177a32045938a4319ad0a9e1b18baf198232ec58c8c0318e632dc1b683591bd61e043aa865b0146189c39f8ef1108223fc28682a686bf32042168bfa865717340ca933c8647020c00494a500250c7e8fd858c863321e417dc3630fda0a1cac642b7814636e4146c0a3099221b20a8c5a11975029e3de8b60810b10ec06388790fda1a1c15b970502a1020e0428899010a338c1dd8013001202146758083086e0dd496882fb107e0fdc96f812f051a060c5dd8cb1197e145c2f780a709f2163c46188a91946047c3a0835f0a69029e21b883f197e2d9417d8cdd0e0a029c18f890511be485c27c88fa814f1b94053892c81070eec0098009010a33ac3728cb1177630343a9836d065633743148083087621e43f6883f1c4e31fc65f83f70d9213242db85170bde060c4f687ff1945020e66e8753181a1e045b28083063232fc28b85ef18360c8c49043198f02524c651850d0e820c62195cbbb181a0db43a987810df20934041832b197e145c2f787af124622c43008cd50e8a19ec2a4432b8df2) (ReplayFast.packedGroup 6 0x15520b6cf1b02da4272329d13d200206bc8494607a052181c8b84491a05645cc296916a8517013c248828b166519365a0976316c5180670f8575050b580c14281b503623ac2142ced1038e3eca0b5c2d902d60c4a133c267050a095a2f6c3d31f3e38ec6d54319863215d62ba82b88bc35cb422545dbaf82087415695e28bb3052c0a083d08b4f275488d91891aa9163609794d1151115fe20b843b1d6915d61ae85f326bd15a615c85b304e900d601980351f85158e073856284e309cc1388071004647020acc1591c9e057c7d04365843a086c0a39662808f011c02083651f2e3de47ca876b1f3115962b28eb9034e3eea2b2c1b9034a3b5a1e5c3cb1d5a069c7d743cb83720694766416ba7c6479c1a14163879605ac0b14475a1ca11d484d447b88f640fa2b1c4f32b3510b66158c8f2cca2ff2213c3d30d1a2edc1ab84270859058e0b190d882cf19144ab416382c6059c7e844e79d46139c7b7400b860a002c12b43ef87de43920d1ce6912da051c0d1456188825c222a4c5750ae601ea2a1c67b1fb1029631680a48a13176c35e44eb808601047a644e783723cfa26fce332e6113660a5945b0fad134602280411ef513360a584412db112566dd8e22890b30747e4447b9f4a06e47614475834e3c6222bd0311eba3c5483f442d9f6606a47e4442783760e0cb1342b584ee0ad21f7d00d03723c621f2c11f04e90f7e7c6842720ad0f0e89e90d5037a3fe21ddc3d3063209d415c811f0b663ef40c4838c874b43740dc8f12871b30ec1e18bf486d738ec5364365808e01047c3435d871a323a1abd08f1ff2069486a434f9e7606947ae4327842e021c1eb42ed825e04b4a25813c80e701ccb5a42cba27a423c0d88ff8856b0b7436e911d22821b02120d15f0a864162119d09f202206b478e416d835a403a09fc0711acd031e7f58f03035a421a00ec17f0af9004e02f816c801306b481140078026002400e80c7194e08cc657813f000e48ac9e4840718e232cc58b82b52bcd08ce00e8233000e48ac0098cad0f8232ca063c01d018e002400e80630656001a119c0130f9a32b2009c013027f0074063c6050a01016e4d28bbc8027090406383270bda145c004813f236e0eec009832b003a0b2c1d2805b001246dc4eb86710b4a1abc3db82ed2bce08ca193c009027e46dc1dd801306560074165818c818f002409f91b70776004c00e82cb044d00260638bbb003a002406387cb176d0a3e26386c92b85031e0638cb1003a00243e58cac818f00740048357018e0d3c1479143187a5b4c229938b181a2d946998cdc851f178421f88c70f660a3c65f92e5064e33721a7c357018e007400485c30f960d3c20c85c30f960d3c2f084110e76327cb6987b51cf2143c604841d18722a443ad836d0d290d3e21f88c70f6617843dc8cbb19b21b841a74357803a324400e80090f963232193c6ed064d0d3e24183278996142498840c7803a031c004401da4b20072042c42d1629007600e80850aa10be663780a316290b3ea2a8a07173d0a3e2e185ad197d088e8a18b9f08162eea042c085003a2b1c1478085003a2694111875309ce1f1461c8cbb0d66145c47d845f193d088e042801d04460a3c4d2874327920b3c65d8b2118f6103447c86d70146132446288971086137c232832716c221e43f6834f297a0be412e96bf19a10c9e20687810de60b3441e918b064e3342167c7c500390a3e042801d051e088c1ab8ac7082e18142f182cf2d7202c425a85152b1204bc6e843578e861e2ca4983650a1a1c9c54489a5158e1e043a985e30f8a327c604811f09d61d041b68df32ce90a3e2678085003a088cb96828f158e0b3e3a985e3059e26942f1875309d6229c3e2891d1872169c5b042cf86ba30b2147c2dd032a524c20a872b07f5088e00e80c78c0a03e2042c01d1966021466085d90a2e031c59395e71901051629f854720a902165de801d1966031c0a28ca509d622bc40c88a7234622ac421811f0b7e2c9c2068ce5010a30fc1b782cf159632041f2841d112251140c18b6704425772042cce5164e0d940428b67112232020a2cb27177a33ac2e186d507de2452063c36b187e2ef41b784030f0a32cc00e8ce506ae33042d685170bb2062422b8223254e107447a88c51186232444b925107ca5bfc34c869f0d4a2d9c063974b19020d3c26d870708ca199c7ed8cd7051e19a40a28cde86af0d5c1b58c3f177a0dbc2018cb30e86007430284cf194a5cb42758b67114e22bc16991a310c6317c1ef83e50f4e10740c183bd0b461cac968877926c215f2213d12b1e2a447a1f7c8a909d632921b5d3c906ad0bf617e8cea86af00743028e5682a336243ea8cfe827f0c8c09f801d00260eec19582cb02a20e92192cc7b063b1f0463e42ed8f022e9c6388c7717f61d4c28b8aed262108ce1b58b0a82a31a0419582b50f020ffc119818307d60fbca75831d02a2109c17685b3056d0bb637884cb08ba569c46288c3119222a440c82b7064a1f041768bb9013647a2192cbb7195a19ac67042ed8f021f045dc8cd3023e38d4b7d8ebb039a4c941768ebe863b1a0442f8227078e1aa40c68a81064a231444b831d162231bc5d38c772efa38d492091d716a10c762db831c831b063463942338d020cac15a835700b708cc02d445d96461f04590442daf22327c5d58b550e36)))) (q (q (ReplayFast.packedGroup 6 0x11e003801304660bb418c860503aa186c054948501da476c0b1855300f2129425d84c3017a008c38f89c52682011c14f8fdd0ace0384331893d211a06947fb4097800e004c1198319018e53ac04b80a52b1e031a052c61b062e15d48a44097800e004c11980c729d6060c18c86232b1e169435183ff0f321e5c04b80a528164d7c1e387e1093e309410d82e2814b1e1c05294eb0ace1dec20b84e7184a135c1078e5d02d653bc182925b26be302c61d84230bd9029610883eb0ab21dec25a80a50939025ea7586a307fe060c721809728160a9c9af83c70fc2127c612821b8a2217cc63e95e71645025e9af8641012e0a441d240c7800e004c11983190436512c30d80c68437001c00982330632188c2d283e323561a4c42980b10152086c55d84bb096a130c20e84df27024d0414e83e9890a4d7a14ec29d0ace4d7c71d8f9f0c7e1f821f1c2170ab2039ca2343dfada603ba119c0070a02004c1ef9323046609f40a486d90fd10f7e28083cba4b203ba1dfc7a10f3a557432d438d90a6085a1b8c14b0cb63a0ca1e4367829615642aa84b5093a1cac32e926c86bb0cac1abc4171f890c9e1f58416863315bc9f442919f3e0d7413a864d05220e3213ec7430ce200143bc4261a356512ca3b42338e861de40028df884572ee42018c3a81df154429b4013800e004c18c804b028209841b380ee836f187c30040ef86ae098400383190282012c009832701de06dc2b784610a9106de0038319064e082c3da8203044610648d5814b036e08cc1158ee4836f001c18c832704161ed4101801301de088c20c82612356052c02583e90c3e06dc13e935f057249cc3d685b922c10c9e1308007063205040258013064e0d9e2b78b3c864f001c18c91ab083225dc3da821107ae0de4835431980260c64077800704c21a6c4bb84532716496405e83670fe64bd218cc00704c21a6c18c800704c21a6c1ab800704c21a6c1e5801312ee114c05e925927160c9c97a861b21d65ba4b31877b0a3a0efa130d0cd002603e4229826085971b4489f41b78ca60b2c0db81c91f65091e3b4856a808b025c6a34013800e004c02282370472091c2b7869b05da1b7c965877d0ef2052c1018209041642ac1b087210f6a0d0c183c3f70832088c30f809704f9091e18c8246853b4d7c15c835d06e209d2123c045048e082c14e427da00e425c0d8914c848f0d5c022822304fa0c1c1e58247000e47740b689772da61aca1e5c2ed000d0c1e0228247000e004c022827d29e6088c11c81d523ba0b2c4bb845327164964b698087057209d42d9845707bd09f6022861f0025091e103829c80e75b4c4bb4045800e004c0398419008a06541f1856f0baa188a115c7ad26bd0116003801300e6106420d82ed05d6181429e81d507c61d742b7869b0c464b2c3be877902c60de40a087210e8a45f42c0888704d60c841fb8361006e0abc10a83cb01ae011411588bb04b6014c2568d99048e193c13e830725b90f8e039831986ae1062063c00723ba0c646c34073800e004c039922b07c615bc34d82ed0c461de406382110e42563c9a68d472726374475787ad09610f8e0398357a45625da039c007002601cc2b7869b05da188c965877d25ee1de48ce874506c2031cac78211041e351c3da8343012d031e1bc83d680e701cca7580c72b1e43aa063c5a5018e0a763da8976818f01cc0c1841d071625dc22996d30ace20bc7cf87c70d8e1cec9978b6280e7088c00382ed06ae0e2c4bb845324b25b4c3da84470c9a0d7421382b9083a0b4c0c490871c160f8c38188f110f9004e0038011053a004c00284190c221de4101820b0dd5004e376829d00e655b4009800700220bb40ea822301f2114c9c587b52da60a6c94e820b040e083451687f9018e0b2a14ec6fb0dda1c1c14e83c3842247aa14ed1eb000e088c38382ed03aa084c07c845327165b4c2eb96e9078609ec734829d07bd1c1e00382ed0ff241ac37dc4190ddb48ac07c46eb8e420fda008cfff0022331a148c40305a60a422a4c5490dbf4b2c4aa877c874b0e943d697c68acb1fe422a44e7abe25f040d144b98f3a1e7c2e786ad23051006a61816a86d3100463443218aca12e2183cea1034e3d8213ec2a306420c1c13e883710a908ae15183690fd608ac411832110e2139c45c86de86d300dc96e84b9060e201425688551f9e42e443883688dbf3ddc1b48f3c86f352141bc85d48db71c7c392872715111a6e2b792f88c23001497c4457a21e0a72063c0c70d36115c0d68ec31d3e3c5477e460d8c22183425c46d7834e3cb2335c65b2df2155439287270cd50c0e74685548127085c2ac830301251b5636a81b3038a3eca36aceb1035e3b42128c2512d6d1b467fd81c71e1d06460c885a68d8304bc096806f2aad1af681481c51e5d06f60e081bd1d311ace1e98ed3050a08cc7da858905711a8e1e98dd10aea0932242c7490eaa302a126c24d2c1e121234ac6a30d2a3b8a351c1a9037e3b4234dcfa51fc63cec78a8fea874b0e948014485890a435234ac1b320dd1a4e44385750b011a1e04b8ee487d3460c1f48e8e8cff3bf47f181b9218919ae00a965882b73ca40dc901c82b3056c0ac46658d723a3a331d0bf1fae43f478090de87970f2c76f4661a0363382249c02d12d2124a27bc559009e25b216dc0c309ee0b6c4b9465b8e3e) (ReplayFast.packedGroup 6 0x53f40a580150ab2155439287270db602fc311808509e60e9c00f808f01220f5c20c87992fd5021605f8623000e004c1e9814b0ab25be4b6980150112085c10e8183083a11042ea8459014a021404a96f9002a39a40a585550a36156432d84170f320c4c33582bf0cb2271205fc01307be0f4a04bd017037243d2044c013000e025c0448085027e522a042c14b002a5be404240978026001c05f83d30186188c4298f93058e025a061c853000e004c05f83d31f260b1c3ba87430ff21bec14440bf82960e3204bccef06f1021673484f6808f173c8754013800e004c1198047002a025c20b8085017e081c26c87d70c3a5baa05fc007008e00540098233012e02141ae877b0306052cb69831904c610742208417014b46dc0a34085800e011c00a8097082e052c17680851e3e085a042c007008e052c1198237010a0ee4220828709b215b410f4085800e004c1198047002a025c20b82cf05da50f48db835d0632187c0b6977d0109025e02382330026001c36e8097014a081c0b584d8814b08cc0098007014a39940238015012e1dec0c1814b0dba5b4c18c856104c610740a8814b291e13c43354097800e004c02380a505da045405f92d50466001c0098047014a052c1768115012e02fe0a586dd0432085c02480bf0186214c249837724da0e5412840a580261b740238233000e02940708207018e05ae3eb861d0e421e6a070c0a500261b740038047046603842b6816b0a3217348f8819326e657142898a51139649b20b5c007002608cc02386dd014a03840c1814b2da6005418c877b04c6107422081518c361a040a3c08b0342051c3e09461187e3204660964b1949051e61d8c7d197a32841c0964a81c300540a58e130cd61dec1b3408b81162eda063c2390dba052c26c919d06e21564220872b24da0e5414582512d024bd2052c0070466011c17680a525aa011c00380130466052c17680a5012f1b7404b40a58296086426684550c360f8a045cce119ca32ec61c848f193d011e04580a5040e004c00382330632011c92c8e65046e060c0a391d50af604bc9af81b70c3e0e843d682ca814b004c1198047000e022c11b8151287a04bc11083191cca496405282850ad205aa052c007002608cc18c804724b24d7c732808b046e04bc0a8943d01c208842d2861d02d61b540528eb70f5a1e643cb80c7041610ec1a3855909ca123422c8499097e38ec886829507e6451a0b5d35f0f020fa413a82b90d1a14446128c0b18fa2ee4591836d0146047c3a0840d1b5e205c0e940e18ace105c1678147184a038475b4151800e004c1198319008e399492c8abb0ace30940a38de50c8103866f282b88117011c119801302d602c40a881830116001c070944b0632399492c935f036e0e94126843b1c8506de13a82b90d1a309463e8bb917a62c8a0b5c08b002608cc07086dd082a186c3d041518116004c11980e128962aec058861b08a9022e003801304660384a2580470632399492c81470306022c30d841720d5051e2b38c2526be3e7c32083e91816328461d8c7d0e820db428884232d85022e00982770dba001c11980e12896011c73292590f0e186c27f808b08a9038602382330026001c18c8e6524b2188c2d280e1028e02c40a894eb02d608449af83a504ea0ae43468511184a31f45dc8b230d92028c8f783e5075505ae003801304660544a75804701c2051c05883190ab2116424c84f31e0e1a14114836a82a3011c1198013000e03840a380b106320bb4b488321110e0d8c3b4866104d5051e55d940b23aa084432d40e18466188c2d280470026001c18c8e6524b2159c61280e10162105c167816b236e060ca7596cd02a20da478b87e10b520f9c61d40e1800e011c92c801304660c642b38c2509fa13fc3118e650f0e1b7413b808b02d653ac3bd8477036e012c0a3814104224ac46f08df50df225346a38797297244340708f24836f156427384ed0bc105ae003804724b2004c11983190ace309473282ed110e16049af827505721eb43d485111f3e302c61d8c7d0e820db4b27408b90a6022c1b287010895021e11491b6808f001c00982330632011c28c832b1f8a1734724835d04c201b495295c50e42270494d86bf13ee159c04382390406156c32d84b714e6099c98540878b9a1a047248e130ada563c7a485051f621bfc7f940478466001c0238239010e080c31094470ab1021e00380130466011c11b812f0632021c9158abb0c3e50f4300415197ba352c0a88b30814b3c4c84a81ad2005021e00380130466011c11b812f0632021c0db87b10f6a1aa410592d5014a001a063cffb1e1e06b48484087808e001c00982330632021c229938b0f621ed4354820b018e15b430e83bf0d0201ac20b830d06121a144e0979f05925562063c047000e021c3da820b0f621aa4052c0130466025e32d8e6e810f001c0098233008e08dc09783190c3e4d7c2168f9f0c8217ccb8b827506b1011e003801304660c6404b845327161ec43da922b05da1aa420e8047010e08443bd80a50c461e6c2b6849d2f3d029600380970f6a004c119831908a64e2c91582ed083a011c04382110c365d72043c88705220ae2023c007012e48ac3da938b0466011c108877b1cd20224b3184f70a3a35ea023c007012e021c009823305da48ac3d8938b08a60c6402383bb1f3d)) (q (ReplayFast.packedGroup 6 0x1f820c9c209047505862058c3a82572b3c3e08a78822b002c4bb40fb800618ac53140f582c24a2a002c56f0009002e00580a4817f444c51240a5800618aca78405d944a00763de8a28801706a496a81a9001600740d1801d001606a407d81152a6e08b48aa401d8352002c0bc84c101f60036002857c8017002c05f958f0355002e02e80ab035203ec260800500ba007400680ed0016470c00380a504f60ec2052c1a901f6001402e910b103e106202ec1a901f6001426086b1032636c46e4805d0f62003c05280630bc61774653871d221625ea052c00f04ee1ac435c862d0c6218bc56f89b106aa442c4c7841680bb064c6e48db10c5a18bc0d480fb000a5dfc35886b90e5218c43d8800f01ea017456f84fb2eda01241078213014a2a644228dbc81eb1ac43d8800f035203ec00286b90e3a04ac031897b0bc6179c02480f5134504ae35887b1001e18b431781a901f60014bbf86b9136213ec024812b0831068ea9b81a2836703b4a6487fc832703ec08ac5d704ee02c207dc1a90c42064c0d4953701f6186c08a419381f606cc006862101f606cc00686b90d561c9c2cd86b10e3a03c473787b10ef213e40c9800f1d2a03243d68e7e82571ae4318862f0332263a07dc1a90af203ecab0812a81f706cc07d958f046a1ae4393859b0d56217c27c41b38c3606a20d5cfc129ce38040d78dd8835318ac316871d0eea37b43bc41a39b7612546da81b31c01045608a8db51c5a06d470041938d721c9c2d184f91c2a370c0d68df0831f001c11d416b80ca017c2854147828e42820b3c10b1599056600d80610255054679b81c51d35051e76e81bf20f504567c08e15038236ca081c187030a30c2072c1a71dfd002679680092159002e922800a81c31e3454440c78d2a5bc2061d0411d8a069c81940bf9c3a36d471181c51bb1029617f83b4801b260400640958cda06f489c409383122aaa048c70502050226b4d879a810b0d3c7b5407ba15a01ce36b9100808f3b4c75981b51f69007e23a8fb9037e06a476b401380263b5c0e09074802706ac0da8ee8801709ec11a4007800e004c005817b003e011c039856f19de08e4022814b29a9011e003801f05da004c005817b008e01cc2b78239008a052c105820304124d4ca6a81670f6a4aac1a1872107ee088c20c868680e7004c957800a808f001c009801f05da002c0bd80e9091615bc022814b0416080c104935329aa059c3da92ab06861c8418340458ab2196c2aa804f1b821fba00fc0130016001c1e9814b002a007c022804700d90116003800b00260f4c0a58045003e1e7c023d2d50cb5007e00580130c3e5f82005c0070016007c02380730ade00144eb4073808e002c039801f0026267c0bf80070a9e0f4c1ed80152da6512c15f8ff121d63ec403684170e0a1e5485a95bd011501ce00f80130016001c03d856f07a653f40a58072808f002c30d800b2896007c3c38013000e01ec042814b011200143b8867107ae011c3558519031e064c4a283a311c2124c6a6821c8113004c9ab800a810b004c005813f1bf501ee9ab80050ee212e49fe95d080e7214c136401f800e0114005856f0ae6004c00f92592da60d6a00fc007001601142b780f88017004c003801f0586176432d8559009e03cca7184b500f6002c3c380730eea0b14a9697ea80e70b0c2ec8559096a03ccaad82c30bb2021410e400b800e004c00f82c30bb2002c31180c3008b004c03983d28017001c009801f058617642ac865b008a03940058787017e1dd42aa82c50e4e146428d86710ff6022410985da811308648cd809328a5002e02280070026007c16185d90ab2013c04482ed0aaa1594392872b0a32023c18184f7034643ac173841b0616002a022c0070026007c16185d90ab2196c0448f93043a47340228787010a1dd42aa87270a32146c0238327061608a4052408587a648f42208582808b004c00f82c3000e176404883d32da61f2200fc013000e007c04280450092039c04a8cef058e130c3fe85d92ab64ba204ac045010a188c003801f012a083c0614095808a021431180070026007c176808907ae106420d801505ba030c0a0821529aa0ff439092aa808b02143118605000e004c00f82ed0eba022429e80450e86384c67782c7098617647c9941d0ab21554a71851b0cb2025400a8229027e46dc5739514812b00dc0ac878701ae596436e87990db20b3c757836107de13ac33f8f1705465a4a022c0850c46001c009801f05da022404a80c702960504108813f02ce1ed41a18045032a1752022c4190089031e31180c3ad46175204ac0850c46001c00982ed01120f5c7c9841b057e42d48c185d4810b001c009801f05da022404280950e861dd416385d90aaa37043958519008e030c04784f7055a173c3048fb10d021a2441d8eb48187001c009801f01120bb404280950e861dd416385d90ab2155428d87fb0f62146402387270f0e0124135858108aa086430687990186105c16d850881874f242bf40958aca084c10787b5060618248a4929725c10216003801f05da02240098085012a1e1c3a18775058e17642ac8555043a1c9c28c851b008e0fac19386dd014b1964b2c4095803e02441e180848123021400382ed01120c0c10e89df21d5021600382ed0112004c7c982c70eea1d0c2b2401f8112004c00383d329f2) (q (ReplayFast.packedGroup 6 0x9f4109841907da277c34e80df2d9a14b40ad4099850e1e2c27e84ff12ca087497b8dc50d3a520cac781db03a6081c1094097864600e40a48cbf01322adc1368267050e09dcac791f7012e0534226409985960c8c01c8149197e0a1c11a821901321134141423584da0a1cac781db1ba2277c04b420782b611cc66a41db8bfa32c20a6c26704ee563c6e883eb03b6037c2178c13023e2e6a0a4c03919d5030e28c80c32ed61414054979b00e20532061d1850292030a0c0d641005505462fe85ff1909035e99383410675020e56786168073017401c8acf0106175401c88a108fe116406b800703a61ef41658bb7191a5f0c37885ff098e227206bd6a32356228425a875d0a321e2c29e860509fe5274a4184f32b1e001c0618965028608743be81630d3a013412d9321006f0ecc06b89df061e093406080368187042c964935b253900e667280830baa14643c585a5190208544bb88a108b2054464982fd177a0bfc48b8915112e217401c92e3164e030c66b414d8f160534964836b004e0f5c2d1874504de42d420d4151ad461464a41818305fa09ac3a292ab25de1a0c6f040c399921a72041c05d0c0a020c1658977046a030c302808306461ef40e9834518321b4c0a8878b040e09841438bb70a1e0dd400b84970b2e060211ac0c30c0a020c27e84ff0baa1e2c3de820703a60d1428786d302a225945db821d25ee125c0c0c69d07e505462fe8c09085e04cc11a958f23ee0a8c764905d037e4e5482c40c38c0a020c165897701865dac302808303020bf42ea812f0562005ebb580170a0a130c3be87750e3e0ec42d1826312264c3c3328150802f1e2c07980e701da121c00b83d7029e0e8c1d4841b004e00843be8053216a2562158c78b0b32165c16894071f0a0eac20c841b13be03cc23482b106ea0cdc8d743ab8f163e1455e841913be0dd4a1283ab1eb21c1467241818302141426186450ef90ec62d182ada61e121a0c0c60501065dac0a980f301ce03b4243812903023e149ca841b08022d9c6598c0f192610ac2fd809683030ffc6e88123996617ec64940c38c0a020c165897709fe13f4061896505fa1de43be87450cce32945f08c808187181404185d502464c5c22681812906086449f80c28303563c8fb8181011e066c082841904d3351c1568dd0830310647c241238c0a020c2ea8123013313f4015897914ba29aca41821908a21c7c290893f25ee1c0404c8775005a121ca35841b058e09a4253882c8247181404185d50b4a47dc65282fd19020a1c9e5891510ba06041de8c0f02462ef20c0c77d0302199c6f0868317c102460488f5882b7056c87d4235843209dcae58234875f108cb6f40e18c520b4c1ea4003800603821d5c0030edd0e9e0018b28874b000c2a643a380065502158c00305610e860018ed48677000c19d43958006369a1c6c00325610de600188b686e3000cb36436b800621821b4c00315110d9e001958086cb000c277435d80060e8a1adc00310dd0d6600193f886ab000c8ff434f80061cb21a3cbb7082211c21a1c18725110c8e2c385d486172434a02942108720dd437b95b9235e57fc730877c81b707440e680db25310c1e0c386a0860702dc79d42ff8d8e4db45de42f7830e2a5217ac9d114490b9e500913b14650b8e60a8ab285b7028c5af42cb95722acc3de8ab68057009401584d312b1054620c8150855b07ec23d415182a2351a014c12d025e00a4aaa428985120ab2164cd8b0be235f2162c10b293e053a08ac71902290b0e1eb88530109024e081809315350afe45a936a8573103c4f1840513c10ab66c085f11b1d0a9e0c38cc085470e4c09991f7209108ce49084c928dd075e0eb8232853f061c550429d80ba181419142959bae58aa148c29114aa17c452f42918bee17f4527428ba46227aa144c5f72e910a1e8d5812f025a53ac03780210a42520c065848684fb09f4b1781e703c63d4a13ecf9b220505de0bb812e845f08bc4ff415182a2374213dcca1023e2ee213bc2190b0109ae652899904d62ef2136c42f181909ae04e8cd684cf17fc6924263a942244c5844261868a2edc6468c390de2003a128c2f7162d08de4f381dd03c640c20ebcacf15f61f0457f40c383ae0ebc83281e9018508d681b8ec9034e41220a8c1e903fa0542095c12b19c229dc3dd8a74825704ac57841f193b627743e389d882a305447b541db83be214c04b40df81be3f5200bc01703b607d40f481fd1eb5076e00b81db20f207c47b94017846a08dc00b9072846f07740f38f5e846b076c87a423396022654581421990a60864243422d939e10a45044037806e3c5c1f7867f09a20a94b4942298bfe17f451c4097812e3c8a10fc6e50de228f210ec7210ef1086e2148c2c8433054c95f815480bb01745154215994a084e65182078f7a327a0f6cc8103a7399c63f41c1830607b20dec73f172106de18c827c8357188454641a9861e0bd20d1c65b15cd02762e5809c82bf057c43941158eae22ca07dc71f0fdd02ae2908434814b17ec723400f8852392a005c5ad1c11000e00180ab001d000e35880030f62002c07740038006186c0d186b10f62002c316862b0d0a045413b8e2129be38ec05280fb18fa028c6e541a3816209dc007c6b10f620452001c61b0d621ec4007800b0c5a18ac34280031c7612247488df70a5a) (ReplayFast.packedGroup 6 0x7c9a0858d0b01036e63d86cb0f061e1c3a1925924620f145408c6d06c620045a885930dce377416691fa8187061c2d284c905c24142054c511017a2c1c5889051118a230c44b88a910ba05140618465236e1b643a3801f2d820ffca10825916160db4be240978b9a02f42d28c9f162a31bc17c8bab081a132404b889b108e22449188b54812f1b2c26e408ba85e0b348c0401fa42256e4979400f802e007c04b800f045a005c2e685a5139e289450e8a151432282437285f709925b2c9a388c50e1e1c4c3a4974f1012289c4f283ff205d003e04b85cd0c0a16940078a9b15562a9c55181892cc2144446188c9115220645478e7b0806047c3a0845f08da14d43a4875301b5003e2e6808b1976325c2d086e5186210a45d7840306de56cc007887b194e21745cb83188117173408185a50bee022c6378c291c0e4f6c46492512fc62e9a045c5f70b9a040c2d284c90b22232492880a901161f0461d822b118102a62e6819f0b4a13242e681030bee164405487431192494440c88c31152231444b878701be4ff41ff88c1173e047c1e28fbe81bf144420b82cf028a46dc0a440a98bee30b410d8b991755025e51585cd190216940548ab9194a33046748c3f0a221cccb6588c31152217404b8bbc8153169405440c786de047ca7040a98e862ae46528cc1187e1444b6588bf16ea2ef200fc01f002e02a450a85cd017a1e1c4e78a25143a28642fb86e511ae1f6449391b50f8227fc51383750e8609243ba8a210cf60e8436c8a232bb6306c20e8648815328ac00fc017003e173464080a918e502f620a80bc81531e1c2d28aa318f631bc2fb81870dca4f6c46288c30fb24aa442e8927064a46d43a193c917f62c441ba83a7174e4bdc3ba811f0e8210341de866707420e4431d82592d8231da00fc017003e173405484150f2e1e645558b19192e2ebc0c680a3023e00e62e6803901be009cadc812d018d037eaed92f300524844063cebd1d56077475440a9a36e02f40c6401f8152005c2e6801f0f321e5c20a80c701be2acc3e08ab481bf0ffc26485a50bee061c2c888c51186232444b88a910320adc288814508ca0524aed8023004e56e4057812d0b01031e00b841507fe031c5538781156629fc54780df0146047c1af88331552060c67783190cf60ef455886290ea20a345c28a8506da506c54b40c7882a1e641ff84c90b9a16942fb81870b22231446188c90fb2225c42188a910ba206449380c70a22051423281492d82150c0a382590d3e462c083414981864fcc5d9414788ca5a7cb6085430046009c32495b904b202bc096841d0642306c3d7852b0a5a30845da41458a220b6c73d8b06818f0be4ba18b14803f17348db80c7017a007c0a240bd90521b7416e8abb2c1a24ec03882bd2f4d007e2fb8187056e46dc0a38ce1017a00e4a75801e828f1f046698b230faa2ee2063d1b72792031c0a2caa701bf2abc53f87d5151d031e33886af288217dc05e40c3960e16a473d40bd80723742054c0170b9a33042d28ca5157213240c39051118a225c0548415018502a60c39051118622a446284c9236e02a405e818720a2230c45491b70152231444b84c9164e19445f340c3ae8a2c9a05ec6dd05ba4c7c5f340a9823e232c66b40978e22047c259401fa36e007c3b28769028e031c26195c081232b043e08abe8073563c55d80b0806f061c0c48a9c802f00e42d28017006e48ac22980910f6900e60038037807200dc00b85a50f6a4cdc048c41d145228943639012807300dc17a8017006e02449c589cf012e1ed4bde87890072111c2ea4097a462121c92c93268123025cac78037002e02a405e809103e102f6b20819f27164964abe976b0589024600b80372b1e025c0549259012102a6b20819f271649643da87b1266e037c168957d2ed6277ca4f82c5223a02a430a810d13a502a655e911d1f0a0ae420489e913dd025e01b82f5006e273c00b87b10f6a0facac7803701be447492c9231220e27acbde976b25922af48d38a24806f005c01b85d5012e02a49c584470f125dac06191cf121a1ec499386b50b461c7c1d180bc81871ec409786b50b46106438f92f707ae06cc3ba40a9a4625ef499384472ed6054c24382e30f621ad42d1871f25ee53543ba40978baa00dc00b938b2b1e165c06181812afa025c054410d93e2051412040a9aed60b14171809185a24e2c99b8090812f527c16887b10f6a4cdc06f976b0d521adc09789df0446374475783ef223a0b1423d80a9012d030e08697bd24620b449c5976b259202f6171809184fa030c28284c3017a0242086c1972f7a48c41ee87890f621ed4bb586a913be0fc409792c91ba21a74a3b823101be0b7c757822704a217ec1d640df81e6396a061c0f30cde02460488abc81533e1418a8412813308dc84f4097875a15045704039927e52840a9810d0efa1a74a674037a4b2005e01c8a29000e00e45148977029200e41918017012e0bb465f878b0a32228425a8459006e02a416580990bfe324204cc5811ba2056c0e9821308320fb4239869d19a900deb5181431142116425a82ed0a7a1d7430284ff230a13cc6f089652b1e08743be90ab02c60d8412d897f006d025e00b8039064632fc45096a3096a46ac061401780720c8c0a48cbf012e0b2c04c8267050e1e2cbb580172b1e165c16894071ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x40da0b2c937003600640ea819b0092012c0b282951ba206e41f594b68467078c7b6406380c62ab2117c7bd136d086636782188457017c4a742278eb2355a0c6c5190f161a720bbc111238e066a0b0c1610cbe488c15d86f90a2a56843b987b1139226cc0db80f882c3197c91182bb0df25a142b88de08287197c91182bb031a050c6f0410d944e05846734109a716336204cc6690b7500ae08684190b4a086c0159337088e1ed492c82ed1656060c20e8099174628446298c49169e001c08f8303153d026692c933727161e145dd836f07c221f404c89eb146a29bc51f8a7505a6131c364967281330dbc003809915f22b445618afb051e2a2a04cc36f0132356c67b8d19045e357a04cc11f018e40440f38f3a805732c49c5810d0832086c11392590056026461b8a111892001c2418a9f0bf6456a04cd38b24b200ac1158099145100ae027802b094502661b787850b4a04240c29099213e026429f861d213504260038ad915f22b443a0811f0c52120c084971d2016199c0bb8afe845725ac5f489fb179200ac003848309462a4c0c29098844f060c115938b021a086c92c87b5266e1074113823312de187c0074233977616941b783e110f608cc4e38d5b14de003c11080c684670dbc3c2822d1a3233dc117c28f16f108b63a096a8844f31945f68da1044e357a115d38b043603343da933718ca2fb46d08d5f083a089e5c586290d15043610d95c524b24e2cb7484a3043e32c408680cd19c504360868622843f4ca42cf410d80aa1064086421b8446086c514421d8de65f4a10dc22304361014504421b844627ca10cc51109924dd2109ce071901081e3a386d90a864dc433d938d2dc24c0a0f8c08f1f09052e3a187b5072a111c1f8814a837f061c65a415b890e46ac0ad41bba0f2427c0dd81bf1f7e3b6c8d58853090d026604c9071213e46ac0f382c283bb042c9ce41259bb6340452f85f514810036006858480b303dc02c83850249076e2e293ca83b3001c51541d38da61cdc3c941d183a215bc0d141d18ade06320e5c35b23bd070e0c585f50996206a0d9c56f0199068e0078622831b012c97e414b8e561c843c487b10f6a473c354835d036d04263148757021246520a4c14b02922bf20b1c1cb038658a2094cecb02524522053cb65014e2e343de8b6682b7056c7ea8f3703e63eb20adc15b1e8607647df415b83ce077479a415188f2284c14f8c5a8107053472f401781062b3c00b8148829b050466085fd194d05260a482c88297052457085fd0bde2ba20a4c5f70bfa35a20a3c78f00b9051630d800e828317dc2f88cb2827b10ac0ef4123a8260e92083c1510245040e64e8c6f0466306a070c42f154d036e90e870501c102a6314978e81435a7c323869c807310c45a840178be233ca00ac0071439003e00780170b9a00e450e400f801e005c01c80152da602a491596d31432028450440a98e8649643bc87752ed6535200ac0390152005401d40c385ce282a00ac0a9002a00e400780170b9a1e1c2d2874301861dd43bc8369079e0f3450c80db233a052c6f087fd0a3a146c720959d01ce19647c9838d0dba1e641678dcf0be6285a06dc7430a221e0c50a8a09143644944f98e3704921d041b788c31442593433d8a228187286428880c306321914a0e80db141227fc50b8755075d036e18c864519de0b1c3c384ff1bc2223435392e9027a068c17286590db20e32061ca15144a28244ff8a1b08460952054c0391455005601c8015010f28ac01dca250f82289a00ac039001e005c3a193c90076005421b8375074e4b4497b8775079a554c50a80170b9a021c3a180391bc228ec50c82491441021e3c386d9049d00ee50a85a50b9a28ac01d93c9140a289450c89ff224a021c37293471ba621e448387ec810f087c50284c90f06289450c89ff080e286c50b89f311ae4d1c3a0836d0ffe23146e995df2df6288c3918a2080770c646778645027e5354282814125d2068c19a80868073001c007c017001e00e42e6803b143a00ec2e68c7300761734555803b0b9a067c3c38c31030a473c92c890d0c9632ec6438b590d921b9c26382d3175e047c201836f1c56382c6ea879706d100ee01d8a150076273c01d8a191412062cb6588c924a2473c48689eb05a6109448f93350e1a592c4fc40a1845e289a01dc5a5007630a46378aa3174e100c1b791cf24b224346368b510bea1094404403b8b4a13248e7839324b224340508a8f15662a6c5528a8508061b240c486e705a600ea050c1870152144482888c3119222a442e881924a2030c06d811f0e82100c1b7894b1cf61e9c22f853528020e3c41981cd08da0aac3b1895b0142479206dcba92c422ce2061cc2b2c422d22054c18709922eac6168c9f19062d5420186c904ca18e204bc743078900e600b800f0b9a00e450e85cd00725ef405e89cf144a28544f289ff05161324364878306a20b34215921d2716288a01cc5cd012e2aac2e680bd012e325c58c8baf031a31cc08f86d90e8e028c01c40978b9a025c55380a90f0602f45598a8f1546047c20680a324620eb41b18a85051a36e43608ddc815302f453f4097812e061c2e685a50152030c06d85f501bf496463640db817a14440548ba7023e036c63e840d18f61e1c2c788c51186232495488a91032261473d81d118ee119404d86d90e8e) (ReplayFast.packedGroup 6 0x52e17481d3037e073c0a541d3837e175cb7441bf839e2ab450f81bf24b2073c55681d3193232d433c8c8883a74cdc5ad41cf800e287a0c5d1ad144904962ff85fb14a901ae03580a900b9045643581330bf6120c08a40a980d6274403580a90bae187c09240a9943201ac17a806b1d0e062c39c85c50efe285c26386e70d9206cc0a8922b2da6114c504938b13fe27ac1698a23128e5dac1b98279015204bc89085251fc9062e0358a2882a3188c069d76b01f901ae50b806b02c2054474291b714424ec42638731031501ae280806b0e8e1cbc0698a17098e05849d881cf14d2292452d85af04fe4e2c53241cf82c24ec403587470e5e285c2638a21031719cc50c8a1d0b5e09fa0b0d20302a101ae035815181a6289a035ce8500d61e645778e6f001d01ae069806b2415034e3a180d302a21e6a07ac45b0249034e413911302a21b645108a170dba27944138a1908e61cf4b6687430f3e1814515893512620584bcd850501a603c43118207000a287450d933d2b8a17e4a9b849b22ca44dc87d901d09020d4c07a416189864dc49558a23143619a42fc916c82a31404577811a824b06cc007411b8c3e003a08ccca5190216bc2398511023209bc2c3811b1426001c73d81512cd2229a08dcc810b5e11cc264851104ee09bc39f82dd0236231446187d9255222a448c93d9031214e41c395bb024a29f208dc277190216bc2648511031609bc46b90510236076416e84730d9e273c73d849711562c0c092c4150dba4c7a08dc6670b0e07540c381250522197c538866914ed04660c5826f023218dc08d88a702c233e451b81898a2216cc73d41618236224c0c581190c6e18d42648ca50b5e136a08dcca504de062c1ee81190c6a18dc08d88bf2cc205842d784c90cae29f40ed947b122d0586137811b117e0dbc39f86270f0614443f396610b5e062c137873f0432199c2ae8761281e29ea08dd1a3117e33e451b93970d4a062208cc1610d4a046445f811b19f228dc0c4c5110b665ab208dc1610d4a1a6413e8ca48233058416a82d70d3209bc1b7818b0e7e2354409885b051a18f459693d908de11ac52689ab000e16dc0c4840315b60e3c1c4811b02320acc3e781cf0fa10586137836f03161cfc319828f0a22145c6378d4509920a0c42d890f03a629346b280070b6e0624201939715b60e2443f83bd0fb20cb4124831902c23572147c28304de235414693d9051e29320e9c5b5080a074a147d73924ae4e5a146c85b06de33e451b84032f890a0e13791a3272e28dc13791a3272e13243678a4d04fb11cc2d78be484ef28ac1378c81194a1f54593418b8316320213ac5f12f61062e65284730b5e1444137923f11ba22b473d8a2a82c317d40c58d1b0b2614340b0949c84df2f0c5ea826f118a41444fe800705ed09be5ea86cf0b5e11cc264947a840f16bc311855d0431040e18e8c808047008c64f40e1844a2a9a050d6391cd9008e0118a19000e02f2011ca19004602841de80e12f7a09d2070c13f27d237e400280cc814309bc64d800700461d1c36c8681014209dc64c8267003e50841e9923106c609f48428fe909ca0694a1e90ca81431a04011813f0b9d008e65287e104de326c64b8ca50506008c3e28c9880471b643a187870d02081c1e285a51432001c0118bff154e03842fb81870205008e50c800706ea506c050836304fa008c0578ef90bee2a9a141c6d90e86007c0038a18845f1f14652413fa456496411781b306164fa4322813e84fb0e7c58a426f84de325c6528b150d8a189c3c1922b154e48c45aa86e9059a496464184cb11d64eb213bc7cd194109be3628c9718de132458a8a19014616dc0038aa70bee47b4131426d8d7a4582135c7330e6a1cc45e74267a89653cc00742658bba17dc5564263830e0cb209fc13f0a0909868bd8c3882a7054c233425b8c3e051212cc1870b7239ca12ac11f1f7d017e0cc805e812b04ec04a81fd2291094655a8429187506be0d790e8849f512c31141c983923e12126d3db0b2213246374249849232646c887f51a0509262ef8adb158a1fd457b423d997617dc559423585424a8c55c422f8f621aa42b7845b001e217a0a1c49902c2050c2ac4181830212720b0c49902c105de35b86af01ce0d5200cc01902ed068e00c81a2830300640c0400f8032003a0a2c019028908ae00c8e748263006409841f780322cca0b5c0191ced059600c8de081f7006407d415980321d9a055c01914b9019600c89f480c30064055405f8032263a027c0191311012e00c8910809300644ae402d803200b200dc60905d1006600c8007126d00664a0801900360754030805f0092012c11e848702b2563c0b2401980360754030805f003202b411a8159009e08ec0b2404f80ca012402584870c3e59f200dc065009e012402581d500c2017c00d801902d6250c115416b803224dc02f804f00ca05ac0568ddf0092012c0fb8559049226d44dc85f7135e133c0ac824d137a1734117424d809e012c2ac89b50c3e56f41174249809e05ac0fb8937009617f44d089ad0b8e092430f862522de151c831424983ee013c024804b04fa3a2c29f854103ce3d42120cec903d63a9a032c06500be141211ac1d500c2017c00d80190092012c115c19d0476121a0fbc019126e017c05681d50092012c115816b0c3605644de41b983ee)) (q (ReplayFast.packedGroup 6 0x6a03dc0130dba1e8420a885f000e1a043c3958f01da0de426085050df21bf499e87010d0a38ec0498235089e429a009c0b10172088400980dd012e001c53f8a8f069a2a9a009c0b90442037404b80070d021e1ca75812f1c4200a4a25807505f609cc1b4874300f6171c009876915ad01ee003807b0ed22ee456b8a830c162bd206ec1912ba21b0483540978162105c05c8221012e02440f49148818b1f5464c4097817208943c380c5012e0ba2062c221049d02e605c85c70b82031406e8c990c4602e42e385c10b6e031406e8c99192e001ca2580e50e3e5bbc998845521d60b4420b8095154d039605c85c70b8216dc06280a301ba326464b879b0d5a4a943cf841728964ec400380e501221154a8f8ec11dda1eb40fd8ada81cb16dc2e38c972ba24cf206ec681000e55ac139823f287a028c2db85c7192e4ec499e8bab1936329412e8557064e386c77a40c58172171c58a40b9800e1a0405c809b01462c7406280dd226253cc23e92db1629037606280b901ba026c05180e507da001c898878701ce1d0c1a780f1035603ea073c0072bee028c340913108fa55ac58e963d0d1e2c542399145226a049c8b540e58d02001c898847d2ad609cc11f8b1d13ae58f4afb868f03523f140118473228a445c178915281bb0314003819f06ae08fa065c7c5164d031605c80a3018a53ac1778fd2818b001c05c80a30136000422a91ab100e29fa05cc0b9018a02c477540c5800e1a04a1e95f7047e55ac8988f090e0a3cc4347862104564fa205cc68101721a045db8b2104ba334205cc007017250f4ab582731ded02e67758271217502763d28c2918e631bc551977d042622042fb8713101100c60bd803080574ec4015405982ba0162048c13b21d501fe0008ea480bf024c32140498092017a039c78d0569018e107933a80af09ac1c040478efe03aa019c411013900c60be978a804b011c0b64017802e0a22010ce170f1a1e2c049400190a6001c018824b006200048d5944b221242c483b90ad0c1e188c55640018062388405c80e5000200c48d59109004246ac2b1855880431824031400181720bec0038091017200cc19c831f055e037401891ab00fe057407f80e7264e032c18d833d004a015c1cc802100e6000409a84a72afa14f4327813910720a02000c15f06620004b2440218062039c06580212a35024605c82fb0062001c8d5807f02ba03fc30284e101ee14f47659109026e2034408888f110a180c27985592b3a04d40ab825f012243e479380a3018903de01880b905f603dc00391ab00fe0574361811682af05e425e975708ed045e01880b92356055cb3e84e100fe03fc302811709e604d476591090a8e31c45728add026e2b842c5880d1022223c45e825f09b6225445487c11cc614cc569415789c202e403f80ff0c0a1e94765910909e604d42a3945f026d04d687f81a71e5503de003803301721f9406b80b90fca00cc00380d481cb512c01840d589ea0cec0bb8364817300cc01880e302ea083411d4033806200cc79081a721e6038c0ba818e80af03948644033806600c402b8e2105f5015e0198031235601fc07f80570b4e0ef41cb815d026a203c43a80b901aa0f2415282af063e236c0728fa281ab00cc06a8030817300cc01891ab00fe03fc02b8135101e21d40ae839701720aac1e480d58ed2512c03940b9a176069c77b407f9d8e069c8234057a3561312021c0050ef100ce003824b0063001c70f845501c608ec0be8009047e18148e4828502ae00c406a803301fe07bc2a08137102222f412384a9095a02e2019cfa9035a3b1a018c45501c6063c22a8031000e08fa018c15708aa05bc81a8fbd1db200cc07b807f0272204445e817d001205ec14281c502da010c02b803080ff11540be800902de092481a405780ea0abc155908900fe41f2021c60500ae091a018c15708aa05bc81a8fbd1db200cc07b8139101a010c0be8009006216aca8984a901734b4c22c902080ff0c14af14033822e026c22a81ad0726086401980e30172174403f8009032640d407b839707360a14840817b0916255c30284a507b2387c3ae853a8327045c04d803308aa03560718209234101fe22a80e302fa01fc0c9903480ff02e42e8807f072e0a1205cc455041a09da03fc45501c6001c8e44033822e026c22a803325aa0022019c1ad022e026c22a803304fa02e481a807f035a045c04d8455006609f405c903502f60e4c469907d1d4a035410c8903101a508c11590b28173082c0ee407f835a0922019c007035a026c08b828508aa09f413f94f7206a0e648408ea500fe035410c83932ad608ec0be800900661fdc05c831b05364e2c2284033835a0e6484080d5008208641c9809b022e00cc405953d12060c04137427f8136045c13f426f84de42ca13ec27d0136045c22a817b031e026c13fc0f108a909f604d81170ba211540788117013611540d68285072e40d40b7818e843308640ea8117013606b413bc45501c60e4cab5823b239205bc142903507320e5c84085d1067a34d210cc117013606b475281d504ee086481a4277822e026c028845484df408429e91ca84931504858421983f242c20eec8f300e247220edc20303b9076665485fd1999074e71781cf839e07cc0f78f4e839f3d7c0fc9032837f33342188429085e2d6c619941b1809) (q (ReplayFast.packedGroup 6 0x114c60a842100561f1c650954d13a1036e92c8c8f01b64e2c66d40db981609e461d82d3083e1d6c271810d2569029601587c718161b1c3bf801112ee1ec492c87b5266e007437086f7191e10745b1806719b6132c16980da805700444bb80a50f624cdc37b802b00ce03fc91596d319ce33745b2838b181a5d1cac540ff982a25dc92c8ce719224cdc5b287b10dee337407f838b2f7a303432a88e5114a4eb207fd70f10fa23140e140a592ee49644bb938b1962029460a8ce7192233747be85fb2e820a6415f88e4814b25dcb69897701fe49646738cdd192232c4ba088e5116a055c6068977053220bc05288c700b104f60c389d0805704acbde802a80cf019c65f4129892204a48b3852f204d04a6294812882570074095825b2dda04f4b518566827b04ac12d96ed2dd2477400e8203034615bc00386ba8257096c8ee96e902b6563cb519477035654dc09e841d089a4e540488fc5025504f68ee815b28ee06acb5192a5261e1ad435f96e9232600746048ce11e9259941a4813c8187038c8719114803b0074a3b80c30ae21874b7480ab003a5a8c90541298a4e407a061c0c3003a5a8c0d1856d0ae254dc12d958f23265ba47a48f390a0a01c40ae803b025105760388fb1137a1c147f8868f0d02001c0eb40c3a3ba1734223801d2d46406200ec01d04b6057200ec25b254a464c8ee96ed0d5a1ad410887b9000e01ac0618a3710be00720aed19323ba5dac964415b83b654740d1415799ce324465f84a1196104f61188c0900b204f45b04151800e465a0a4c1c103a606e47b2413b83de07cc7aa4139a896099ca798622826f53cc1434123945e01ac52c40c38186048c35d40c7830a031a09ac0cd034504c600792a481871aec03580c28253059453b812380d628da08cc00700b1044e6608ccd00b22ef41ff8ca50017047c00540998232335a02cc113006f2a8c5538123155e00dc02c8ab302522a9426380992f760b2a094c03724b20b2a091c1231559049e03083588247048c01b8ab715661f1c55a874503662d143bc816b028a045c4e74123806e0b2a08ec25b0011046e12d8680822f05ec055403782262ab455189cf0012046c0898aad1546273c01b800882272acc3e28ab92fca496455240ffa716406207ec61f047d007e003939f033e475400f40f781ee2ad42fb8cbc81ef1f0411e40f3839e07ec0fe81f51e8903b6a2d83b481d33d8c0fc903481cf002463d40e58ef21df43a2938b1b3101f603e912a819309b480881c71e3902ae00380fc812f00143b8812280fb3c0c0e38fea80e7067c871808f0225005e03e82dd07f61c849fe801700e6001c21f805c802f01f400b8abb0156175200bc2dd00fa0fec390805301d208ec0be87a30e560dd41be939d0aaa08fc42991c901561de40a89259002d01f62bd805280e7014c2bd9448802f175427c81d7002e148a029c05300e6032412d80f880a701cc064805300fa04c4a25805d035643aa03ec0c900e603e403e805301ca0324039856f053901f602981ab01ca014c04b857900fa01cc06480e702520172073c0730ba901f603980c901ca014c07c856f010501ee571807b0a3e08a2029c0e500a61df4187934905ba039c0788d0700fa0fd2073c0c901ce188c21940e780e6003c2eb4053819201cc073830f228203940d184c30582562411581f704b61de497b80530b3620a2075c2310291039e2eb843281cb03240398976819344743d840b9807e058c7c240adac5605a479981e30529025e88e87b100e603e2049c1bb02b606940d7408dab262912044c1191a0901f606483fa80f7090c4e74059956e171455140418f021d543e191b4806f18740a24035867a5462017c7cb1449006e2d982f2802731bc004c0070d02004c36e87a110be105404b800910a60c24186801b005e15ec07491312c7a01f411d80ad08fa05bc0468089192e16dc01b8f63211241f48548fbd212642b481a80d9095a0162017c01b00261b743d0800900f6105400387872b1e0de435a8089192e16dc01b90768037004c36e87a100120c341848853012e01ec17586810b8e006c7e98f7121a200d485d811d023e010406c82a9005e5b3487c402f88e611b4a33401b8b8e004c36e87a10012025c20a80070d0215ec0749131015a11f40468089012642a40178fbc8013004c36e885f0f361c7c00387a1082a00240cf80b9000e08fc00d859b09824e6426785028173001c00986dd0f4210540048245033e025c42f879b0d024ec407580e71f62039416c80b90625039622780e481cf039c00440eb80261b743cd871f000e1e8420a8009033e4cc400380d280131a0400986dd10be1e8420a8097000e115411f91312c7a0a1407680f7001216dc99e8c9680131a0400986dd10be1e8420a8097000e115411f91312c7a0a1407680f701e603ac00440f788fa171c96d92d301e6002429687691f7a061463040f38c421152076c00708aa44c423e8aaf25b62a9a04bc0130dba217ca79809681d71da4650407b80261b7442f822100f6025ea25809681cb08d4970407b80f6242c11080130dba217c07280f301ce37ec00d40e780261b743d08007082a067c3cd871f26623d240a840e5800e1b743d08415121609140cf822110be1e6c3408fb1017242d4ade40b980a6269c7f88127062d01ee11080130dba217c03d80978c46) (ReplayFast.packedGroup 6 0x163a18043000a0024003805900da17ac2ff8265191232d46f4949e80db1d0c0218005000e00240898ccd293e37a41fc4041801200f400380590076010402bc1d90bca17ac6594041801200f40038059007601046668cd71902329465991790abe22a446886188083002400380590dca1f146618c75193232a431387d500822c6c9e48c32807b002405f803ba4b200e60048500802700e40038013144900e63ae800905d21d740088a2500b21d7401c85df007a0f74008803a807b00e42f4803d044a20ac3da9259083a320c6158403018d00e61128009047e1d7401c8011193d00f62df85c118dd00ee1188cba8073047cbd58fd52896440a015c5eb20f1002612d80390c4200e4004802b226203c401e402b807253cc004845b0d0200ac9d896d308a605441e989eb271640e41ff96cd1f12008c5068a47140500e60048e97001249643408057005600249d88a1902460044518820714cd00ae01c801100124ec4015813f08c500e612d80e6805703d400440138eba0042004c0090236004c04c401580223382009c0150026021a00ac25b002600ec00a872f0012161c01580230b66144401c811f02320c1c46188a90a6a062446292a9000e02f408d87c119a21d9431d85a88073004c5dc87c1176d00ae0098009023602640158c3b0f8230e2015c25b01b6046c004801304b600ac36e87a107fe02640438511000e16cc05880588057002408d8099005630e400980108057004c008802b00263384004811b0e92327c2888cd1176e0fcc0de402b8026117200ac11b04b61e7c009800900da161c0118099010e001c07b801119c231ecbd48cd0802700540098a14802b004c50c811b0026288400485af09921d0c3678473002a225426d401588e61cf42d78511119a22a491f93850a61004e08d875d0012004c08e800700b2061c0448ba718de25c44ba8c7718f617dc39f840d023e16cc12e824d118a230c46488431032027c01581cc8027001c0048587023604740448b1118f602f481786e507fe0272004c013143a004c12d800918e5004e066801501be004c05281390b9a002463d85cd01ba105c01c95d11c9100e602c80090122004401c842f0e86049c5fd40a58026046c06f85cd139e286407f8a25142a01ac8c98fc50c460c9ca8f96cd1442286c23985fd20be43ec0f091628027046c2e691312ad653cc23e8013014a03feb3e80ef80d62892052c0df02361734898956b29e611f40098a190c42273cafb80870e86217c4eb84630d520c9c0528831109e27ac0c58431225d02960bd87788027004c08b80ab02fa4fa434780a481bf173406f89f300122e9a06fc5cd0dba217c00880de80d701ac50a40df8b9a1b743cd871f23221e8420a83ff10be016401d8749144a0024614825318d9036e0098a18819f529c8788776819b1734515800919010056066832b002903360038a1d000e17347e28a1500da1c7c8c88161144902c69b78306815317f42fb8ca6814b3e240948011024101063a9850f0081022e66087bd197d019e61f87bd18790196008856680831d049b4402b84ba233442e863b07220e3c33b867506da479200fd34b0001007600e8134802300ac3e682e9003e004408e801f008249640544041803e004408e8086803f285408180df002200ac3e682e92762001c02c80670116061c0208681236e1d1c36c826718de007c12a8ba680832e9c008802b000e01643e682e900ca4ec4588804118ee48c4339899d0341022e9d88c7280cf4ec42fa8c7280cb004401587cd05d24ec40038059017a01066148ba718e631bc39a84cb0bea006c3af8710805700440158c7d144e002412d9562805700acbcc8059000e021a01dcc7d0012289a015c01100565e640778cbd0b9a01048c9803b195d010624f8d3a807714f4bcc80ef03aa00442e68e490076010402a951f0c450106008979901de1734724806503aa3f14033804107d6022c22740658e560ddc0888064811700447248fc507d6173434083b70666478c19f958f082e42d4959404181de0044020849f26621cac1da4067ac7a567a020c0ef0b9a342c00480868077004407785cd0d02302c5dc8ce91942334c37285fd0a1e189c020402b805617dc647925919d100ae01581d5191e30ec1e58c7d0992496467486e504a200ec65780670fb24f044938c0b1836050c66d403b84ea141cbe9402b80561e0c2c381d50022323c66d938b01de33a405e86e51646040c36584c900760a4c0a1866106c62d8c6578e590ea6022a01dc0a519d100ae2c381d5002200acbde80ef017a33a45918103007602c409c80a304f63af2015cc8f0dc600ac918935f0206029660591b51242485c033c263144d00ae5b1858718160754008842b24b2114405e866106c644ca008c97700561f1cbcc802b0f8e036c00880cd003a019c05285111941029601587c712ee0044066933716c6036c60587b10dee336c13c80a52456305400e80670bea132c05b87b509c203fc09e9083019e3d9207fc77f03064d2c1f585951f1e230c3c89427177103360528977019a48ac02c40cd80561f1c6578977019a138406d8c0b014a00440ea81330bf648c40d18b63287602dcbc640db814a5ef44bb40a580561b1c3e389771876029448696d316c63054650886513a1029601587c718761b1c3bf89771816029465780db16c6)))) (q (q (ReplayFast.packedGroup 6 0x2a42015c03b003e339401b80670e7210a401580df0b92102c0c2979312425f4c34f8691249a5e92011c01f19ca006c0338023068900ee00f803a8047007c67280370862087449087d318f6019c51297c3176d007e0118cc7003600dc0ea806701b2294c6b485c9271635dc07b83dd2f7a48c492c823118122df46908279016e007c0a2956b28720a6c7bf401f803e3e7207bc01b01b2019c529803718ae4cdc5be88650da631c206cd33701b2037c3d886e116c24964646938b00ce1ed49d385c9083a00dc39c85fb016e30e40c2979310ca227c34b93df19b1036601b80a3a4b248c4bde938b01b1008e3da841d006e144401585f100465ef49189259191a28946048b61099602dc0c38200804700dc01587b5083a019c06f82590fb2246461c85b10e72102c011402b803632b2011d3e510ad006e51280670046006c1a380368037006c6724023803600dc6638067144a32ec5db85c90a32047c1768023014607540a280f700564774814930f2b1e079c88c401b806e331c033873901aa49640d1855d021204ac6468cbb144a132c2fa801b176d0426512933716c25ef461c9259191a1ed420e80670e721f7463d4037806e001c512402b9fa653ac8d5802a8207075409b41018f7e019a07fc56f0046045c97b40f981fe03e47c781e5229d03fe8708f6b03fa43a207cc1e91f1503d607a8f8481ef15bc09840f59e960e0c05640ef800a2d82074c7b5001502265b087cb16b501ee2b780e90345014e0b8805280d3147c03d80690b8e0222076c2c106f503a608b80ab02de03b2073cef31bfa3da2018c745034600c4ab5913107a25e1a072c523027603a2070c0e120ee3dc40f9910481c339ac1bf40df80ba496407740398f6a15bc01c40dd8026167a06dc0b70bd247d201cc039034502e624383eb017103666048b6119b2323406bc2790dde045206ac0390f69033e0fc8232819b1de411587748007000c0f6407b800601ea065c00304c1031e001821a814f000c053405d80060172060c003018103160018222817f000c7f640bd80063102058c0031d3902be00183f6814b000c4ef40a3800625da04fc003263502760018cd48133000c606408b80062d92044c0031ac9021e0018cdc80eb000c5c3406f80063242036c003196101a60018d0c80cf000c6714065800632fa02dc0030835015e00185d2808b000c20c404391a6552412b404183e2066a01ec229024a290201dc00300ce30e201cc03b0c424e2c92c8041007244c4ab5803d25ea23cc0724041807618849c592592f7a44c401e92f500de4d649ce4039807618849c59259266e088401c949f2262060201cc011007100f689894f725e900ee31096d3041610fc11c804500c900e661c8cbb0ace32345b081ff088a0162017c003042900864a980208057000440340298006022a013c00309f1008e05585712f5d00567388c268027000c2eb400b800603e2004c0d501ad000e01c92590006002402d8bb0800b00143e5877f1812261c20f8013176e1cec20293eb10fa21ec42588e300160422009c7cb000a49646468c09237600ba005c86906de1bbc16982790eb20e7403493bd259e089c933832f2eaa0abc1e0810101b2151425596c6800b1f2c5db878f0c0a03e416996d324b2016464684250dea17a405b93eb10fa228c00289390d2e13a2002c5c3005d000e00980150076002401e800700b2001436c91b70d020ffc001800b00463334619973d0f020dbc0c2842907c221ec42e8825077a34e40db8cc5045a32a2011c0050d02002c8db80090006105c2d283ff0db200f4003823f00b200ec1128027187e32940c280c7023e08d401182d906ce53ac1fc8fd4804f34a401e800700b208940028681000616948db83ff1a3e10a406340239f5a1454097400b8006001434085a5236e0ffc004803d000e08fc02c803b0226067c02f800b044a00aa005c009000e01646198cb5037e0dbc2fb88091931000e01e8009000e0164013800b196a061c3a18005279200a42fb86810b4a008c08f93db0a22230c45480031cf63efc23295b9199d002e0138743007a00149e48029236e1f14011800700b20ffc0058cba804f1d0c01e8005279200a436c8009000e08fc02c8311015e009c64c80e105f20102013c743000a4f24013803d00520024003823f00b2047c036804300ae2c6a036c11f0012001c02c8c7500af08942f58fd4808700f408f8743000a4f2401386d9062202bc00380590076028c02184591d7a002402c874300ae24cc1b840438e8600249a096c112120dc402b8ebc808317ac77640298db20024003823f00b200ec6668e3f164e320465283110146047c0578eab004f00a40968027199d0016004803d000e08fc02c803b000a339466393d10bd601041ff80e70b4a010c9e493ff1872031c64f4043807a0024003823f000a331c9e88cd100b200ec67285eb0082039c3cc8743082e2c8412e90bd019e529c1398359036e01d46048153195901068178b21081a43a2002c009007a0014817804119862c6c0628c74808300148178009007a001c11f874300761e1c1b48041023e08ba020c00700b208947e5840d01950016004803d000e08fc02c874300761e1c1b48005199a38fc66b8ca5023e43dc6db8c80800b1f1401d803d0e861e1c1b48041000a002464c811f0e86002487b892f2039) (ReplayFast.packedGroup 6 0x6540cb8199001a004c2bc825b009e57148c8804b0eee006401683cd0085003600985770af2003c12d800d2b8a0122009c0090345003627f8165009a03b2004c25b23221c7c00f400380360052000c00904b60014006956b2262016400180130012000401380d523ba264407285890051009e009800300b2009c10f967d020d009e013801d00bd009e02c829101520a9a009c00d00a2037c013800d0006002402c80130482020401981b1006d004e01380090136096c00940339e8607ac7d54027801a0024429824b01be096c70f40138006016470f81b523560392001c00300260034004825b0c420d2c85890af1f7e14a40174013803a003a001c0330026009c0048059006a00bc02e80030b8e00de12d80e4806b014400640278012096c000c00d01c636a406f8027000100ce00691312ad626440048059001e5084019802b006a5a8c12d967d01ca01a401e4035801e0164015800d284200240a680ff00b900ce00783752836508401b800d2ad6002407180b5287208ec0be802b076e00d40a1808325ee00ca01bc00d00b2010405a9425001d00cea4180c2801b00240d18009001a00860198004801b01640108487001a0384afc810f0b3a009a010c0210012512c0d14021801e214c004825b08aa007402e400d84b6002600780452356011c05980371092214c02b807f143e08fc30480450042011c0068009015d00363908375039500260b9800909821abc00683fa808f00dc02b8037047e016442480e080431e3401b802100be3862010c789006e016452b805710920082022c03700b208fc02b8849221100de06e823f006e0ab402c4037806e003c26a8047099e506c0688044808f48540aa404580b201dc5438487242a053c01bc10f017d006e01b801b1e9e079c820404181e6052200ac01503bd00fe07a80ad004a27ca01cc41d012246ac05c4025839200fa00bd615002d008e1f5885300a5005640188f6802700748e7400f8062003c11f801301be003c08b8031004a091401c80152ad602ac227844902de00149c582971c4a004200ac025001e096c01180df0072004c9bb8117006259040cf8953008a031489880ab02de15ec06480590082011c8c88014808f1c7c395851924ba496498c965f08990106020804703f23e940e38ec2808f3cec0e38e9e8083457478d9159201e3e3405d9056802b155424d4013804a003c9bb80df0062590402280c5047e44c401c87b508ee187c33e802e801f003c0228031004a037c062805901f25d9c0318853020a09a2007c0450062009406f8059018a003c0b388531f09003e20e804501be00c402c804121d61694007800500260d8c7579765013e1b1c058936d06a2243c5a491a32b65004e06f8045008243ac99b825b0015003e00280df0082009400a80450062004c875800f0066547a009c0df008a010400990ea802b011401280df018a00c40cf804100b23e140b8911d21d616641228953008e0054883404780f201c412d850a8083037c06280450062009402c91ab020a010201dd1b30e1500de00d81e903fa3d1a012c047004a00dc02280570075011e022825b0077009406380df006201642d3906b2356214c0734025806203f401d8853018e037c01880450696009201dc02b01be045c96a92f70b3a037c0188059015605bc01380e4807305f4055403781be00c402c8103008a03141eb8853012602140f380df0062016411b8e892356214c1eb403383a20042018c00701bd0076918801d0066011a00ec037118e0014bde801d0062004201bc03724b200cc4f5800500c21b1c01d80652456016401c87d912324db459c4039806627ac002834304b22dc401c8b6e80cb00cc5ac40618066022a01cc0390021011e044808a806f00ac0198037118e48c43da8439000a27ac02380310039011e05e861300e900de01992310f560a2a018c00503664e2c018403380561ed421f8033000a06cc21c938b034600c601880cc80671ed421c843f24b24e2c02c8047006632246628c0501ae32a2019d38b0f6a10e4023843f24b2001401b803300b2001403980d70f9601b2023c02b0f6a10fc02c925908721074002814b010e0264033827900c2089cada847f1266011c05b803b00dd011e00286e9065221344528037008e132c3e58065031a027204cc0330009021e9c580738f96021a033c7b5087e016492c841d04f2018438292ce80c31ba447288e7114a1f6c06d8036808f17a4274403b8f96001201bc7cb00dd00ce3e58098805700440024023840a01ca00fc6210199006e0fd80ce800b327c0028ab3003e019c00d802319ca114c07740238202006a00fc0051566006c30280cb00361814915800a800b007c00d8605001632b40028cbb00265ba2002c01b0c0a002c03387b5000a4964646843d16c202dc37a85e922fd001600d80670c0a002c61c8005095e2d8200fc067003616f4302800b0f6a107400f8c39000a2d842218c09018e5a2200fc01b0c0a028c005401b803e019c0a3801f19ca00dc03383471976006c656801f19ca019c567803703aa00ac3c5802300760dd4a0d806100ba262c0c1869d176e33440198c7a8077289401b81d5003e3394015850f00ce2b3c00d83dd01d61ce42e48c0902661d4c0338bb706da4f3c0238cd9116a152c23f937900763342011c01f0046029a01dc6270d9a)) (q (ReplayFast.packedGroup 4 0xc00a80908007000402c88530006029400740098032007c00493770016016c00f800704b6002c0048a4b00265ef4abc80a1018201f401180048013051400f800b000e006c00b808f28624d2c004819d020a016c875401b800e004c005805b2af1005e003801f0026002c02c801b002e02340104017800e007c009800d002d006e8d58007003e004c00580592ba2006a011c09f0f7a3692010c0b90005005e0038059002e006c7fe8003015a0fac012401b812a43aa00bc00b000e01640479431033a024408580148017002c00d8007002655e400b8007003e002c00982dd0036523400680232882051402c80391ffa003e01280ac8017002c00d95af001d006e00d802a803f001c000401b800e006c007800107d603a200dc01f0036001c000801307d6015408b9424803f006c003801f000200341f581a32a3e025ca12401f800e004a00dc007001e006400083eb00f50066007801d0015004e0098000802b45240f481fb0075004e0cf800d800a0034009800901a500360108005001a002400982d10001004e004800700d500360068059028a004c0018487014a068c00984872a6e004c01f8013000a553cacf817f0ee205647f0400d8026003410b401380620004a8f81a280130024015400d832a003a004c009001a0514b3e400d801e) (q (ReplayFast.packedGroup 1 0x44c41a5800903b600740788621002200a400580fb0aaa0502005c019001a00a401785b30c0d000e00c81a3000e006412d8009002600040ad953700b2) (ReplayFast.packedGroup 0 0x37c00280070032000c00680012422096ca8880590026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33526 : (runProg 6 (evenMask 217) (s33526,get4 s33526 0) p33526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h102 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33526 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7124,(R u1 Z6 1)⟩,⟨Z731,(R (R Z4801 u78 78) u102 102),Z731,Z731⟩,⟨Z1505,(R (R Z5434 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2423,Z6234,Z2423,Z2423⟩⟩,⟨⟨(R u1 Z180 1),Z3596,Z7328,(R u1 Z180 1)⟩,⟨Z942,(R Z4917 u120 120),Z942,Z942⟩,⟨Z1770,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1770,Z1770⟩,⟨Z2706,(R Z6589 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z402 1),Z3839,Z7479,(R u1 Z402 1)⟩,⟨Z1102,Z5055,Z1102,Z1102⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5685 u102 102),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u117 Z2848 117),Z6818,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z595,(R (R Z4444 u32 32) u96 96),Z595,Z595⟩,⟨Z1299,Z5284,Z1299,Z1299⟩,⟨(R Z2292 u106 106),Z5816,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6973,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,Z7154,(R u65 Z28 65)⟩,⟨Z758,(R (R (R Z4832 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1565,Z5500,Z1565,Z1565⟩,⟨(R u104 Z2498 104),Z6306,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z243,Z3683,Z7360,Z243⟩,⟨(R u4 Z973 4),Z4978,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z6723,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z461,Z3882,Z7623,Z461⟩,⟨Z1135,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R Z5721 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6852,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4512 u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1367,(R (R Z5336 u90 90) u120 120),Z1367,Z1367⟩,⟨Z2346,(R Z5864 u120 120),Z2346,Z2346⟩,⟨(R Z3208 u128 128),Z7038,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,Z7193,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4858 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1596,(R Z5525 u102 102),Z1596,Z1596⟩,⟨Z2601,Z6386,Z2601,Z2601⟩⟩,⟨⟨Z321,Z3735,Z7411,Z321⟩,⟨(R u68 Z1012 68),(R Z4999 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5631 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2752 117),Z6749,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z526,(R (R Z4072 u32 32) u96 96),Z7703,Z526⟩,⟨Z1175,(R (R Z5209 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2196,(R (R Z5757 u106 106) u120 120),Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z6897,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z667,(R Z4658 u120 120),Z667,Z667⟩,⟨Z1397,(R (R Z5356 u90 90) u102 102),Z1397,Z1397⟩,⟨Z2363,Z6010,Z2363,Z2363⟩,⟨(R u64 Z3269 64),Z7066,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3569,Z7274,(R u68 Z161 68)⟩,⟨Z887,(R Z4887 u78 78),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5574,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u123 123),Z6498,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3787,Z7444,(R u68 Z361 68)⟩,⟨(R u117 Z1062 117),(R Z5025 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1977,Z1977⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z7763 u111 111),(R u4 Z557 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2244,(R (R Z5785 u106 106) u120 120),Z2244,Z2244⟩,⟨Z3060,Z6924,Z3060,Z3060⟩⟩,⟨⟨Z711,(R (R Z4752 u78 78) u90 90),Z711,Z711⟩,⟨Z1470,(R (R Z5399 u90 90) u120 120),Z1470,Z1470⟩,⟨Z2406,Z6126,Z2406,Z2406⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,Z7129,(R u1 Z14 1)⟩,⟨Z736,(R (R (R Z4813 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨Z1509,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1509,Z1509⟩,⟨(R u64 Z2457 64),Z6250,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3633,Z7339,(R u65 Z206 65)⟩,⟨Z950,Z4930,Z950,Z950⟩,⟨Z1790,(R (R Z5601 u32 32) u96 96),Z1790,Z1790⟩,⟨(R Z2715 u120 120),Z6614,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3861,(R Z7486 u111 111),(R u65 Z422 65)⟩,⟨Z1116,(R Z5081 u90 90),Z1116,Z1116⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z5704 u102 102) u120 120),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z2916 57),Z6825,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z609,(R (R (R Z4454 u32 32) u96 96) u120 120),Z609,Z609⟩,⟨Z1310,(R Z5303 u120 120),Z1310,Z1310⟩,⟨Z2299,Z5825,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6989 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7167 u111 111),(R u65 Z32 65)⟩,⟨Z773,(R (R (R Z4836 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1569,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z254,Z3710,Z7373,Z254⟩,⟨(R u4 Z982 4),(R (R Z4982 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R Z5618 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6732,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3886,Z7647,(R (R Z487 u78 78) u90 90)⟩,⟨Z1150,(R Z5131 u102 102),Z1150,Z1150⟩,⟨Z2149,Z5725,Z2149,Z2149⟩,⟨(R u121 Z2943 121),(R Z6860 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z655,(R Z4566 u106 106),Z655,Z655⟩,⟨Z1373,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1373,Z1373⟩,⟨Z2350,Z5903,Z2350,Z2350⟩,⟨(R u64 Z3217 64),Z7049,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3538,(R Z7199 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u1 Z814 1),(R (R Z4865 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u96 96),Z5540,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2608,Z6410,Z2608,Z2608⟩⟩,⟨⟨Z328,Z3741,Z7419,Z328⟩,⟨Z1018,Z5003,Z1018,Z1018⟩,⟨(R u53 Z1879 53),(R (R Z5635 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),(R Z6761 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z535,(R Z4127 u90 90),Z7723,Z535⟩,⟨Z1179,(R (R Z5222 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2210,(R Z5762 u106 106),Z2210,Z2210⟩,⟨(R u57 Z3000 57),Z6905,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z671,(R Z4718 u120 120),Z671,Z671⟩,⟨(R Z1419 u32 32),(R Z5371 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2367,(R Z6018 u111 111),Z2367,Z2367⟩,⟨(R u64 Z3276 64),Z7071,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,(R Z7290 u111 111),(R u68 Z165 68)⟩,⟨Z897,(R Z4891 u78 78),Z897,Z897⟩,⟨Z1715,Z5585,Z1715,Z1715⟩,⟨Z2667,Z6517,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z371 68),Z3801,(R Z7450 u111 111),(R u68 Z371 68)⟩,⟨(R u117 Z1069 117),(R Z5032 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u40 40),(R (R Z5651 u32 32) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2810 53),Z6788,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4290 u90 90),(R Z7812 u111 111),(R u4 Z564 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5254 u102 102) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2254,(R Z5792 u120 120),Z2254,Z2254⟩,⟨(R u64 Z3071 64),Z6935,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z715,(R Z4766 u78 78),Z715,Z715⟩,⟨Z1474,(R Z5410 u90 90),Z1474,Z1474⟩,⟨Z2410,Z6138,Z2410,Z2410⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,(R Z7134 u111 111),(R u65 Z20 65)⟩,⟨Z743,(R Z4824 u78 78),Z743,Z743⟩,⟨Z1519,(R Z5454 u106 106),Z1519,Z1519⟩,⟨(R u64 Z2464 64),Z6262,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3647,Z7344,(R u65 Z213 65)⟩,⟨Z958,(R (R Z4948 u90 90) u120 120),Z958,Z958⟩,⟨Z1799,(R (R Z5606 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6682,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3874,Z7510,(R u65 Z430 65)⟩,⟨Z1124,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z5709 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),Z6835,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z639,(R (R Z4462 u32 32) u96 96),Z639,Z639⟩,⟨Z1314,Z5312,Z1314,Z1314⟩,⟨Z2319,Z5842,Z2319,Z2319⟩,⟨(R u64 Z3171 64),Z6999,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7178,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z782 u32 32),(R (R (R Z4845 u78 78) u102 102) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1573,(R (R Z5513 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6338 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3719,(R Z7392 u111 111),(R (R Z280 u78 78) u102 102)⟩,⟨(R u4 Z989 4),(R (R Z4986 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z6737,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7656,Z493⟩,⟨Z1158,Z5169,Z1158,Z1158⟩,⟨Z2157,(R Z5734 u120 120),Z2157,Z2157⟩,⟨(R u57 Z2948 57),Z6879,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z659,Z4596,Z659,Z659⟩,⟨Z1381,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1381,Z1381⟩,⟨Z2354,Z5958,Z2354,Z2354⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7056,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3545,(R Z7245 u111 111),(R u4 Z147 4)⟩,⟨(R u65 Z849 65),(R Z4869 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1604 u96 96),(R Z5548 u106 106),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2623,Z6453,Z2623,Z2623⟩⟩,⟨⟨Z333,Z3760,Z7430,Z333⟩,⟨(R u53 Z1036 53),Z5010,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1913 117),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6768,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,Z4158,Z7743,Z543⟩,⟨Z1186,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1186,Z1186⟩,⟨Z2224,(R (R Z5770 u106 106) u120 120),Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z6910,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z677,(R Z4740 u78 78),Z677,Z677⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R (R Z5378 u90 90) u106 106) u120 120),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6062,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3323,Z7077,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3583,Z7297,(R u68 Z169 68)⟩,⟨(R Z915 u90 90),(R Z4897 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1726,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1726,Z1726⟩,⟨Z2674,Z6534,Z2674,Z2674⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3809,Z7456,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1087,(R Z5038 u120 120),Z1087,Z1087⟩,⟨(R u104 Z2009 104),(R (R Z5664 u102 102) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2820 53),Z6794,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7843 u111 111),(R u68 Z580 68)⟩,⟨(R u57 Z1244 57),Z5261,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2275,(R Z5798 u120 120),Z2275,Z2275⟩,⟨Z3094,Z6942,Z3094,Z3094⟩⟩,⟨⟨Z719,(R (R Z4785 u78 78) u90 90),Z719,Z719⟩,⟨Z1485,(R Z5416 u90 90),Z1485,Z1485⟩,⟨Z2414,Z6154,Z2414,Z2414⟩,⟨Z3378,Z7113,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7143,(R u65 Z24 65)⟩,⟨(R Z754 u111 111),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5490 u120 120),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R Z2476 u40 40),(R Z6284 u111 111),(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨Z225,Z3677,Z7355,Z225⟩,⟨Z967,(R Z4956 u106 106),Z967,Z967⟩,⟨Z1808,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z6713,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z446,Z3878,Z7567,Z446⟩,⟨Z1128,(R (R Z5119 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2121 121),(R Z5715 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6843,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z645,(R (R Z4467 u32 32) u96 96),Z645,Z645⟩,⟨Z1349,(R Z5324 u90 90),Z1349,Z1349⟩,⟨Z2330,(R Z5849 u120 120),Z2330,Z2330⟩,⟨Z3204,Z7020,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3503,Z7186,(R u68 (R u65 Z62 65) 68)⟩,⟨Z793,(R Z4850 u78 78),Z793,Z793⟩,⟨Z1592,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1592,Z1592⟩,⟨Z2581,Z6362,Z2581,Z2581⟩⟩,⟨⟨Z302,Z3727,Z7403,Z302⟩,⟨(R u68 Z1004 68),(R (R Z4990 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6743,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,(R (R Z4002 u78 78) u102 102),Z7683,Z517⟩,⟨Z1163,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1163,Z1163⟩,⟨Z2161,(R Z5749 u120 120),Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z6889,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,Z4620,Z663,Z663⟩,⟨(R Z1392 u123 123),(R (R (R Z5349 u32 32) u90 90) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2358,Z5981,Z2358,Z2358⟩,⟨(R (R Z3263 u111 111) u123 123),Z7060,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3550,(R Z7254 u111 111),(R u4 Z156 4)⟩,⟨Z864,(R (R Z4879 u78 78) u120 120),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6481 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z340 4),Z3778,Z7439,(R u4 Z340 4)⟩,⟨(R u117 Z1053 117),(R Z5019 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1942,Z1942⟩,⟨(R u117 Z2784 117),Z6775,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4202 u32 32) u96 96),Z7750,(R u4 Z548 4)⟩,⟨(R Z1207 u32 32),(R (R Z5239 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5778 u106 106),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3014 57),Z6915,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z707,(R (R Z4747 u78 78) u120 120),Z707,Z707⟩,⟨(R Z1445 u96 96),(R Z5389 u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2402,Z6110,Z2402,Z2402⟩,⟨Z3337,Z7083,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3591,(R Z7304 u111 111),(R u68 Z173 68)⟩,⟨Z935,(R Z4901 u78 78),Z935,Z935⟩,⟨(R Z1762 u106 106),(R (R (R Z5593 u32 32) u96 96) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z6557 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7464,(R u1 Z392 1)⟩,⟨Z1097,Z5049,Z1097,Z1097⟩,⟨Z2022,(R (R Z5671 u102 102) u106 106),Z2022,Z2022⟩,⟨(R u117 Z2844 117),(R Z6803 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1277 121),(R Z5275 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,Z5810,Z2287,Z2287⟩,⟨(R (R Z3101 u123 123) u128 128),Z6952,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z723,(R (R (R Z4795 u78 78) u90 90) u120 120),Z723,Z723⟩,⟨Z1497,Z5428,Z1497,Z1497⟩,⟨Z2418,Z6170,Z2418,Z2418⟩,⟨Z3386,Z7118,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7125 u111 111),(R u1 Z9 1)⟩,⟨Z732,(R (R Z4803 u78 78) u106 106),Z732,Z732⟩,⟨Z1506,(R (R Z5435 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2426,Z6238,Z2426,Z2426⟩⟩,⟨⟨(R u1 Z181 1),Z3609,(R Z7329 u111 111),(R u1 Z181 1)⟩,⟨Z944,Z4918,Z944,Z944⟩,⟨Z1782,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨Z2707,Z6594,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z415 65),Z3840,(R Z7480 u111 111),(R u65 Z415 65)⟩,⟨Z1104,Z5056,Z1104,Z1104⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5692 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u64 Z2874 64),Z6819,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z599,(R (R Z4446 u32 32) u96 96),Z599,Z599⟩,⟨Z1300,Z5291,Z1300,Z1300⟩,⟨Z2293,(R Z5819 u120 120),Z2293,Z2293⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6979 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,Z7163,(R u65 Z29 65)⟩,⟨Z760,(R (R (R Z4833 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨Z1566,(R Z5505 u120 120),Z1566,Z1566⟩,⟨(R (R Z2503 u111 111) u128 128),Z6310,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z248,Z3684,Z7366,Z248⟩,⟨(R u4 Z976 4),(R (R (R Z4979 u32 32) u96 96) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6726,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z462,Z3883,(R Z7640 u111 111),Z462⟩,⟨Z1137,(R (R Z5124 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2131 u106 106),Z5722,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),(R Z6853 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4520,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1368,(R Z5338 u90 90),Z1368,Z1368⟩,⟨(R Z2347 u111 111),(R Z5865 u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3209,Z7041,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,Z7195,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z809 u96 96),(R (R Z4860 u78 78) u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1597,(R Z5531 u102 102),Z1597,Z1597⟩,⟨Z2602,Z6394,Z2602,Z2602⟩⟩,⟨⟨Z322,Z3737,Z7412,Z322⟩,⟨(R u68 Z1013 68),(R Z5000 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5632 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2753,Z6754,Z2753,Z2753⟩⟩,⟨⟨Z529,(R Z4106 u120 120),Z7707,Z529⟩,⟨Z1176,(R Z5218 u120 120),Z1176,Z1176⟩,⟨Z2198,(R Z5758 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2973 121),(R Z6898 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z668,(R Z4660 u120 120),Z668,Z668⟩,⟨Z1398,(R (R Z5362 u90 90) u102 102),Z1398,Z1398⟩,⟨Z2364,Z6014,Z2364,Z2364⟩,⟨(R u64 Z3270 64),Z7068,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,Z7283,(R u68 Z162 68)⟩,⟨Z888,(R Z4888 u78 78),Z888,Z888⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R Z2663 u123 123),Z6502,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z365 68),Z3789,Z7445,(R u68 Z365 68)⟩,⟨(R u117 Z1064 117),Z5027,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1990,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1990,Z1990⟩,⟨(R u53 Z2807 53),Z6782,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4266 u90 90) u102 102),(R Z7773 u111 111),(R u4 Z560 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5244 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2245,(R Z5787 u106 106),Z2245,Z2245⟩,⟨Z3062,Z6928,Z3062,Z3062⟩⟩,⟨⟨Z712,(R Z4754 u78 78),Z712,Z712⟩,⟨Z1471,(R (R Z5404 u90 90) u120 120),Z1471,Z1471⟩,⟨Z2407,Z6129,Z2407,Z2407⟩,⟨Z3353,Z7097,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z7130,(R u1 Z15 1)⟩,⟨Z737,(R (R Z4814 u78 78) u102 102),Z737,Z737⟩,⟨Z1510,(R (R Z5440 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2458,Z6253,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z207 65),Z3642,(R Z7340 u111 111),(R u65 Z207 65)⟩,⟨Z952,Z4935,Z952,Z952⟩,⟨Z1791,(R (R Z5602 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2716,(R Z6618 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z424 65),Z3866,Z7501,(R u65 Z424 65)⟩,⟨Z1117,(R (R Z5089 u32 32) u96 96),Z1117,Z1117⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5706 u102 102),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u57 Z2917 57),(R Z6826 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z615,(R (R (R Z4455 u32 32) u96 96) u120 120),Z615,Z615⟩,⟨Z1311,(R Z5308 u120 120),Z1311,Z1311⟩,⟨Z2310,(R Z5834 u120 120),Z2310,Z2310⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6992,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7168,(R u65 Z33 65)⟩,⟨(R Z779 u32 32),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1570,(R (R Z5510 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6330,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3712,Z7379,(R Z275 u78 78)⟩,⟨(R u4 Z984 4),(R (R Z4983 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6733,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z3923 u32 32) u96 96),Z7648,(R (R Z490 u90 90) u106 106)⟩,⟨Z1151,(R Z5136 u102 102),Z1151,Z1151⟩,⟨Z2150,Z5729,Z2150,Z2150⟩,⟨(R u121 Z2944 121),Z6865,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,(R Z4587 u106 106),Z656,Z656⟩,⟨Z1375,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1375,Z1375⟩,⟨Z2351,Z5915,Z2351,Z2351⟩,⟨(R u64 Z3219 64),(R Z7050 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3540,Z7200,(R u68 (R u65 Z116 65) 68)⟩,⟨Z833,(R (R Z4866 u78 78) u106 106),Z833,Z833⟩,⟨(R Z1601 u96 96),Z5541,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2610,Z6414,Z2610,Z2610⟩⟩,⟨⟨Z329,Z3754,Z7423,Z329⟩,⟨Z1023,Z5004,Z1023,Z1023⟩,⟨(R u53 Z1885 53),(R (R Z5636 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z6764,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z538,(R (R Z4138 u32 32) u96 96),(R Z7727 u111 111),Z538⟩,⟨Z1180,(R Z5231 u120 120),Z1180,Z1180⟩,⟨Z2215,(R Z5765 u106 106),Z2215,Z2215⟩,⟨(R u57 Z3001 57),Z6906,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z672,(R Z4720 u120 120),Z672,Z672⟩,⟨(R Z1420 u32 32),(R Z5372 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2368,Z6022,Z2368,Z2368⟩,⟨(R u64 Z3278 64),Z7072,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,Z7294,(R u68 Z166 68)⟩,⟨(R Z911 u90 90),(R (R Z4894 u78 78) u120 120),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1718,Z5586,Z1718,Z1718⟩,⟨Z2668,Z6518,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z372 68),Z3803,Z7451,(R u68 Z372 68)⟩,⟨Z1076,Z5033,Z1076,Z1076⟩,⟨Z2003,(R (R Z5652 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u53 Z2817 53),Z6789,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4308 u90 90),Z7813,(R u4 Z566 4)⟩,⟨Z1235,(R Z5257 u102 102),Z1235,Z1235⟩,⟨Z2267,Z5793,Z2267,Z2267⟩,⟨Z3072,Z6936,Z3072,Z3072⟩⟩,⟨⟨Z716,(R (R (R Z4771 u32 32) u78 78) u96 96),Z716,Z716⟩,⟨Z1476,(R Z5411 u90 90),Z1476,Z1476⟩,⟨Z2411,Z6149,Z2411,Z2411⟩,⟨Z3373,Z7108,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7135,(R u65 Z21 65)⟩,⟨Z745,(R Z4825 u78 78),Z745,Z745⟩,⟨Z1520,(R Z5471 u106 106),Z1520,Z1520⟩,⟨(R u64 Z2466 64),Z6274,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3671,Z7349,(R u65 Z214 65)⟩,⟨Z961,(R Z4950 u90 90),Z961,Z961⟩,⟨Z1802,(R (R Z5607 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z6689 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,Z7520,(R u65 Z431 65)⟩,⟨Z1125,(R (R Z5116 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u57 Z2091 57),(R Z5712 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),(R Z6836 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z640,(R (R Z4464 u32 32) u96 96),Z640,Z640⟩,⟨Z1341,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2320,(R Z5843 u120 120),Z2320,Z2320⟩,⟨Z3183,(R Z7006 u111 111),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,Z7179,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z783 u32 32),(R (R Z4846 u78 78) u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1576 u32 32),(R (R Z5514 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2560,Z6342,Z2560,Z2560⟩⟩,⟨⟨Z281,Z3721,Z7393,Z281⟩,⟨(R u4 Z990 4),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z512,(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7657 u111 111),Z512⟩,⟨Z1160,(R Z5183 u120 120),Z1160,Z1160⟩,⟨Z2158,Z5736,Z2158,Z2158⟩,⟨(R u57 Z2949 57),Z6884,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z660,(R Z4606 u120 120),Z660,Z660⟩,⟨(R Z1389 u123 123),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2355,Z5966,Z2355,Z2355⟩,⟨(R (R Z3259 u123 123) u128 128),Z7057,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3546,Z7250,(R u4 Z151 4)⟩,⟨(R u65 Z851 65),(R (R Z4872 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5549 u106 106),Z1659,Z1659⟩,⟨Z2634,Z6454,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3763,(R Z7431 u111 111),Z334⟩,⟨(R u53 Z1038 53),(R Z5012 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6769,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z544,Z4162,Z7744,Z544⟩,⟨Z1195,(R (R Z5236 u32 32) u96 96),Z1195,Z1195⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5772 u106 106),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3011 57),Z6912,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z678,(R Z4742 u78 78),Z678,Z678⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5379 u90 90) u106 106),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6070,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3331,Z7078,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3585,Z7298,(R u68 Z170 68)⟩,⟨(R Z916 u90 90),(R (R Z4898 u78 78) u120 120),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1729,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1729,Z1729⟩,⟨Z2677,Z6538,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3823,Z7457,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1088,Z5041,Z1088,Z1088⟩,⟨(R u104 Z2010 104),(R (R (R Z5668 u102 102) u106 106) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2821 53),Z6796,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4422 u32 32) u96 96) u102 102),Z7844,(R u68 Z581 68)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2276,Z5800,Z2276,Z2276⟩,⟨Z3098,(R Z6943 u111 111),Z3098,Z3098⟩⟩,⟨⟨Z720,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z720,Z720⟩,⟨Z1487,(R Z5417 u90 90),Z1487,Z1487⟩,⟨Z2415,(R Z6157 u111 111),Z2415,Z2415⟩,⟨Z3382,Z7114,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7148,(R u65 Z25 65)⟩,⟨(R Z755 u111 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5494,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u104 Z2491 104),Z6286,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z228,Z3679,Z7357,Z228⟩,⟨Z968,(R (R Z4966 u32 32) u96 96),Z968,Z968⟩,⟨Z1813,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2726 53),Z6716,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z452,Z3879,Z7576,Z452⟩,⟨Z1129,(R (R Z5120 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z5716 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6844,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4468 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨(R Z2342 u111 111),Z5856,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3205 u128 128),(R Z7028 u111 111),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3505,Z7190,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4851 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1593,(R (R Z5518 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2582,Z6366,Z2582,Z2582⟩⟩,⟨⟨Z303,Z3729,Z7407,Z303⟩,⟨(R u68 Z1006 68),(R Z4991 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2748 117),Z6744,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z518,(R (R Z4010 u78 78) u106 106),Z7689,Z518⟩,⟨Z1169,(R Z5205 u90 90),Z1169,Z1169⟩,⟨Z2162,Z5751,Z2162,Z2162⟩,⟨(R u57 Z2953 57),Z6891,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4650,Z664,Z664⟩,⟨(R Z1393 u123 123),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2359,Z5990,Z2359,Z2359⟩,⟨(R u64 Z3265 64),Z7063,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3563,Z7261,(R u4 Z157 4)⟩,⟨Z873,(R Z4880 u78 78),Z873,Z873⟩,⟨(R u65 Z1692 65),Z5565,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6486,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3780,Z7440,(R u4 Z345 4)⟩,⟨(R u117 Z1056 117),(R Z5020 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1945 u40 40),(R (R Z5644 u32 32) u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2786 117),(R Z6776 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4203 u32 32) u96 96),(R Z7751 u111 111),(R u4 Z551 4)⟩,⟨(R Z1208 u32 32),(R (R Z5240 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5781 u106 106),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),Z6917,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z708,(R Z4748 u78 78),Z708,Z708⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5393 u90 90) u120 120),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2403,Z6114,Z2403,Z2403⟩,⟨Z3339,Z7086,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3593,Z7305,(R u68 Z174 68)⟩,⟨Z938,(R Z4902 u78 78),Z938,Z938⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2694,Z6562,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R Z7465 u111 111),(R u1 Z395 1)⟩,⟨Z1098,(R Z5052 u120 120),Z1098,Z1098⟩,⟨(R Z2029 u111 111),(R (R Z5676 u102 102) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2845 117),Z6806,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4438 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1279 121),(R Z5276 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u106 106),(R Z5812 u120 120),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3102 u123 123),Z6961,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z724,(R (R Z4797 u78 78) u90 90),Z724,Z724⟩,⟨Z1498,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1498,Z1498⟩,⟨Z2419,Z6186,Z2419,Z2419⟩,⟨Z3388,Z7119,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7126,(R u1 Z12 1)⟩,⟨Z733,(R Z4804 u78 78),Z733,Z733⟩,⟨Z1507,(R (R Z5436 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2454,Z6242,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z186 1),Z3613,Z7332,(R u1 Z186 1)⟩,⟨Z947,(R (R Z4924 u32 32) u96 96),Z947,Z947⟩,⟨Z1787,(R (R Z5599 u32 32) u96 96),Z1787,Z1787⟩,⟨(R Z2713 u120 120),Z6602,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3841,(R Z7483 u111 111),(R u65 Z418 65)⟩,⟨Z1113,(R (R Z5060 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z5697 u102 102),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u64 Z2877 64),Z6820,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z602,(R (R Z4450 u32 32) u96 96),Z602,Z602⟩,⟨Z1302,(R Z5294 u120 120),Z1302,Z1302⟩,⟨(R Z2294 u106 106),Z5821,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6982,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R Z7164 u111 111),(R u65 Z30 65)⟩,⟨Z762,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z762,Z762⟩,⟨Z1567,Z5507,Z1567,Z1567⟩,⟨Z2507,Z6314,Z2507,Z2507⟩⟩,⟨⟨Z249,Z3686,(R Z7367 u111 111),Z249⟩,⟨(R u4 Z978 4),(R (R Z4980 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6727,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z3884,Z7641,Z464⟩,⟨Z1143,(R (R Z5125 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2140,Z5723,Z2140,Z2140⟩,⟨(R u121 Z2940 121),Z6854,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨Z1370,(R Z5339 u90 90),Z1370,Z1370⟩,⟨Z2348,Z5867,Z2348,Z2348⟩,⟨Z3211,Z7043,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3533,Z7197,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4861 u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1598,(R Z5532 u106 106),Z1598,Z1598⟩,⟨Z2606,Z6402,Z2606,Z2606⟩⟩,⟨⟨Z323,Z3738,Z7413,Z323⟩,⟨(R u68 Z1015 68),(R Z5001 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R Z5633 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6755,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z531,(R Z4108 u120 120),Z7708,Z531⟩,⟨Z1177,Z5219,Z1177,Z1177⟩,⟨Z2204,(R Z5760 u106 106),Z2204,Z2204⟩,⟨(R u121 Z2974 121),Z6901,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4683,Z669,Z669⟩,⟨(R Z1415 u32 32),(R Z5364 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2365,Z6016,Z2365,Z2365⟩,⟨(R u64 Z3272 64),Z7069,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3572,(R Z7284 u111 111),(R u68 Z163 68)⟩,⟨Z890,(R Z4889 u78 78),Z890,Z890⟩,⟨Z1712,(R Z5582 u120 120),Z1712,Z1712⟩,⟨(R Z2665 u123 123),Z6513,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z366 68),Z3791,Z7448,(R u68 Z366 68)⟩,⟨(R u117 Z1065 117),Z5028,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1995,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6783,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4274 u90 90) u106 106),(R Z7800 u111 111),(R u4 Z561 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5245 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2246,(R Z5788 u106 106),Z2246,Z2246⟩,⟨(R u64 Z3069 64),(R Z6929 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z713,(R (R (R Z4755 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1472,(R Z5405 u90 90),Z1472,Z1472⟩,⟨Z2408,Z6130,Z2408,Z2408⟩,⟨Z3355,Z7103,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,Z7132,(R u1 Z17 1)⟩,⟨Z739,(R (R Z4816 u78 78) u106 106),Z739,Z739⟩,⟨Z1517,(R (R Z5441 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u64 Z2460 64),Z6254,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3644,Z7341,(R u65 Z208 65)⟩,⟨Z954,Z4936,Z954,Z954⟩,⟨Z1796,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1796,Z1796⟩,⟨(R Z2717 u120 120),Z6622,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,Z7504,(R u65 Z427 65)⟩,⟨Z1119,(R (R Z5102 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2083,(R Z5707 u102 102),Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6829,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z637,(R (R (R Z4456 u32 32) u96 96) u120 120),Z637,Z637⟩,⟨Z1312,(R Z5309 u120 120),Z1312,Z1312⟩,⟨Z2316,Z5836,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6997,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z7173,(R u65 Z34 65)⟩,⟨Z780,(R (R (R Z4839 u78 78) u102 102) u106 106),Z780,Z780⟩,⟨Z1571,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6334,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3713,Z7388,(R (R Z276 u78 78) u102 102)⟩,⟨(R u4 Z986 4),(R (R Z4984 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6735,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z3978 u78 78),(R Z7649 u111 111),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1154,(R Z5144 u120 120),Z1154,Z1154⟩,⟨Z2151,Z5730,Z2151,Z2151⟩,⟨(R (R u121 Z2945 121) u123 123),Z6874,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z657,(R Z4588 u106 106),Z657,Z657⟩,⟨Z1378,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1378,Z1378⟩,⟨Z2352,Z5923,Z2352,Z2352⟩,⟨(R u64 Z3221 64),Z7053,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3542,Z7228,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z840 65),(R (R Z4867 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1602 u96 96),(R Z5542 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2611,Z6418,Z2611,Z2611⟩⟩,⟨⟨Z330,Z3756,Z7424,Z330⟩,⟨(R u53 Z1027 53),Z5005,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R (R Z5637 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6766,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z540,(R Z4142 u102 102),Z7737,Z540⟩,⟨Z1181,Z5232,Z1181,Z1181⟩,⟨Z2217,(R Z5766 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3002 57),Z6907,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z675,Z4728,Z675,Z675⟩,⟨Z1429,(R (R Z5374 u90 90) u106 106),Z1429,Z1429⟩,⟨Z2377,Z6038,Z2377,Z2377⟩,⟨(R u64 Z3281 64),Z7073,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3581,Z7295,(R u68 Z167 68)⟩,⟨Z913,(R Z4895 u78 78),Z913,Z913⟩,⟨Z1723,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1723,Z1723⟩,⟨Z2669,Z6519,Z2669,Z2669⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3805,Z7453,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1079,Z5034,Z1079,Z1079⟩,⟨(R u104 Z2004 104),(R Z5655 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2818 53),(R Z6790 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4370 u32 32) u96 96),(R Z7815 u111 111),(R u68 Z574 68)⟩,⟨(R u57 Z1239 57),(R Z5258 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2273,Z5794,Z2273,Z2273⟩,⟨Z3092,Z6937,Z3092,Z3092⟩⟩,⟨⟨Z717,(R (R Z4780 u78 78) u120 120),Z717,Z717⟩,⟨Z1479,(R (R Z5413 u90 90) u120 120),Z1479,Z1479⟩,⟨Z2412,Z6150,Z2412,Z2412⟩,⟨Z3375,Z7109,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7141,(R u65 Z22 65)⟩,⟨Z748,(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),Z748,Z748⟩,⟨Z1535,Z5476,Z1535,Z1535⟩,⟨(R u64 Z2470 64),Z6278,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3674,(R Z7350 u111 111),(R u65 Z218 65)⟩,⟨Z964,(R Z4951 u90 90),Z964,Z964⟩,⟨Z1803,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1803,Z1803⟩,⟨(R u53 Z2723 53),(R Z6690 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z436,Z3876,Z7537,Z436⟩,⟨Z1126,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1126,Z1126⟩,⟨(R u57 Z2093 57),(R (R Z5713 u106 106) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2926 57),Z6839,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z641,(R (R Z4465 u32 32) u96 96),Z641,Z641⟩,⟨Z1346,(R Z5318 u90 90),Z1346,Z1346⟩,⟨Z2321,Z5845,Z2321,Z2321⟩,⟨Z3202,Z7009,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,Z7184,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z784 u32 32),(R (R Z4847 u78 78) u102 102),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1590,(R (R Z5515 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2573,Z6350,Z2573,Z2573⟩⟩,⟨⟨Z289,Z3722,(R Z7395 u111 111),Z289⟩,⟨(R u68 Z999 68),(R (R Z4988 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5625 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2744 117),Z6739,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z514,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7663,Z514⟩,⟨Z1161,(R Z5189 u120 120),Z1161,Z1161⟩,⟨Z2159,Z5737,Z2159,Z2159⟩,⟨(R u57 Z2950 57),Z6885,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z661,(R Z4608 u120 120),Z661,Z661⟩,⟨(R Z1390 u123 123),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2356,Z5970,Z2356,Z2356⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7058,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3547,Z7252,(R u4 Z152 4)⟩,⟨(R u65 Z854 65),(R Z4875 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5550 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6462,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3775,Z7434,(R u4 Z335 4)⟩,⟨(R u53 Z1041 53),(R (R Z5017 u106 106) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6770,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z545,Z4166,(R Z7745 u111 111),Z545⟩,⟨Z1198,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1198,Z1198⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z5773 u106 106),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),Z6913,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z705,(R Z4743 u78 78),Z705,Z705⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5381 u90 90) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6105,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3333,(R Z7079 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3586,Z7302,(R u68 Z171 68)⟩,⟨Z917,(R (R Z4899 u78 78) u120 120),Z917,Z917⟩,⟨Z1735,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1735,Z1735⟩,⟨Z2678,Z6542,Z2678,Z2678⟩⟩,⟨⟨Z387,Z3827,(R Z7458 u111 111),Z387⟩,⟨Z1093,Z5044,Z1093,Z1093⟩,⟨(R u104 Z2013 104),(R (R Z5669 u102 102) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2822 53),Z6797,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1274 121),Z5267,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,Z5801,Z2278,Z2278⟩,⟨(R (R Z3099 u123 123) u128 128),Z6944,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z721,(R (R Z4793 u78 78) u90 90),Z721,Z721⟩,⟨Z1495,(R (R Z5418 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2416,(R Z6158 u111 111),Z2416,Z2416⟩,⟨Z3384,(R Z7115 u111 111),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7149 u111 111),(R u65 Z26 65)⟩,⟨(R Z756 u111 111),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨Z2493,Z6294,Z2493,Z2493⟩⟩,⟨⟨Z237,Z3680,Z7358,Z237⟩,⟨Z969,(R Z4969 u106 106),Z969,Z969⟩,⟨Z1814,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z6719,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z453,Z3880,Z7586,Z453⟩,⟨Z1131,(R (R Z5121 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u121 Z2125 121),Z5717,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R Z6845 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4474 u102 102) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1363,(R Z5326 u90 90),Z1363,Z1363⟩,⟨(R Z2344 u111 111),(R Z5859 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3206 u128 128),(R Z7031 u111 111),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3527,Z7191,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z806 u78 78),(R (R Z4855 u78 78) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1594,(R (R Z5519 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2585,Z6370,Z2585,Z2585⟩⟩,⟨⟨Z304,Z3732,(R Z7408 u111 111),Z304⟩,⟨(R u68 Z1008 68),(R (R Z4992 u102 102) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R Z5629 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z6745 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z523,(R Z4022 u78 78),Z7693,Z523⟩,⟨Z1172,(R Z5206 u90 90),Z1172,Z1172⟩,⟨Z2189,(R Z5753 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2954 57),Z6893,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z665,Z4652,Z665,Z665⟩,⟨Z1394,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1394,Z1394⟩,⟨Z2360,Z5994,Z2360,Z2360⟩,⟨(R u64 Z3266 64),Z7064,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3566,(R Z7262 u111 111),(R u4 Z158 4)⟩,⟨Z882,(R Z4881 u78 78),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5568 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6493,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z346 4),Z3782,(R Z7441 u111 111),(R u4 Z346 4)⟩,⟨(R u117 Z1058 117),Z5021,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1948 u40 40),(R (R Z5645 u32 32) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2788 117),Z6777,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4226,Z7759,(R u4 Z554 4)⟩,⟨Z1209,(R (R Z5241 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2242,(R Z5782 u106 106),Z2242,Z2242⟩,⟨Z3052,Z6922,Z3052,Z3052⟩⟩,⟨⟨Z709,(R Z4749 u78 78),Z709,Z709⟩,⟨Z1447,(R Z5394 u90 90),Z1447,Z1447⟩,⟨Z2404,Z6121,Z2404,Z2404⟩,⟨Z3341,Z7087,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z175,Z3594,Z7316,Z175⟩,⟨Z940,(R Z4903 u78 78),Z940,Z940⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5595 u32 32) u96 96) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2700,Z6570,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z396 1),Z3835,Z7466,(R u1 Z396 1)⟩,⟨Z1100,(R Z5053 u120 120),Z1100,Z1100⟩,⟨(R u104 Z2061 104),(R (R Z5683 u102 102) u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2846 117),Z6808,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4440 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 Z1280 121),(R Z5281 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),(R Z5813 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3103 u123 123) u128 128),Z6964,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z725,(R (R Z4798 u78 78) u90 90),Z725,Z725⟩,⟨Z1499,(R (R Z5432 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2420,Z6194,Z2420,Z2420⟩,⟨Z3412,Z7120,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3422,Z7128,(R u1 Z13 1)⟩,⟨Z734,(R (R Z4809 u78 78) u120 120),Z734,Z734⟩,⟨Z1508,(R (R Z5438 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2455,Z6246,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z202 65),Z3620,Z7333,(R u65 Z202 65)⟩,⟨Z948,Z4926,Z948,Z948⟩,⟨Z1789,(R (R Z5600 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2714 u120 120),Z6610,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3854,Z7484,(R u65 Z421 65)⟩,⟨Z1114,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z5698 u102 102) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R Z2882 u40 40),Z6821,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z603,(R (R (R Z4453 u32 32) u96 96) u120 120),Z603,Z603⟩,⟨Z1305,Z5296,Z1305,Z1305⟩,⟨Z2295,Z5822,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6985,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3486,Z7165,(R u65 Z31 65)⟩,⟨Z771,(R (R (R Z4835 u32 32) u78 78) u96 96),Z771,Z771⟩,⟨Z1568,Z5508,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6316,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z251,Z3707,Z7368,Z251⟩,⟨(R u4 Z980 4),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R (R Z5617 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z6728 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z466,Z3885,Z7643,Z466⟩,⟨Z1146,(R (R Z5126 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2147,Z5724,Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z6859,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,(R Z4562 u106 106),Z654,Z654⟩,⟨Z1372,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u102 102),Z1372,Z1372⟩,⟨Z2349,(R Z5871 u120 120),Z2349,Z2349⟩,⟨(R u64 Z3216 64),Z7048,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3534,Z7198,(R u4 (R u1 Z92 1) 4)⟩,⟨Z811,(R (R Z4863 u78 78) u106 106),Z811,Z811⟩,⟨Z1599,(R Z5538 u120 120),Z1599,Z1599⟩,⟨Z2607,Z6406,Z2607,Z2607⟩⟩,⟨⟨Z327,Z3739,Z7414,Z327⟩,⟨(R u68 Z1016 68),(R Z5002 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6760,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z532,(R Z4126 u90 90),Z7710,Z532⟩,⟨Z1178,Z5220,Z1178,Z1178⟩,⟨Z2207,(R Z5761 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z670,Z4704,Z670,Z670⟩,⟨Z1418,(R (R Z5369 u90 90) u120 120),Z1418,Z1418⟩,⟨Z2366,(R Z6017 u111 111),Z2366,Z2366⟩,⟨(R u64 Z3275 64),Z7070,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,(R Z7287 u111 111),(R u68 Z164 68)⟩,⟨Z891,(R (R Z4890 u78 78) u120 120),Z891,Z891⟩,⟨Z1713,(R Z5583 u120 120),Z1713,Z1713⟩,⟨Z2666,Z6514,Z2666,Z2666⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3792,Z7449,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u117 Z1067 117),Z5029,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u40 40),(R (R Z5650 u32 32) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2809 53),Z6784,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4286 u90 90),Z7810,(R u4 Z563 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5246 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2248,Z5789,Z2248,Z2248⟩,⟨(R u64 Z3070 64),Z6934,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z714,(R (R Z4764 u78 78) u120 120),Z714,Z714⟩,⟨Z1473,(R Z5407 u90 90),Z1473,Z1473⟩,⟨Z2409,Z6134,Z2409,Z2409⟩,⟨Z3357,(R Z7104 u111 111),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7133,(R u1 Z18 1)⟩,⟨Z742,(R (R Z4822 u78 78) u120 120),Z742,Z742⟩,⟨Z1518,(R (R Z5442 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2461,Z6258,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z212 65),Z3645,Z7343,(R u65 Z212 65)⟩,⟨Z956,(R (R (R Z4939 u32 32) u90 90) u96 96),Z956,Z956⟩,⟨Z1797,(R (R Z5605 u32 32) u96 96),Z1797,Z1797⟩,⟨(R Z2718 u120 120),(R Z6642 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3873,Z7508,(R u65 Z428 65)⟩,⟨Z1123,Z5114,Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z5708 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),Z6830,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z638,(R (R Z4458 u32 32) u96 96),Z638,Z638⟩,⟨Z1313,Z5311,Z1313,Z1313⟩,⟨Z2318,Z5837,Z2318,Z2318⟩,⟨Z3158,(R Z6998 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z7176,Z35⟩,⟨(R Z781 u32 32),(R (R Z4841 u78 78) u102 102),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1572,(R (R Z5512 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6336,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3715,(R Z7389 u111 111),(R (R Z279 u78 78) u102 102)⟩,⟨(R u4 Z987 4),(R (R Z4985 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6736,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z3986 u78 78) u90 90),Z7655,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1155,Z5164,Z1155,Z1155⟩,⟨Z2154,Z5731,Z2154,Z2154⟩,⟨Z2946,(R Z6878 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z658,Z4592,Z658,Z658⟩,⟨Z1379,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1379,Z1379⟩,⟨Z2353,Z5957,Z2353,Z2353⟩,⟨Z3237,Z7055,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3543,(R Z7235 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z845 65),(R Z4868 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),(R (R Z5547 u106 106) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩⟩,⟨⟨Z332,Z3757,Z7425,Z332⟩,⟨(R u53 Z1032 53),(R Z5008 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z6767,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,(R Z4150 u106 106),(R Z7738 u111 111),Z541⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨Z2219,(R Z5767 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3003 57),Z6908,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z676,(R (R (R Z4738 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨Z1430,(R (R Z5376 u90 90) u106 106),Z1430,Z1430⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6050,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3582,Z7296,(R u68 Z168 68)⟩,⟨(R Z914 u90 90),(R Z4896 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1724,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1724,Z1724⟩,⟨Z2671,Z6526,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z377 68),Z3806,Z7454,(R u68 Z377 68)⟩,⟨Z1082,Z5035,Z1082,Z1082⟩,⟨(R u104 Z2007 104),(R (R Z5659 u102 102) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2819 53),Z6791,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4416,Z7823,(R u68 Z577 68)⟩,⟨(R u57 Z1242 57),Z5259,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,Z5795,Z2274,Z2274⟩,⟨Z3093,Z6941,Z3093,Z3093⟩⟩,⟨⟨Z718,(R Z4782 u78 78),Z718,Z718⟩,⟨Z1481,(R (R Z5414 u90 90) u120 120),Z1481,Z1481⟩,⟨Z2413,Z6153,Z2413,Z2413⟩,⟨Z3376,Z7110,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R Z7142 u111 111),(R u65 Z23 65)⟩,⟨(R Z753 u111 111),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5480,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2473 64),Z6280,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3675,Z7353,(R u65 Z219 65)⟩,⟨Z966,(R (R Z4953 u32 32) u96 96),Z966,Z966⟩,⟨Z1805,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z6694,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3877,Z7542,Z440⟩,⟨Z1127,(R (R Z5118 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R Z5714 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6840,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z644,(R (R Z4466 u32 32) u96 96),Z644,Z644⟩,⟨Z1347,(R (R Z5323 u90 90) u120 120),Z1347,Z1347⟩,⟨Z2328,(R Z5848 u120 120),Z2328,Z2328⟩,⟨Z3203,Z7017,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,(R Z7185 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z791,(R (R Z4848 u78 78) u102 102),Z791,Z791⟩,⟨Z1591,(R (R Z5516 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2576,Z6358,Z2576,Z2576⟩⟩,⟨⟨Z301,Z3725,Z7402,Z301⟩,⟨(R u68 Z1002 68),(R (R Z4989 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6740,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z515,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7664 u111 111),Z515⟩,⟨Z1162,Z5191,Z1162,Z1162⟩,⟨Z2160,Z5746,Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z6886,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z662,Z4616,Z662,Z662⟩,⟨(R Z1391 u123 123),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2357,Z5978,Z2357,Z2357⟩,⟨(R (R Z3261 u111 111) u128 128),Z7059,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3548,Z7253,(R u4 Z154 4)⟩,⟨Z859,(R Z4876 u78 78),Z859,Z859⟩,⟨(R u1 Z1674 1),(R Z5555 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2639,Z6478,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3776,Z7435,(R u4 Z339 4)⟩,⟨(R u53 Z1043 53),(R Z5018 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1919 u102 102),(R (R Z5642 u32 32) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2763 53),Z6774,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,Z4182,Z7749,Z546⟩,⟨(R Z1203 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2239 u123 123),(R Z5776 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3013 57),(R Z6914 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z706,(R Z4746 u78 78),Z706,Z706⟩,⟨(R Z1444 u90 90),(R (R Z5386 u90 90) u120 120),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6106,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3335,Z7080,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3589,Z7303,(R u68 Z172 68)⟩,⟨Z930,(R (R Z4900 u78 78) u120 120),Z930,Z930⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5592 u32 32) u96 96) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2679,Z6554,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),Z3829,Z7459,(R u1 Z389 1)⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨Z2016,(R (R Z5670 u102 102) u106 106),Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6802,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1276 121),(R Z5268 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R Z5807 u120 120),Z2285,Z2285⟩,⟨(R (R Z3100 u123 123) u128 128),Z6951,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4794 u78 78) u90 90),Z722,Z722⟩,⟨Z1496,(R Z5427 u120 120),Z1496,Z1496⟩,⟨Z2417,Z6162,Z2417,Z2417⟩,⟨Z3385,Z7116,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,Z7150,(R u65 Z27 65)⟩,⟨(R Z757 u111 111),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1564,(R Z5499 u120 120),Z1564,Z1564⟩,⟨(R u104 Z2495 104),Z6298,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z242,Z3682,(R Z7359 u111 111),Z242⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨Z1815,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z6721,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z459,Z3881,Z7593,Z459⟩,⟨Z1134,(R (R Z5122 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z5718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6846,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4490 u102 102),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1364,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1364,Z1364⟩,⟨(R Z2345 u111 111),Z5861,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3207 u128 128),(R Z7034 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3528,Z7192,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4857 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1595,(R (R Z5520 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2600,Z6382,Z2600,Z2600⟩⟩,⟨⟨Z316,Z3733,Z7409,Z316⟩,⟨(R u68 Z1010 68),(R (R Z4998 u102 102) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6746,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z525,(R Z4026 u78 78),Z7701,Z525⟩,⟨Z1173,(R Z5207 u90 90),Z1173,Z1173⟩,⟨Z2194,(R Z5755 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z6896,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z666,Z4656,Z666,Z666⟩,⟨Z1396,(R (R (R Z5353 u90 90) u102 102) u106 106),Z1396,Z1396⟩,⟨Z2361,Z5998,Z2361,Z2361⟩,⟨(R u64 Z3267 64),(R Z7065 u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3568,(R Z7269 u111 111),(R u68 Z160 68)⟩,⟨Z885,(R Z4882 u78 78),Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5573 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u123 123),Z6494,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z351 4),Z3786,Z7442,(R u4 Z351 4)⟩,⟨(R u117 Z1059 117),Z5022,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R (R Z5646 u32 32) u96 96),Z1949,Z1949⟩,⟨(R (R Z2805 u102 102) u120 120),Z6780,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z7760 u111 111),(R u4 Z555 4)⟩,⟨Z1211,(R (R Z5242 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2243,(R (R Z5784 u106 106) u120 120),Z2243,Z2243⟩,⟨(R u64 Z3058 64),Z6923,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z710,(R Z4750 u78 78),Z710,Z710⟩,⟨Z1469,(R Z5396 u90 90),Z1469,Z1469⟩,⟨Z2405,Z6125,Z2405,Z2405⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3595,Z7322,(R u1 Z176 1)⟩,⟨Z941,(R (R Z4908 u32 32) u96 96),Z941,Z941⟩,⟨Z1765,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1765,Z1765⟩,⟨Z2701,Z6586,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z398 1),Z3837,Z7470,(R u1 Z398 1)⟩,⟨Z1101,Z5054,Z1101,Z1101⟩,⟨(R u104 Z2065 104),(R Z5684 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2847 117),Z6814,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4442 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1282 u90 90),Z5282,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2291 u106 106),Z5815,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6968 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z729,(R (R (R Z4800 u32 32) u78 78) u96 96),Z729,Z729⟩,⟨Z1500,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨Z2421,Z6202,Z2421,Z2421⟩,⟨Z3413,Z7123,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33526 ok33526)
