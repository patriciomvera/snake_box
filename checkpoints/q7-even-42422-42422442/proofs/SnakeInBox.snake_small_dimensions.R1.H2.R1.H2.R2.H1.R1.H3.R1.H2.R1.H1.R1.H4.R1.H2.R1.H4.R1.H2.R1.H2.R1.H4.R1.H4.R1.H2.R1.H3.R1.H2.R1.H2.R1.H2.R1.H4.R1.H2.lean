import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 9002857862773317533710) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1144021520219095098) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 112155286749212) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 7822347338732888768584) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 900799099506311300) (lf 3391829) (lf 846766900637040676) (lf 900799099506311300)) (node (lf 130303739125901) (lf 774698303698042896) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 1144001175226859550) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 1044957720103157796) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 8707628904894762926116) (lf 9346855575561)) (node (lf 62125695688745) (lf 95660598853656) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 1144026463994478632) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 882793497022201864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 107213926793256) (lf 8560136020396645777450) (lf 10330573011789929414664)) (node (lf 7010609527555859234970) (lf 1144016568389681176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288969) (lf 9371846805035894243374) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 1071944681640542220) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1062937482922655764) (lf 1597579)) (node (lf 57727649128457) (lf 1008922877850550356) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 1080973869248479260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 8265096221399022469198) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3408225) (lf 1098969579281874982) (lf 13624500363)) (node (lf 26941189349415) (lf 7822194185559232315408) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 8855364983772758523934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 950363987596787772) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 102265520603160) (lf 8707709969688055742500) (lf 97316511015053)) (node (lf 11879686289) (lf 918821190502694936) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 8264925065921484406828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584194665) (lf 8560036922513145774088) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478020865789331144716) (lf 837764099630121004) (lf 8560136023695180660784) (lf 10478020865789331144716)) (node (lf 12685107373) (lf 1144030862041055256) (lf 12685107373) (lf 12685107373)) (node (lf 614427) (lf 1008908577555300406) (lf 614427) (lf 614427)) (node (lf 14020074998952721350716) (lf 7010528436916257636364) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 6567806583544469602324) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 900799095143333904) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912455598217) (lf 1144046255204073500) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 1004406080123928584) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3342701) (lf 846774597218435122) (lf 7527046280383705464964)) (node (lf 61027123585063) (lf 954842291477331984) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 1080958476085461032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 6272523563778688778248) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844690577) (lf 107213926793244) (lf 7674638259462424887334) (lf 114910844690577)) (node (lf 3422855189) (lf 94561624227864) (lf 3422855189) (lf 3422855189)) (node (lf 134704470204565) (lf 7600959372857044434988) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 8707709954294892953608) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014031999119) (lf 918841538044854318) (lf 9002857882564526833714) (lf 105014031999119)) (node (lf 12819325103) (lf 94560953106460) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956932425629850) (lf 1144027563506122806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 211114689167456) (lf 8707709956493916209164) (lf 211114689167456) (lf 211114689167456)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8707709960891962720276) (lf 13355786375)) (node (lf 26941055082509) (lf 954842291477118992) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 7600833264370896437278) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 1004406080929234964) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3506557) (lf 1062957274937262148) (lf 96216999387271)) (node (lf 131403384971407) (lf 7600977371862391160848) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 900822184887795752) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567638062) (lf 7010402333927667777544) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5704491029) (lf 139648916504604) (lf 8560226090190170095654) (lf 5704491029)) (node (lf 34638710399027) (lf 1080959575597105176) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 9371954890327439704108) (lf 1827033) (lf 1827033)) (node (lf 16443662549) (lf 6272559594774731063308) (lf 16443662549) (lf 16443662549))) (node (node (lf 1368227) (lf 123158389325878) (lf 8781587031169715273788) (lf 1368227)) (node (lf 1548465) (lf 927836086473162780) (lf 1548465) (lf 1548465)) (node (lf 794719) (lf 9371864826031473524794) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 1071944681774759950) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 8560226076996030562318) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008916280780783688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 131948911968284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843843) (lf 8855392028460266979400) (lf 843843) (lf 843843))) (node (node (lf 109960827576452) (lf 3539285) (lf 1044925284241702948) (lf 109960827576452)) (node (lf 130304007577741) (lf 918813493921382416) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 7822257243650597011486) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 950362886608748582) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898505) (lf 1008913528579162128) (lf 6936768495413189017636) (lf 44531361898505)) (node (lf 62125695672337) (lf 112155286536216) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 1008922871206674472) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762097385646) (lf 1098966279136378888) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1261056275853246472) (lf 107214866432040) (lf 8707718980185845383210) (lf 1261056275853246472)) (node (lf 9224218816401005428890) (lf 1008916274136809496) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 7822347324439237607470) (lf 14564368585) (lf 14564368585)) (node (lf 17114816755) (lf 6936714439023520940044) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1089541) (lf 3326251) (lf 6272631656766815633428) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 1080987066810892384) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 1008918473160097820) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 9371954909019137376334) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3539297) (lf 855777398426681386) (lf 42334217707533)) (node (lf 34637904994343) (lf 6862972500923845558288) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806735) (lf 9371900839435329765406) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1044957721713770556) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 113262784528408) (lf 8560226089090658467876) (lf 114908697059465)) (node (lf 1080961229026328720) (lf 1144001175226662936) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 696403) (lf 918828887084285996) (lf 696403) (lf 696403)) (node (lf 7584194609) (lf 7674611221371986198536) (lf 7584194609) (lf 7584194609))) (node (node (lf 85837127663780156267462668) (lf 918828887084392492) (lf 8707718983484380266544) (lf 85837127663780156267462668)) (node (lf 34638576148511) (lf 86864103194652) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 927851479636181046) (lf 1810643) (lf 1810643)) (node (lf 8523800687) (lf 8781415867995595816972) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 6567833605142233874452) (lf 13221601413)) (node (lf 1417261) (lf 1008885487810838544) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 837756396002148382) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 1044957718224109576) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3285391) (lf 1062947379332612146) (lf 1171471)) (node (lf 105015240155307) (lf 7379535378184181071888) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 900815587817930792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 7674476113383164837896) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674638256168252850316) (lf 13086670876) (lf 6936777503711955402790) (lf 7674638256168252850316)) (node (lf 7852236837) (lf 927836086473162776) (lf 7852236837) (lf 7852236837)) (node (lf 9002984002601856041108) (lf 7822338316140471222316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 7674701293364533772296) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140627843072142) (lf 1080971124630487086) (lf 7674701321951836094524) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 109955994943516) (lf 17114325167) (lf 17114325167)) (node (lf 794717) (lf 1080987063388209206) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 8707718963693170966540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 8560145015501272629268) (lf 11208417415)) (node (lf 59926672416781) (lf 711647908646338576) (lf 59926672416781) (lf 59926672416781)) (node (lf 8634004080183119200394) (lf 9371720695450234617886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 116011094507580) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198713999) (lf 3441023) (lf 1071986464424575084) (lf 113811198713999)) (node (lf 131404458745999) (lf 9371864802941729341456) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 1008908577555300392) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090799) (lf 9002650693891923230728) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116558232961156) (lf 107212987351070) (lf 7010555475006696325162) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 112155286749208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 1008901980485500974) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 7674512144379207122956) (lf 8523800631) (lf 8523800631))) (node (node (lf 3020234789) (lf 139651063988278) (lf 8781713131959281877052) (lf 3020234789)) (node (lf 104466222547104) (lf 1144008871808172060) (lf 104466222547104) (lf 104466222547104)) (node (lf 1843423) (lf 9371873833230728282170) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 6936741461720796839950) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 765699907515662356) (lf 1335429)) (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 927843783054671900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 7822347340931912024140) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3473751) (lf 765703206855852070) (lf 9597722763)) (node (lf 130304812884109) (lf 1080943082922639376) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 7527172388865490616350) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 950362887279837232) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 89620801110040) (lf 8707655926492527198244) (lf 44533509398541)) (node (lf 91882494582086001678942224) (lf 131948911755288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 1144037459110920232) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211053) (lf 7010501413119470108680) (lf 7584211053) (lf 7584211053))) (node (node (lf 3959676955) (lf 123158389325864) (lf 9003074050948594499626) (lf 3959676955)) (node (lf 499771) (lf 954875276826345496) (lf 499771) (lf 499771)) (node (lf 1777865) (lf 8265096203806836424750) (lf 1777865) (lf 1777865)) (node (lf 16846250171) (lf 8781388846397831544844) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 7010501419716539875348) (lf 4630585349)) (node (lf 102816082665643) (lf 1144046259834699888) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485877828) (lf 1008919572671741980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 9372026969911710318676) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3211625) (lf 801737501433020464) (lf 95117487743115)) (node (lf 61026184060943) (lf 7822203192758487072784) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 783720896249823272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 1062972120223285308) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 88520417976457) (lf 131952334995480) (lf 6494019617145101828134) (lf 88520417976457)) (node (lf 102266595197074) (lf 102258474024984) (lf 102266595197074) (lf 102266595197074)) (node (lf 1990867) (lf 1080958476085542956) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 7674638242969750470664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 1080971124496269356) (lf 8707908134668730171440) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 837756396002066460) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 1144024264971190326) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678942) (lf 7231916387398939181068) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 8707655917696434176020) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 79167521783824) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 1008893184392364062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 1004396184787566604) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 3449251) (lf 936852087324147772) (lf 43432789811215)) (node (lf 97318524477583) (lf 8855274904083629555728) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1080959575597105192) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 9002641686692668473352) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 112163272884252) (lf 7674692302657953431590) (lf 10403094675)) (node (lf 1387172460931350548) (lf 1144008871808172056) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 974937) (lf 7822347323339725979692) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 8781587002582412951560) (lf 16577896691) (lf 16577896691))) (node (node (lf 15100813471) (lf 109962102112310) (lf 9002866895261339729980) (lf 15100813471)) (node (lf 140200551866527) (lf 123151745089564) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 7600959380553625829434) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 8781713105571002810380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666230281) (lf 3539277) (lf 8707745989688981749780) (lf 22541666230281)) (node (lf 59927477723149) (lf 6862900443329807499280) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162573) (lf 8855220868584682405918) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 130852622024787) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198828687) (lf 107212047581200) (lf 7010510435711887654948) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 8265096187314162008080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843385361) (lf 927851479636181032) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735759) (lf 7674512142180183867400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 918841536971112478) (lf 8707655929791062081578) (lf 2080579607)) (node (lf 103916399648939) (lf 131948911968280) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 7527109347266800336942) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 747685508469276684) (lf 17114783987) (lf 17114783987))) (node (node (lf 125355869642914) (lf 927848738104918074) (lf 8781713136357328388164) (lf 125355869642914)) (node (lf 1663171) (lf 918829986595848220) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 8855446063959214129210) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 8707655914397899292686) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 855771900063236116) (lf 1335431)) (node (lf 57727112241161) (lf 954876383787122766) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 1144016568389681180) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 8855392030659290234956) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 3490139) (lf 855775199403425830) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 6862963493724590800912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 7822338308443889827870) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 1062965522348212272) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750792) (lf 95668450738200) (lf 7010609514903689986084) (lf 10035389090457605750792)) (node (lf 11879702701) (lf 783713199668314136) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 7379481350381815316524) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 6494001586253917896712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 783720904101576748) (lf 9002812845468741419056) (lf 12550627475)) (node (lf 4094009373) (lf 1080977167783411736) (lf 4094009373) (lf 4094009373)) (node (lf 761883) (lf 9371954891426951331886) (lf 761883) (lf 761883)) (node (lf 958573) (lf 8560036924712169029644) (lf 958573) (lf 958573)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 6567788569145960087572) (lf 4630683653)) (node (lf 129205167038635) (lf 774698303697911824) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 1080980466318344220) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 1004392885984198664) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 3178861) (lf 1044931881311469616) (lf 112711552868493)) (node (lf 34637770743823) (lf 837748699420868624) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 918828887084204072) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 1099000917242314812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114909770817677) (lf 89620801110044) (lf 9002776811174164250662) (lf 114909770817677)) (node (lf 1089973376418857106) (lf 123151745089560) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 8264979109117012951084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 7010609499510527197192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521357615247) (lf 107214061092910) (lf 7010609522600271380530) (lf 88521357615247)) (node (lf 69823216607263) (lf 954849988058529820) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728667) (lf 1144026463994478646) (lf 1728667) (lf 1728667)) (node (lf 1040497) (lf 7010609501709550452748) (lf 1040497) (lf 1040497)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 9002812830075578630164) (lf 2617368583)) (node (lf 33538124898317) (lf 837748699420655632) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 774706000950558750) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 1004406080526581774) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3391869) (lf 1098981673909780540) (lf 87420906365067)) (node (lf 96218744414351) (lf 7822320286348798918672) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523123217) (lf 116553870131240) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 6272532570977943535624) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 123156241842204) (lf 9002857875967457067046) (lf 1220629)) (node (lf 11437512784544503578662) (lf 918829986595848216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 581655) (lf 8265096202707324796972) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 6272532573176966791180) (lf 16846315699) (lf 16846315699))) (node (node (lf 319523) (lf 113262784528438) (lf 8781532987974186729532) (lf 319523)) (node (lf 12819341473) (lf 94561624227868) (lf 12819341473) (lf 12819341473)) (node (lf 15101305045) (lf 9371846811632964010042) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 8781316789903305113614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 747687708834709540) (lf 79791760605864921497911300)) (node (lf 103915460059301) (lf 7822131135164449013776) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 918821190502891550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 1004399484933111844) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842271574581174410) (lf 107212047712272) (lf 6936741473815424745508) (lf 7600842271574581174410)) (node (lf 26941189365801) (lf 9372026932528314974224) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573325) (lf 1144024264971190312) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 792721504474628104) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 8707664936990316838954) (lf 10671546515)) (node (lf 105015911211163) (lf 927843783054671896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 8855274920576303972398) (lf 1777753) (lf 1777753)) (node (lf 2007273) (lf 846764700271607820) (lf 2007273) (lf 2007273))) (node (node (lf 30239724216359) (lf 1008913531397734458) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 1080959575597105180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 7822338331533634011208) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440925) (lf 7674692289463813898254) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 8560145012202737745934) (lf 90117)) (node (lf 127005338427527) (lf 918844288233209928) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377215173) (lf 113254932594716) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 8855365006862502707272) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 900799099506311300) (lf 3424597) (lf 855774099891798052) (lf 900799099506311300)) (node (lf 103915728511141) (lf 783705503087001616) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 7379535385880762466334) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 1062965521542905892) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854093) (lf 878304191582781456) (lf 8781415881189735350308) (lf 26939175854093)) (node (lf 62125695688721) (lf 3624108056) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858284177) (lf 954876376337989672) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017710) (lf 936836692550746120) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261056275853262868) (lf 107214061027368) (lf 8707709972986590625834) (lf 1261056275853262868)) (node (lf 9224227824150620029098) (lf 918844280247222296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 8265060175009817395246) (lf 6510288921) (lf 6510288921)) (node (lf 1040507) (lf 1098966279404814348) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3195179) (lf 1071944682177413140) (lf 1335443)) (node (lf 1400875) (lf 1080980466318344227) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1144024264971190300) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 8855392031758801862734) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3440993) (lf 792727003643379754) (lf 1155085)) (node (lf 34637904994347) (lf 8264916043329066860560) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132620) (lf 9371873817837565493278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 950367286131720252) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 107214866432024) (lf 8781496945983028166692) (lf 114908697059469)) (node (lf 16174686381) (lf 954849988058529816) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 8855220876281263800364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695761) (lf 6494019600652427411464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478164980977407000588) (lf 878304193461829676) (lf 8707709976285125509168) (lf 10478164980977407000588)) (node (lf 12685099180) (lf 1080987063388209176) (lf 12685099180) (lf 12685099180)) (node (lf 1007643) (lf 1080966172666970166) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 7231889365801174908940) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 6936741465019331723284) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 918813493921251344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 774706000279437342) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 950373879711924232) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401546) (lf 3162479) (lf 855781796473192498) (lf 918828891648401546)) (node (lf 61026049777679) (lf 1008885487811084304) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 1144008871808172072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 6493884492663606050824) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6493974569610265067656) (lf 95668450738204) (lf 8560081975002093977638) (lf 6493974569610265067656)) (node (lf 7852154917) (lf 837764092583575576) (lf 7852154917) (lf 7852154917)) (node (lf 9003002018649834406084) (lf 8265042159511796252716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 8781496930589865377800) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191075032088930599054) (lf 954870335063883822) (lf 8560145031993947045938) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 95660598951964) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1008922871206674486) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 8781496932788888633356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 8781496937186935144468) (lf 10134610055)) (node (lf 59926672416805) (lf 1008885487810871312) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 7822194193255813709854) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 122606553661476) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3539325) (lf 1071964474192019524) (lf 113809185431687)) (node (lf 105015105872015) (lf 7822338300747308433424) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 918836583665713192) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332299202606) (lf 7674485120582419595272) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10000416900) (lf 139651063988252) (lf 8781587019075087368230) (lf 10000416900)) (node (lf 34638710399019) (lf 1144009971319816216) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 9372026947921477763116) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 6493920523659648335884) (lf 16443547861) (lf 16443547861))) (node (node (lf 1400995) (lf 131952334995510) (lf 8707908141265799938108) (lf 1400995)) (node (lf 1548449) (lf 954857684640038940) (lf 1548449) (lf 1548449)) (node (lf 778319) (lf 7822347331036307374138) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 6936714440123032567822) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 8781695092272004923406) (lf 1106053)) (node (lf 126455045701766) (lf 1080973874818842696) (lf 126455045701766) (lf 126455045701766)) (node (lf 7822338331541218279556) (lf 139646432886812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 9371900862525073948744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3359063) (lf 1062939682751217700) (lf 1006739467)) (node (lf 103915460010125) (lf 927820693310341136) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 8264979101420431556638) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 1004406082137194534) (lf 16175145161) (lf 16175145161))) (node (node (lf 44533509398543) (lf 1080971122617221136) (lf 7010555471708161441828) (lf 44533509398543)) (node (lf 62125695639569) (lf 113254932381720) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085556937) (lf 1080980466318344232) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372022478413690945710) (lf 6125057697579801018376) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 109962102112296) (lf 8707746001783609655338) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1080973869248479256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777877) (lf 8265069182209072152622) (lf 1777877) (lf 1777877)) (node (lf 17114816747) (lf 7010501415318493364236) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3178801) (lf 6493992585651732906004) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1080987068958376032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1080976068271767580) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 9372026966613175435342) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3162467) (lf 1062942981286101034) (lf 42334217805837)) (node (lf 26941189316623) (lf 7379481334988652527632) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 8855446048566051340318) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742765) (lf 1062952873400885308) (lf 7315742765) (lf 7315742765))) (node (node (lf 97317584773263) (lf 116561319460888) (lf 8707800041680603316260) (lf 97317584773263)) (node (lf 1466419) (lf 94560953106456) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 927836086473244716) (lf 942163) (lf 942163)) (node (lf 7584161873) (lf 6936768480020026228744) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164998020038557708) (lf 918841537910636588) (lf 8781505959779352690736) (lf 10478164998020038557708)) (node (lf 69823216705591) (lf 774706000279355420) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 954873077803057206) (lf 1810635) (lf 1810635)) (node (lf 8523735103) (lf 9002776796880513089548) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 6936768486617095995412) (lf 11074183301)) (node (lf 26941055131685) (lf 1080943082922508304) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 900806791724859422) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 87970326142988) (lf 15906676933) (lf 15906676933))) (node (node (lf 43431850270731) (lf 3342703) (lf 1098976176351641650) (lf 43431850270731)) (node (lf 97318524510351) (lf 7600896307069098344464) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 927837185984806952) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 8559919828922833928200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7674638256168252850312) (lf 102265520603164) (lf 7010564480006927826982) (lf 7674638256168252850312)) (node (lf 7852236821) (lf 954857684640038936) (lf 7852236821) (lf 7852236821)) (node (lf 9003002017000365523092) (lf 8265060173910305767468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 7674728314962298044424) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8191210140077751713934) (lf 1144009973803499566) (lf 8560145037491505184828) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 112155286634524) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 1144037459110920246) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 8707718968091217477652) (lf 13356032135)) (node (lf 33538124849165) (lf 6346391609265000529936) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 6862972508620426952734) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 122608164274236) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3473791) (lf 1099008062188847212) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 8265069165716397735952) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1080966172666970152) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 720657313366704136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116558232961156) (lf 837759151492251678) (lf 7231916403891613597738) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 113254932594712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 1080959575597170734) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 8707529812508821061644) (lf 2023667) (lf 2023667))) (node (node (lf 88255274378863047984037892) (lf 900827140340645946) (lf 9003074060844199149628) (lf 88255274378863047984037892)) (node (lf 565315) (lf 95661135872028) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 8265096210403906191418) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 6936768483318561112078) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 792721505279934484) (lf 1597573)) (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 954865381221548060) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8855365009061525962828) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3359067) (lf 792724804620124198) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 1143993478645350416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 7822320294045380313118) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 1004406082808283184) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 107212987154456) (lf 9002803831672416895012) (lf 44533509398537)) (node (lf 11216124826914795126800) (lf 139646432673816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 1144046255204073512) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 7674584199774221926408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 131954482479144) (lf 6936777509209513541680) (lf 10671579283)) (node (lf 33539064438813) (lf 1080976068271767576) (lf 33539064438813) (lf 33539064438813)) (node (lf 761939) (lf 8855392014166615818286) (lf 761939) (lf 761939)) (node (lf 1144052310303654074) (lf 9002749775282748817420) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 8707601874500905631764) (lf 2483134469)) (node (lf 96218878664843) (lf 79166716444688) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135164195684672269221896) (lf 1080977167783411740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 9372026976508780085344) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 3228009) (lf 846773497706807344) (lf 112709673787531)) (node (lf 34637770743847) (lf 8264925050528321617936) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 94561624227880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 1071972722408276028) (lf 7315693645) (lf 7315693645))) (node (node (lf 97316510998665) (lf 131954482479128) (lf 6567806593440074252326) (lf 97316510998665)) (node (lf 133053390676130) (lf 112155286634520) (lf 133053390676130) (lf 133053390676130)) (node (lf 1728659) (lf 1144008871808253996) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 8560081958509419560968) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777399822) (lf 1144008874291871788) (lf 8781695110963702595632) (lf 10551960982613777399822)) (node (lf 34638307647519) (lf 900806791724777500) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826971) (lf 954875276826345526) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 8560081960708442816524) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3277119) (lf 9002803822876323872788) (lf 1105927)) (node (lf 33538124898341) (lf 774698303697944592) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 1080950779504033822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1004399483322499084) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 3187075) (lf 1044938478381236284) (lf 43433863553039)) (node (lf 131403519221927) (lf 9371783738148436525072) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523155985) (lf 1144009971319816232) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574767) (lf 720654014831771656) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 113262784528412) (lf 8560136018197622521894) (lf 12013707411)) (node (lf 34638307680295) (lf 95661135872024) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 8265069181109560524844) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 9002947931467330224136) (lf 16846332147) (lf 16846332147))) (node (node (lf 15100813457) (lf 112161125400630) (lf 7674728343549600366652) (lf 15100813457)) (node (lf 1144019321196232862) (lf 131948911853596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 761933) (lf 7822320309438543102010) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 9003074034455920082956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 9002893894868871446548) (lf 40133852274697)) (node (lf 97318390292645) (lf 7379409277394614468624) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 9371729702649489375262) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1004393987374891044) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 107212047613968) (lf 7674593222366639472676) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 9371900831738748370960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 954873077803057192) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 8707529810309797806088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691192343) (lf 954852741804097566) (lf 9002803834970951778346) (lf 3691192343)) (node (lf 103916399583387) (lf 139646432886808) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630359) (lf 7600896323561772761134) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 765699906978791436) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284114751620) (lf 954865386523361338) (lf 8781713142954398154832) (lf 1026915284114751620)) (node (lf 1613893) (lf 927837185984806940) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 9371954898024021098554) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 6936777490517815869454) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 882793497827508244) (lf 1597575)) (node (lf 26940786647049) (lf 1008919579315667022) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 918844280247222300) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 9371900864724097204300) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3539291) (lf 1044926383753330726) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7379472327789397770256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 8855355976573503766558) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 1062972119417978928) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605734408) (lf 107214061027352) (lf 7231970443788607258660) (lf 10035389090457605734408)) (node (lf 97318524526737) (lf 86865042718744) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178546321) (lf 7527055302971760164908) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 6936723444023752441864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 878297596391964716) (lf 7010609521500759752752) (lf 12550627467)) (node (lf 499757) (lf 1144027563506122776) (lf 499757) (lf 499757)) (node (lf 680011) (lf 9372026949020989390894) (lf 680011) (lf 680011)) (node (lf 958525) (lf 8707610877302113878028) (lf 958525) (lf 958525)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 6936723450620822208532) (lf 4630814725)) (node (lf 129205167055019) (lf 783705503086870544) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035271) (lf 1144030862041055260) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 1004393985495842824) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3195245) (lf 1062946279820984368) (lf 112711552835717)) (node (lf 61027123585067) (lf 900799095143579664) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 927836086473162792) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 720652915320127496) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114910844559501) (lf 107212987154460) (lf 6567833615037838524454) (lf 114910844559501)) (node (lf 4094058533) (lf 131948911853592) (lf 4094058533) (lf 4094058533)) (node (lf 102762089264516544363790356) (lf 8855274919476792344620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 7231970428395444469768) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88521357582479) (lf 837765199141748782) (lf 8560136024794692288562) (lf 88521357582479)) (node (lf 11732696719070832541742) (lf 1008893184392282140) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 2056395) (lf 954876376337989686) (lf 2056395) (lf 2056395)) (node (lf 1040481) (lf 7231970430594467725324) (lf 1040481) (lf 1040481)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 7010609506107596963860) (lf 9597689991)) (node (lf 59927477723179) (lf 900799095143366672) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 6862963501421172195358) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 122606285127700) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3416479) (lf 936853186835775550) (lf 96216999387275)) (node (lf 131403384971431) (lf 8265042144118633463824) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192783) (lf 123151745204264) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 6493893499862860808200) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1946361877) (lf 123158389325852) (lf 8560145025396877279270) (lf 1946361877)) (node (lf 11437512784544503578646) (lf 927837185984806936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974871) (lf 8855392013067104190508) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 6936615359831718608908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 116559171977270) (lf 9002893916859104002108) (lf 352291)) (node (lf 1564849) (lf 837764092583575580) (lf 1564849) (lf 1564849)) (node (lf 15101305037) (lf 7822338323837052616762) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 747685508603494414) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 765702107344224292) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 8264852992934283558928) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 954849988058726430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960348811304) (lf 950362886474530852) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600842271574581174406) (lf 878297594512916496) (lf 7010528450110397169700) (lf 7600842271574581174406)) (node (lf 26941189365777) (lf 86863432089624) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595533) (lf 954875276826345512) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 801728703729385480) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 7010609518202224869418) (lf 10671546503)) (node (lf 138001528610987) (lf 954865381221548056) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 9371783754641110941742) (lf 6510288981) (lf 6510288981)) (node (lf 2007257) (lf 855771899526365196) (lf 2007257) (lf 2007257))) (node (node (lf 88858040197222780681601030) (lf 1080966176089964602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 1144009971319816220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 8265060189303468556360) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 8560136005003482988558) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 7674728318260832927758) (lf 90119)) (node (lf 95668720124038) (lf 927851487487967304) (lf 95668720124038) (lf 95668720124038)) (node (lf 125908377247941) (lf 116553870131228) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 9371873840927309676616) (lf 843877) (lf 843877))) (node (node (lf 109960357789828) (lf 3473749) (lf 882795697656070180) (lf 109960357789828)) (node (lf 97318390243469) (lf 837748699420753936) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 7527109338470707314718) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1062972118612672548) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898509) (lf 900827137522073616) (lf 9002776810074652622884) (lf 44531361898509)) (node (lf 26941055115281) (lf 102258473926680) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353743) (lf 1008919572671741992) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 1044923083607834632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573011789929414664) (lf 10939187240) (lf 8781496949281563050026) (lf 10330573011789929414664)) (node (lf 9224227824150620029082) (lf 927851479636181016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 8855355985369596788782) (lf 5973286937) (lf 5973286937)) (node (lf 1007675) (lf 6272631652368769122316) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1098966279941685268) (lf 1597587)) (node (lf 32438747504683) (lf 1080980471888609364) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 927853678659469340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 9371900865823608832078) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3473761) (lf 801734202898137130) (lf 24740957921293)) (node (lf 26941189349391) (lf 9371720687753653223440) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 8265096195010743402526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 1004410481660166204) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417992841) (lf 109964249595928) (lf 9002857874867945439268) (lf 88520417992841)) (node (lf 132503030833297) (lf 1008893184392282136) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 9371729710346070769708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695729) (lf 6936741458422261956616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164998020038606868) (lf 918828887084204067) (lf 8781496952580097933360) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1144037459110920216) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1144016568389681206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833455) (lf 8560054939110678544396) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 8707628896098669903892) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 927820693310210064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 783713199668396062) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 1004417075240370184) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 3211631) (lf 882803394237464626) (lf 918828891447050372)) (node (lf 61027123585039) (lf 1080943082922754064) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 95661135872040) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 6936606350433440595976) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7674566190327676371080) (lf 107214061027356) (lf 8781442903887011250214) (lf 7674566190327676371080)) (node (lf 7852154901) (lf 900814488306286616) (lf 7852154901) (lf 7852154901)) (node (lf 8117540287063797563540) (lf 8855337969871575646252) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587504) (lf 9002857859474782650376) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104918) (lf 1008901984982138926) (lf 8707718984583891894322) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 3624206364) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 1080980466318344246) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 9002857861673805905932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 9002857866071852417044) (lf 11208351879)) (node (lf 33538393350157) (lf 1080943082922541072) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772278987) (lf 8264916051025648255006) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 122607358967856) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 3359103) (lf 1098986071956291652) (lf 96217938927759)) (node (lf 131404458746023) (lf 8265060158517142978576) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 927843783054671912) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 8559928836122088685576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116558232961156) (lf 783715955963707422) (lf 6567833617236861780010) (lf 116558232961156)) (node (lf 33539064487979) (lf 102258474139672) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 837765192095285294) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 6936642381429482881036) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1466531) (lf 131954482479158) (lf 8781695117560772362300) (lf 1466531)) (node (lf 12685025441) (lf 1008900880973791260) (lf 12685025441) (lf 12685025441)) (node (lf 1040479) (lf 8265069188806141919290) (lf 1040479) (lf 1040479)) (node (lf 3440913) (lf 6936723447322287325198) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 738678309751390228) (lf 1138821)) (node (lf 1035923583015338118) (lf 1144024269602144328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 900822184887795740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 8855446071655795523656) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 3408215) (lf 1071946882005975076) (lf 2885787659)) (node (lf 130304812884133) (lf 954842291477217296) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 8855274911780210950174) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 1044957720237375526) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175837705) (lf 1144021517400522768) (lf 7674638258362913259556) (lf 26939175837705)) (node (lf 11215841098488869093392) (lf 116553869918232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 1144030862041055272) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 6493992579054663139336) (lf 1974385) (lf 1974385))) (node (node (lf 2080612379) (lf 109964249595944) (lf 8707800044979138199594) (lf 2080612379)) (node (lf 1548349) (lf 1144024264971190296) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 8855364992568851546158) (lf 15101272265) (lf 15101272265)) (node (lf 17114816699) (lf 8560027917512914272268) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 6567779561946705330196) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 1144037463741677664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 1144026463994478620) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 8855446078252865290324) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 1071950180540858410) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 7527055287578597376016) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 9371954882630858309662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 1062965523153518652) (lf 7584194637) (lf 7584194637))) (node (node (lf 114909770817679) (lf 123156241842200) (lf 8707908128071660404772) (lf 114909770817679)) (node (lf 3959873587) (lf 95660598951960) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 954857684640120876) (lf 1745107) (lf 1745107)) (node (lf 7584161841) (lf 7010555456314998652936) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302559) (lf 1008900885470511148) (lf 8707746005082144538672) (lf 1302559)) (node (lf 34638576082975) (lf 783713199668314140) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056413) (lf 1008916274136809526) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 6936768482219049484300) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7010555462912068419604) (lf 13221666949)) (node (lf 33538393350187) (lf 1143993478645219344) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 927828389891735582) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 122606285062156) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270727) (lf 3482023) (lf 855787294031331388) (lf 43431850270727)) (node (lf 131403519221931) (lf 7822257235954015617040) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523156041) (lf 954858784151683112) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994217999302828) (lf 8707493781512778776584) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7674638256168252833928) (lf 107214866432028) (lf 7010609516003201613862) (lf 7674638256168252833928)) (node (lf 7852040213) (lf 1008900880973791256) (lf 7852040213) (lf 7852040213)) (node (lf 729171) (lf 8855355984270085161004) (lf 729171) (lf 729171)) (node (lf 1085497268139327664) (lf 8560226073697495678984) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805829777) (lf 1144021519413788718) (lf 8707718990081450033212) (lf 10805829777)) (node (lf 105015911243935) (lf 113254932480028) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241820749) (lf 1144046255204073526) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 8707800028486463782924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3391821) (lf 8781505944386189901844) (lf 1122313)) (node (lf 59927477723173) (lf 6420178585559972954128) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 7822203200455068467230) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 104464342736958) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3506559) (lf 6494001601647080685604) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 8855364976076177129488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 1144016568389681192) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 6493920521460625080328) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14228299908) (lf 878304192522305566) (lf 7674638261661448142890) (lf 14228299908)) (node (lf 94905178115550791936065562) (lf 116553870131224) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1827015) (lf 1144009971319881774) (lf 1827015) (lf 1827015)) (node (lf 2089207) (lf 8781316788803793485836) (lf 2089207) (lf 2089207))) (node (node (lf 125905692565637) (lf 918841538850160698) (lf 8781713133058793504830) (lf 125905692565637)) (node (lf 1614019) (lf 837765192095219740) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 8855392020763685584954) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 7010555459613533536270) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 801728704534691860) (lf 1138823)) (node (lf 26940786663433) (lf 1080976073842098252) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 1008908577555300380) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 9371873843126332932172) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3391835) (lf 801732003874881574) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 6420241635954756255760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 8855337962174994251806) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 950367285326413872) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389073414974177288) (lf 10939072536) (lf 6936777502612443775012) (lf 10035389073414974177288)) (node (lf 11216124826914795094032) (lf 86864103194648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 783720896786710572) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 8560027915313891016712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 139648916504616) (lf 7010564485504485965872) (lf 10671579275)) (node (lf 4094124077) (lf 1144026463994478616) (lf 4094124077) (lf 4094124077)) (node (lf 761931) (lf 9371900848231422787630) (lf 761931) (lf 761931)) (node (lf 1007725) (lf 6494001588452941152268) (lf 1007725) (lf 1007725)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 129204361732267) (lf 711647907975200784) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 1144027563506122780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 630578720192692232) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3309929) (lf 855780696961564720) (lf 95117487743109)) (node (lf 25841409253391) (lf 8855220860888101011472) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 837764092583575592) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 1071979319478042684) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697043081) (lf 139648916504600) (lf 6936741474914936373286) (lf 114908697043081)) (node (lf 133052920774802) (lf 113254932480024) (lf 133052920774802) (lf 133052920774802)) (node (lf 1744981) (lf 7600896322462261133356) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 6936777487219280986120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777367054) (lf 1144021519279570988) (lf 8781713125362212110384) (lf 10551960982613777367054)) (node (lf 69823216672815) (lf 918821190502694940) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728715) (lf 1008918473160097846) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 8707655913298387664908) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 6936777493816350752788) (lf 1006706695)) (node (lf 24741897609229) (lf 783705503086903312) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1144001175226744862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003074085041038983332) (lf 950362884863918092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863667727) (lf 3219847) (lf 1062952876890751036) (lf 43433863667727)) (node (lf 131403519221903) (lf 7527172381168909221904) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 102258474139688) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 6051171642093026263048) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013723795) (lf 116559171977244) (lf 8707709970787567370278) (lf 12013723795)) (node (lf 65425170161703) (lf 837765192095219736) (lf 65425170161703) (lf 65425170161703)) (node (lf 680007) (lf 8855364991469339918380) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 720654015100207116) (lf 16443662515) (lf 16443662515))) (node (node (lf 123156108132496) (lf 112163272884278) (lf 8560172059089269456956) (lf 123156108132496)) (node (lf 1564861) (lf 139646432772124) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 8265042167208377647162) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 720657313769357326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 8707908119275567382548) (lf 40134926016521)) (node (lf 97318390292621) (lf 7526983229984559317008) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 837756396002263070) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 1004396186398179364) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600770206283894702214) (lf 878288798419763216) (lf 8560036937906308562980) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 8855446040869469945872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901283135817486237712) (lf 1008916274136809512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191861423) (lf 8781316786604770230280) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691175955) (lf 954870333990141982) (lf 6936777505910978658346) (lf 3691175955)) (node (lf 138001394393259) (lf 900822184887795736) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023575) (lf 7822257252446690033710) (lf 2023575) (lf 2023575)) (node (lf 2023669) (lf 792721504743063564) (lf 2023669) (lf 2023669))) (node (node (lf 125355399856260) (lf 954870335869190202) (lf 125355399856260) (lf 125355399856260)) (node (lf 46734412161093) (lf 954858784151683100) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 9372026955618059157562) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 7010609502809062080526) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 936836693356052500) (lf 1204363)) (node (lf 57727649128485) (lf 1144027568137027662) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 927851479636181020) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 8855446073854818779212) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3318163) (lf 1062940782262845478) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7527046280379342618640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 9371864810638310735902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 1098994319367241776) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 10939187224) (lf 7674692301558441803812) (lf 79724190736521)) (node (lf 11879702673) (lf 837756396002066456) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 7600842279266732589100) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211025) (lf 7010510420318724866056) (lf 7584211025) (lf 7584211025))) (node (node (lf 837756402512576650) (lf 94568939175980) (lf 7231970450385677025328) (lf 837756402512576650)) (node (lf 499741) (lf 1008922871206674456) (lf 499741) (lf 499741)) (node (lf 679963) (lf 918836583665713206) (lf 679963) (lf 679963)) (node (lf 892989) (lf 6494019602851450667020) (lf 892989) (lf 892989)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 8707610881700160389140) (lf 9463472261)) (node (lf 129205167022219) (lf 79168461275152) (lf 129205167022219) (lf 129205167022219)) (node (lf 128106595147913) (lf 1080987063388209180) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 1004399483054063624) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 3244397) (lf 1071953479075741744) (lf 774698310208405636)) (node (lf 61026049810447) (lf 918813493921497104) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 954857684640038952) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 6051162634893771505672) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114909770817673) (lf 10939072540) (lf 6936768496512700645414) (lf 114909770817673)) (node (lf 4094058517) (lf 139646432772120) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632852) (lf 9371783753541599313964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 7674692286165279014920) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282383) (lf 878304193596047406) (lf 8707709977384637136946) (lf 105014166282383)) (node (lf 11732696719070832476190) (lf 1080950779503951900) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1663131) (lf 1008919572671742006) (lf 1663131) (lf 1663131)) (node (lf 8523751521) (lf 7674692288364302270476) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 7231970434992514236436) (lf 10134560903)) (node (lf 59926403964941) (lf 918813493921284112) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 7379472335485979164702) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 950356288330924052) (lf 7986864231) (lf 7986864231))) (node (node (lf 113809185431691) (lf 3441021) (lf 1071961175657136190) (lf 113809185431691)) (node (lf 105015105904783) (lf 8855337954478412857360) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412305) (lf 131948911968296) (lf 53331750412305) (lf 53331750412305)) (node (lf 110621361578709332567834670) (lf 6567680476157833232392) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190542357) (lf 131952334995484) (lf 8781505954281794551846) (lf 46731190542357)) (node (lf 11437512784544503480342) (lf 954858784151683096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038938879508502) (lf 9371900847131911159852) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 720657313635139596) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 116561319460918) (lf 8560226102284798001212) (lf 417827)) (node (lf 1564833) (lf 900814488306286620) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 8265060181606887161914) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 792721504877281294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499205) (lf 3244369) (lf 792723705108496420) (lf 110510650499205)) (node (lf 130303739125925) (lf 8855148803294062952464) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 1008893184392478750) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960214593576) (lf 1004406082002976804) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842271574514024582) (lf 89619861782544) (lf 7674611236765148987428) (lf 7600842271574514024582)) (node (lf 62125695688749) (lf 2684583960) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 1008918473160097832) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773452463) (lf 846764700003172360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86871553228934) (lf 1144021518340046878) (lf 7231970447087142141994) (lf 86871553228934)) (node (lf 102816351084699) (lf 1008908577555300376) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 7822320302841473335342) (lf 5973385289) (lf 5973385289)) (node (lf 1908953) (lf 882793497290637324) (lf 1908953) (lf 1908953))) (node (node (lf 88859811120685952419553314) (lf 1080971125435793466) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747322053) (lf 102258474139676) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 8855355999663247949896) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490077) (lf 8707709957593427836942) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3473695) (lf 8781532962685419290638) (lf 155655)) (node (lf 126455515504802) (lf 954873085252239432) (lf 126455515504802) (lf 126455515504802)) (node (lf 117111747289221) (lf 123151745204252) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 8265096218100487585864) (lf 876647) (lf 876647))) (node (node (lf 109960827576454) (lf 3490133) (lf 936838893184614436) (lf 109960827576454)) (node (lf 130304007577765) (lf 900799095143464976) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 7600896314765679738910) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1004399485067329574) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175854089) (lf 918841536031588368) (lf 6567833613938326896676) (lf 26939175854089)) (node (lf 62125695672361) (lf 109955994845208) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573265) (lf 1080977167783411752) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762365821102) (lf 1062937482117349384) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1261056275853262856) (lf 102265520603176) (lf 9002857878166480322602) (lf 1261056275853262856)) (node (lf 9224227824150619963546) (lf 954873077803057176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272277) (lf 9371864819434403758126) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 6493992581253686394892) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1144030866671910996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 954875276826345500) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 8855446074954330406990) (lf 1597603) (lf 1597603))) (node (node (lf 42333143965709) (lf 3514795) (lf 846770199171924010) (lf 42333143965709)) (node (lf 61026184060971) (lf 783705503623921680) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 8855392005370522796062) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1044951124644003900) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 112163272884248) (lf 8707718976887310499876) (lf 97316511015049)) (node (lf 16174686353) (lf 1080950779503951896) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 837764092583657516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194641) (lf 7010528434717234380808) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164998020038606860) (lf 918828892922937388) (lf 9002857881465015205936) (lf 10478164998020038606860)) (node (lf 34638576148527) (lf 1144046255204073496) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827037) (lf 918844280247222326) (lf 1827037) (lf 1827037)) (node (lf 8523833407) (lf 8707628891700623392780) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 9002776801278559600660) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 954842291477086224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668971721) (lf 86865042800670) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 1044951121154342920) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401540) (lf 3244399) (lf 1044932980823097394) (lf 918828891648401540)) (node (lf 97318524510375) (lf 1143993478645465104) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 837765192095219752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 7010393326728413020168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638247921714299016) (lf 10939187228) (lf 9002803832771928522790) (lf 7674638247921714299016)) (node (lf 4093943829) (lf 918828887084204056) (lf 4093943829) (lf 4093943829)) (node (lf 9003002018649834406036) (lf 9371846803936382615596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 7231979435594699227144) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8191210140627843104910) (lf 1008913530592428078) (lf 7231979464182001549372) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 102258474024988) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 1144030862041055286) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 7674701295563557027852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 7231979442191768993812) (lf 13355835527)) (node (lf 59927477755949) (lf 1143993478645252112) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 8855211861385427648542) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 122607493185586) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3383707) (lf 1099005863165591656) (lf 113810124972175)) (node (lf 131403384938639) (lf 8855355968876922372112) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 954865381221548072) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 8781289765007005958152) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14228299922) (lf 89620801306654) (lf 6936768498711723900970) (lf 14228299922)) (node (lf 34638576115755) (lf 109955995058200) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 954858784151748654) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 139648916504630) (lf 9003056046445689634876) (lf 1351717)) (node (lf 1450145) (lf 1080958476085461020) (lf 1450145) (lf 1450145)) (node (lf 778271) (lf 8855364999165921312826) (lf 778271) (lf 778271)) (node (lf 3457297) (lf 8560036925811680657422) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 747685509006147604) (lf 1204357)) (node (lf 26940786663461) (lf 927853686511222860) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 918836583665713180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 9372026963314640552008) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3424599) (lf 1098968479770247204) (lf 2885804043)) (node (lf 130303739076749) (lf 1008885487810969616) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 9371783745845017919518) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 1004399485335765034) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 13086457880) (lf 8560081973902582349860) (lf 44531361882121)) (node (lf 11216124826914795126824) (lf 123151744991256) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 114912724066449) (lf 1080987063388209192) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 6936714436824497684488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959660571) (lf 123156241842216) (lf 8707908131370195288106) (lf 3959660571)) (node (lf 4094124061) (lf 927853678659469336) (lf 4094124061) (lf 4094124061)) (node (lf 1843417) (lf 9371873826633658515502) (lf 1843417) (lf 1843417)) (node (lf 16846315707) (lf 8707601870102859120652) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 6936714443421567451156) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1144046257687216240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 954876376337989660) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 9371954912317672259668) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 1098971778305130538) (lf 81000834017453136196747268)) (node (lf 61027123601455) (lf 7600842263873569800208) (lf 61027123601455) (lf 61027123601455)) (node (lf 100948774286038799349235726) (lf 9372026940224896368670) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194605) (lf 1062952873400983612) (lf 7584194605) (lf 7584194605))) (node (node (lf 114910844559503) (lf 123158389325848) (lf 8781713118765142343716) (lf 114910844559503)) (node (lf 133603213598867) (lf 3624206360) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 1008900880973873196) (lf 1728707) (lf 1728707)) (node (lf 7583965233) (lf 7231916385199915925512) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960965571011592206) (lf 1008913530458210348) (lf 8560226095687728234544) (lf 10551960965571011592206)) (node (lf 69823216705583) (lf 86865042718748) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810587) (lf 1080973869248479286) (lf 1810587) (lf 1810587)) (node (lf 140204578824383) (lf 7010555458514021908492) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8560081965106489327636) (lf 13221798021)) (node (lf 26941055131661) (lf 711647907975233552) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 954849988058611742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 1004392886252634124) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3252619) (lf 882808891795603516) (lf 25840603766799)) (node (lf 105015240155303) (lf 8264979093723850162192) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1008901980485435432) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8781280757807751200776) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 109964249595932) (lf 7231970444888118886438) (lf 10134659219)) (node (lf 1387172460931465236) (lf 1080958476085461016) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 729159) (lf 9371864818334892130348) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 8707800026287440527368) (lf 7852679219) (lf 7852679219))) (node (node (lf 123705863954577) (lf 102265520603190) (lf 8781505966376422457404) (lf 123705863954577)) (node (lf 140200551866543) (lf 116553870016540) (lf 140200551866543) (lf 140200551866543)) (node (lf 761941) (lf 7527172404258653405242) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 8707908114877520871436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3457357) (lf 9002866873271107174420) (lf 13745036271623)) (node (lf 59926403915789) (lf 711647909585862672) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8264925058224903012382) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 129757338665068) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198697607) (lf 3244417) (lf 6936723459416915230756) (lf 113811198697607)) (node (lf 8781442908838841073806) (lf 9371873810140984098832) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 918844280247222312) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058031) (lf 6936642379230459625480) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 900827138461597726) (lf 8560081977201117233194) (lf 1237015)) (node (lf 105016045559979) (lf 123151745204248) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023647) (lf 7379535394676855488558) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 738678309214519308) (lf 2023655) (lf 2023655))) (node (node (lf 94569074278532) (lf 927843788759089210) (lf 8707800059272789360708) (lf 94569074278532)) (node (lf 1630403) (lf 900815587817930780) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 9371900854828492554298) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 7674638246268285353998) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 846764700808478740) (lf 1204359)) (node (lf 57727649128487) (lf 1144026468625399884) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 1080966172666970140) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 8265096220299510841420) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3440987) (lf 846768000148668454) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 774698304369164304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 9371846796239801221150) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 1044957720908464176) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 13086556184) (lf 9002812838871671652388) (lf 10035389090457605750796)) (node (lf 11216124826914660876304) (lf 774706000279355416) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 6862972516317008347180) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211049) (lf 6272640657369000624136) (lf 7584211049) (lf 7584211049))) (node (node (lf 12550660251) (lf 139651063988264) (lf 8560090987698906873904) (lf 12550660251)) (node (lf 4094124061) (lf 954876376337989656) (lf 4094124061) (lf 4094124061)) (node (lf 1007709) (lf 8855446057362144362542) (lf 1007709) (lf 1007709)) (node (lf 8255283261) (lf 6936723446222775697420) (lf 8255283261) (lf 8255283261)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 6494001592850987663380) (lf 2483200005)) (node (lf 102815948431499) (lf 79167521751056) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 1008922871206674460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 950349690455752712) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3342697) (lf 936845490254381104) (lf 112709673787525)) (node (lf 61026049810471) (lf 9371729694952907980816) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 900814488306286632) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016382146554406048989228) (lf 1098994320172548156) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 97317584773261) (lf 139651063988248) (lf 7010528451209908797478) (lf 97317584773261)) (node (lf 1089973376418857106) (lf 116553870016536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 7822257251347178405932) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 7674647250169005228040) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 95668450803758) (lf 9003074054247129382960) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 927828389891653660) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 1080976068271767606) (lf 2056403) (lf 2056403)) (node (lf 1148553160883421374) (lf 9002803818478277361676) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 7010564470111323176980) (lf 2617319431)) (node (lf 59926403964965) (lf 79168461307920) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 6420241643651337650206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 1004406080392364044) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 1071960076145508412) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 7600959357463881646096) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434569) (lf 109955995058216) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 6124958618387998687240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 116561319460892) (lf 8781496947082539794470) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 900815587817930776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 679959) (lf 9371873825534146887724) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 6051171644292049518604) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 113260637044790) (lf 8707746011679214305340) (lf 303139)) (node (lf 12819341489) (lf 783720896249823260) (lf 12819341489) (lf 12819341489)) (node (lf 761885) (lf 8855337977568157040698) (lf 761885) (lf 761885)) (node (lf 3178765) (lf 6936642382528994508814) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 8781713109969049321492) (lf 40134926082057)) (node (lf 130304007577771) (lf 7600770206279531741200) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 900806791724974110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040680) (lf 950356289404665892) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7600842263877932630150) (lf 89619861667856) (lf 6494019616045590200356) (lf 7600842263877932630150)) (node (lf 1450033) (lf 9371954874934276915216) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1080973869248479272) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 738678308946083848) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691241495) (lf 1008895937332641822) (lf 7010564482205951082538) (lf 3691241495)) (node (lf 105015911276715) (lf 918836583665713176) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 8264979110216524578862) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023657) (lf 801728703997820940) (lf 2023657) (lf 2023657))) (node (node (lf 1026915284114751620) (lf 1008908582051905594) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1008901980485435420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 7600977402648716738632) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 7231970431693979353102) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 1044923084413141012) (lf 1335435)) (node (lf 57727112224777) (lf 1008922875703066708) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 954873077803057180) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 9372026965513663807564) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3375457) (lf 1071947981517602854) (lf 11476885643)) (node (lf 1433647) (lf 7600833256674315042832) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 7822347315643144585246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 950363986925699122) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520417992845) (lf 13086670872) (lf 8560136017098110894116) (lf 88520417992845)) (node (lf 16174686383) (lf 900806791724777496) (lf 16174686383) (lf 16174686383)) (node (lf 8265082710607389065360) (lf 7822203208151649861676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584210993) (lf 7674593206973476683784) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537050976269) (lf 107213926875180) (lf 7674692308155511570480) (lf 33537050976269)) (node (lf 4094009373) (lf 1080980466318344216) (lf 4094009373) (lf 4094009373)) (node (lf 1007691) (lf 954865381221548086) (lf 1007691) (lf 1007691)) (node (lf 7852630077) (lf 6936741460621285212172) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 6494019607249497178132) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 837748699420622864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035269) (lf 1144037459110920220) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 846751502306869256) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 3309933) (lf 1098975076840013872) (lf 918813498284261508)) (node (lf 34637770711055) (lf 927820693310455824) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 1008900880973791272) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 6124949611188743929864) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559497) (lf 13086556188) (lf 7010555472807673069606) (lf 114910844559497)) (node (lf 7852236851) (lf 783720896249823256) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726246480931749908) (lf 7527172396562072010796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057660081) (lf 8560136001704948105224) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014032031887) (lf 900827139535339566) (lf 8781496953679609561138) (lf 105014032031887)) (node (lf 11732696719070564040734) (lf 1144001175226662940) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 2056347) (lf 1080977167783411766) (lf 2056347) (lf 2056347)) (node (lf 925793) (lf 8560136003903971360780) (lf 925793) (lf 925793)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 8560136008302017871892) (lf 11208302727)) (node (lf 33538393350181) (lf 927820693310242832) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181295691) (lf 7527046288075924013086) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 950362885400789012) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3473789) (lf 1098982773421408318) (lf 87420906365063)) (node (lf 131404458746027) (lf 9371846788543219826704) (lf 131404458746027) (lf 131404458746027)) (node (lf 62127843434513) (lf 139646432886824) (lf 62127843434513) (lf 62127843434513)) (node (lf 110620845065368920025317422) (lf 6936615357632695353352) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704458261) (lf 131954482479132) (lf 9002866883166711824422) (lf 5704458261)) (node (lf 1531963) (lf 1008901980485435416) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8855446056262632734764) (lf 1777875) (lf 1777875)) (node (lf 958549) (lf 6051198665889813790732) (lf 958549) (lf 958549))) (node (node (lf 1351843) (lf 123156241842230) (lf 8707800054874742849596) (lf 1351843)) (node (lf 12819243169) (lf 918828887084204060) (lf 12819243169) (lf 12819243169)) (node (lf 123160135106764) (lf 8855355991966666555450) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293455) (lf 846764700405825550) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79174032212100) (lf 3375445) (lf 801730904363253796) (lf 79174032212100)) (node (lf 130304812884139) (lf 9371657637358869921808) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 1080950779504148510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 1044951123033391140) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 107212047826960) (lf 8560054952304818077732) (lf 1187857)) (node (lf 26941189333009) (lf 94560953008152) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573321) (lf 1080976068271767592) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773255855) (lf 855771899257929736) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1261021641035644936) (lf 94568939094056) (lf 7674692304856976687146) (lf 1261021641035644936)) (node (lf 138001260109995) (lf 1080966172666970136) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 8855337970971087274030) (lf 5973385241) (lf 5973385241)) (node (lf 135256306680024) (lf 1062937482385784844) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88859811084653856798556166) (lf 1144016570873266234) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 109955995058204) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764448) (lf 9371864833728054919240) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 8781496933888400261134) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p38040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0a3e1c7c30011496616c806524bd4956157830ea4a7193436241c1838203ca928c6590e3619da925c6a50b813d2e46788bc9183011c0fbc1df03ed22ae931831488230fb424c84108c770fac31d853707f51fce1f18f02892b077c02581f6890b125424285c08f9f1f3c3f947d980ce15da3e5c3ed08211f1e03585768517198434641ef83be011c14581ee8f8b019410447478fb21c9646a882c8507081410380150c2e091a116c65103fb077c0f841dd83be0774116835f03fa092414181f5001e1c947a987cb115609f41468f371e520d9479e472583be0a0c0fa804b1de2003c0ee822d06be0d14929428383fa09240ee822d03be19343a38f2905063b241458f3d06ca230479b428383fa092432687471e520a0c79886471e9a3d3c39286511ea6499c0f6862b0c1a1b347a583eb03ba077c01a808d08e61adc45c88bd0f8a1f1c410885d04560fec14f923d0a6a14dc1048ef10c6b005c0b541fd85063cc40ef81f103de19340238f4f0c6a07f217bc1df05ed2a760ef8a9c91830d7c19983310eaa054c7a9834b1de11f363e688c08fbb234c40b41dd83b63ca40ef81dd0e8e193413e81f083bb077479b81db1e52077c124925903dd1d1e3e581fd0fba3d4a116c2831e62077c116824903e207bc32680471e9e18d61348ec8845b077c116864d03e207d4146800f00963cf4778834b067a49ac7a9422d8d9a3d2c1f581df1e9e1f2c7a9863524ce07f43ee8f290e8e07d4014804700963b24778808d08e6494492b822c8e8f1f2c7a981fd0fba3ca49338f4f0c6a1b347a582831e62191c7a687250e8e3b24145879f1e791d1e0468473249608b2366c1df009e49520fecf4f05063cc40ef924d03e207bc7a5860d0c8e002c0238f4d1d92128439284731a9a1b340fe91ff0e8d499e3e58f531e9e0a0c79881df0d1e1a443498f511e521f7492681ef1e96003402382431d92128417084730d991f760ef82791e7a0cfc1a58f371de2012c0fa861123ed1f2e7a7828303be19440f881f5001e00a4023804f00963b247a58ef10fba1f2c349926c8fbb499c7a747cb9e9e18dc23983eb03be1adc45e88bf0f8e1f2c42e87dd07f60584057808d24db3ca413c8f3d067a49ae79b92698eaa0cd2933c7291e6122b63e3881a8c1720a430587cd115926964d28f28a4cb0c3c931c81711a620aa19bc01d046e0cda92cc0471d9200341418f3103be09941348f3d1e9e1d3e1b8925885070a0c3a752619032208e46a882283e7077c163926103e6183430784a4a4c3002c006925f8412185c121525d87da013c329840ca4b70fb40278653081d496634e8244a4af234c41044a58412005412144a1894a16ac25052558ca607d23edc7db0faf233c42e4283850a3b241438f4f05063cf41398f290fae077c0fa86510f3e3d4a3ebc08d0d26076c12481df001e00a4027804b1e963bc41f5863708e6067c05787d70fb61f143e3882110ba08b41fd835f06ca14dc79b8f5311571d5419b474f83be49347a5924f0e9e07c2164c2c9047d1d3e0258ef1008e3b24014800f001a0fac0ef860f0c2218ac323864d0ca23d347a78f5308e614dc1fd885910ba1f143e3882111561f6c3a78f2903b61a4c046825d045a02bc1af819f07463cf23a7c243059a0b1c7a88f1f0d2219640ec860b0e9e0cd479b524f83be07ba926c1df009e194c0f949a9917a269e4678810934b0dc479e42f78ca21d5419b800f03ed07f69268f1f0ce60bdc10b865b053e26944d389a9001e00a4023804f00963b243668f4b1de218c40fe8f2905c2493a0fec08d24a21f1440b882103fa089c196835f24a70cc479b52518fae2164057816107f5493e7a8871b0e963532926cf1f134e0bdc68d923d05560ab47718f5101361a8c121524b8d6e208446988b8953b0cc4199800f0c2207da366cec905ee3b8c0a3810315391b26364860f0d9949260ed8059056a07fa923c7e1248b239c40040fb8aba2014468888e81f303e400a80fa9e4f3c4c79e83471de13c8e9228f271e46138c2668aeca48b49147918add09a22b5a922d2451bfa134c701524589d6137c6fb4f2789e2139426c8e129e472b8457384d715a93c7602b865b03fd3c5e78e8f171e460aa47934f1da48a3c741518f18a48b0acc1508f2ca487026c34e8246a48317a42fc87b10b76130291fcb3f02be347a434c8cd10d148f678f8f3105423ca278ac217041e3c5291dc5e90b1e17fa91cc5e909f2118426152378bd6486a91ac09504ea02f2221c2db246510e622184390aed48ce3518704a4631a94121522f8f221e3c314522da402072c22cc195004d114e22c856308a548ae1f685410c9e104234fc6a10d3e170233ec8db110119ee33e86050cf548a62e8853b0346489e441922591a21fe2911c7f711b62282910c45d08ed487e2c685e909fe48642d585faa43b17ac20b846109ee130a90dc417098d486620b92178bd213fc26152158f1a1ed2909c5e90a16176c2fd521188c21272907cf2b1e360aa479c520d8f1a1d6419b47098d46091a383c7090c2e1c1a905c1872413200447387eaa40f202445388eca40b063c1c78368a4071a9c2e0438386e6027c1224381870616fc1c0520182f2064c0e551ff85ce08328fec197038947ee196835a8e331c6438991e2a3f305dc0d840978126025c2e051f782a60cd28fac1d703d5) (ReplayFast.packedGroup 6 0x32cc19685ed12fe0f2c3d987b725be16fc1d381c7074632c416a83e8950317840c885f3113e239c0b883ad1501200694f8800a5c7160c2f08191011206c2970c78b0f1218a296fc5ed0f664b743c48332a5bb0e8c8dc52db808a058c00e80c4a5b314c43c4875aa5af4a8c1c78cb4a5ab056c59552d3857a4692968c0e70985151e29685dd0a8d4b3e29685468a870ff42a152cd8a5a150a965c15306614b2629685ed0f661edc2d6878b0f1219842a186450c514b1e0d292c5a5221fb2957c18d02e24a3c0d84089a412060a043c0870016022294bc685252d49ce330864124e549be37c86fd0c5132de03984328fef1fdc661876d0bda49bc3db83cb196e310a937c7f719864a8c65a926f0eda17b43ae897f130232dc62181d107962f0465f87b31656175c0c783970ea6160c9618cbd0ec64af49574cb7996e2f02961c15d253b14a494e4cb78fee330c9518cb50f0a1db42f68cb712fe20243d9875319664b061d492c0901306442f383a5196647e41968809240a229c42652c186660e4419691b8a4df1fdc66192a3196e32d44bf839119660cb493790c0a57b1b943758628a53f239c44f4a81900206c23fbcbc1150232f495e85d90fed2a065e08a81196a0e5c2eb8b2b031e1d74294929ea57317a495d4195832a03640e152a98afe14a4954484590ae2112540ca811781330634e8242950333046218a81197a1d741ce92b891cb239c47252bf8d161d32956c1010345330666081d1257949de0cb85ef23fa0e140bc8334998332dc66085ad032e17bc4bf83c323fa0e143aa9276998317bc1e191fd0ace1eec9564a819502176495e4cbb847618a2540d2bd17821fde1ce85d70bd2162c2f292bb03a607445408c43165617ec0b8818d02b606943fb88db100606bc06887b9197614146604cb787c632da952c68b0e9532de9528cb7197a0e8c9518cc325764af63dd8cbea577162c2ec85fea56306443c285e702ee0cb41d483691092236c40181b0a55f1efc66052ad8bfe32fa955c41708ad236646d88d8a54b17a42f692ab197d32e6196834e996f14a41c6875d178217449528cc3255e4ab465f858f25624ae462181d10bfe180c2d785db19722cac2bf853d2536063c65a83c30f72071c8fe8cc100c6147428b8a81018632dc04380a700e63aea95ccbc125621744294818d253614f42bf8b2aa56f029c3568f7e886f10dc95ac8812567236c43252b182ba2caa441c8d111054abe2f48cbf255b4a94955c7bb19854aa629e8183254f220446d87eca54b0e8c951c78d0eda4a862f683c50f654a7e2bf815d253b14f494dc88311a21fe40d252998cc21ec294bc76d0bda19fc314878b0dca1ec294ac52d0ec61a7c3145293914e2022948c8db0fed4a3e0d2928d9002239c3fa528b882a10ca944c5830be507ae01d81eaa50f17741fe8544a50b119c90c466f8cde19b42bb52838d461c0a940c62f0ced49fe78f8755004a18a2938c1e10cde49c293ec49b01893cde02280c48fe3229c3f84f13812a02f23f9c06b1e6e0774789833b0fe63cf293dc2770d3a1b1293cc2490d8949a63d587170db9206e40d87ab119e231c36e52418d3a025414082448e4b1c94407523d8c921b2a31ec09f0b810b2604a82c8818f079431e40c3818600340634f538b2215da252c66b0d4612924d2c1e50eae26941054f518d2e0a6a7a7c695057a023c11547c58cce1f127a6c5630aca49027a4ca910f7e2a3a798c6610e053ca604782b504553c0e2ec85469043026c781406b904201aa793c00b01e53c7e0f2926890bf227442f4f038596090a778c6410d8539163ee880c9c87184430e86ca904b122424d85c090430f9c781481782a62046022816284531eac36e422784ea0912035cf3103ba3c4c113820f1e3e079410e8f4d0cce082c034806b002e390c72283350eae49e2113cf3103ca089c410835f10223ca440b820b03ba3c4c30c866b0cce3d447a686330451205e00580171e921d547938f52902320841b888171e7908a60f281dd1e26075c12582a70d2a08a441288cf102207ac01b91f71de13d260f2801706693c9e0ee8f13069a058c7784ec983ca0cca106c1e50c2e187410689a5802e0ce2410c1e5134a208400b8330934b079430c83329043089c0f2820a8e9f203c392830e8c7b005400e820d0c320ce2113cf3103ca3c7c113829f055648f415682a91dc63d447a4809b0d460ddc12342279e62077478981d7044e234c40688171e7a1d3c31e81eb005200dc778815302c518f60ee8f130c7a20847a9474f83ca0774789824904c2092c1318ec91e523d3c04a874e9043077478986330ef23d3240bc1dd1e260e341a48f5303ca1d540ee91f71e4d089e78f8f3103ca0774789927b06620cd43aa8f53134a0774789835f03ae089c79483710f363cf2113c821102e08a41138607000a07fa93dc8211e6207940ee8f1302a63bc493e927b03ba3c4c93f89a584be092c4d2527f86be077478981d704524a0293ec1dd1e26054c41088171e3e3cc40eb860703fe001493e835f24fe4a0679483711e4d49fe0eb824b044d49f60ee8f1302a63bc40f2927b86661d541a68f52a4f31df42bb527782aa0cd293ac5890aed49ce398868ca4e301ac105522b809a48aa937c755066522ce46788b2a4db1a5c362526b833606640135267904a22b4924525f8c3a)) (q (ReplayFast.packedGroup 6 0x160c54048d18bae4a7a467c1e524fd233632c9268919717ac96448c98bc2330a0f5c63f03d50a0e0f182829187078c92c42c984ea0b22113c1e3044d22ee0ec8f28916f0a4493e44a583c61292453c2151e290cde00f833690af086478e41b38bce06ca0fdc1d903f508ae0f091fe83ff07640ff41db83b608aa117c1db045d0fde1f583f687f30fac1fc43fb87d60fea257c5e3095d14f6294853c8a7314a429c453f8a5214fa0dbc5e7036d06be2f381ae836b179c0da47ad8bca1eb225ac5e3096912ce2f184b2895b178c25644b18bc612c2427c857109d20ee42b883a912b229c44a47fd914e1ff23e8c8cf0fa1216e46a885a901f2354407489d91aa22ea437c8cd10dd1f9e46687e6911f2344447483791a220da448c8db112121b646d886c906b236c41a489391ce224a423c8e7108d215642a88ca9137215445b486190aa21823efc89d0fbd1f4e44e87d290a7232442947c391a61f0a44cc8d31185214646988508b4b226c2d24897912e169244ac8990b49224e44985a4912322542d2455d91221572447c88f0ab92236446855c84030764100537382ee06c62f381b0a6e3160c2f9c5e10be54b963aa81550669150e2c485dd0a854a662f69298978317a45e0521b8a02486a965c1d325c926960f292ca8c7719b44d24039807218ea3e2c1e10f893d3e0ed8f4e9043078c410524383c6490a221c66b088548c60f19230a42b17b490a520d83ca4832384c1e30e1107d60ef81f488130fb4204440f87da103a3adc5310eb50e0e0f1838284170784105423f83c608fa300c5e90c0117fe2f485fe8bfb17a42fe45fb8bd217ea104c1e10411081e0f08206840b0784102454b8a5a152a2a2c52d0a891526296854888d30fc4234440b87da102a206c3ed0819130e2f584c28c0717a4301442187de1082123c1e3048d09060f18240848b078c122424383c6090a262c5eb098913062f584c0898f17ac26344c98bd613223d8c5ed0f611ed62f687b48673079419c433583ca0cd2198c1e5066147de0f291f6839317bc0e441c38bde070a8fec5ef23f907162f781c4838f17bc0e347b38bda1eca3dbc5ed0f6d4b663b892d8a483078c92041f384e607ca909c58d242548062f79200839717bc0e5536f83220e949a4536d883215da9b5c1af0b4212ba9b4c4170a06115a9b3c6ad08ba11d29b2c1732513160c2f0818718864a229b1c68b0efd4d8601e807ea6bf04f404352998ee64a629aec5eb082e15da9adc84910054d660fc9096832b17bc0ca443d887a15da74ec5371d393d2e2f485910a2e180a42ec6b71e9621729abc5d726ab063c1cb81a49103220446d87ed02fd4d3e3af934e91c3221c47052bb8bd24aea959c415244210cc959886ca6a74ad4218535181b2037c013534f8bae0e7494e534da58e05fa9a5c4610bb613e424e53498bce05c40d841f183be07c29a3c1f922794d160ac817e90cf234443347ff90ae1ffa9a1c0771535486e37a921aa6834c140ad933f8ff22cac0bf533d865a464a99dc78707564b7a968c5ef082e140c968533985fe07e4849533790e6218a90dc5ef24354cd605b8026a43703c490d453b8a5214ea999c0a7034d4cc62e8815d25514cbe03a811aa65b105421a532b90e61f82980c5d526014a760b0929c8f9305840d24009801222743e453298c8218a2993c17103054c960388186a3f3179c1db91f8a647179c1d991f88fc74a443f14887914e221a3f4c8570fd11f9659587e490e7239c439532180e201d45a24cc1807a02f20c4c1e3198105fe0c4855302fd4c2e1da930aa63f01dc78b531d8efe4b6494b53178bda4c5a98dc5a30b2e06926a8caa109ba35422a1c52d0a854c6605384d3022d4a1e2969286a62f1bcc3da53158ede19fc3bf53138aee1dfc3458420a62317b43b687b2a5cf15fc973530f85fe44fa986c06d08ad4c2e0fc835ca61305740d253078bae056c94f9225a58a060a3f7c1810baa029c3f7922503454c160c7838f2607056c0d25301814e068a97fc17125514bf62d685af07094bee25d80f8a5cb17a497252f983224bde1ad92f586d24bce41f884991b62122978c52907ea14e241ec8e710794bbe37c92ec9117239c445855ca5db1dc43b98628a5d717a428b858d0bf523ae4758879919a21e2974c073030d4b9e0ae8182a5cb147430052e3879617bc3c68cbf0f654b7e1969204a5af14c42e052d58cce1a32964c509098d4aee2ed85110bf54a7e0ad839d03493c0e039818083e3191c0f84cbd8bde32f2661c58109de17ca65fc56f0aea32f61e191fc996b1b3c1784cb38a5a3c0a405c85710152f062ed85130bf90cce1998bc0996320141ad884191a22102621c8a3165723443f74333a5aa32cc5958333198617943dd85d7073a32fc65881d118860edc9574cb18666330c3dd8cbf0bd2175c96a8b2b196605cc95d8cbd12ff1d7c95448098ede1dac31447f78bda0f2c0e285bf0f650cce9518cb50eda17b43fb897f165632cc19688090efe159c2c5858f197a32fc0af898118860f2c3d985bf0f12071419983e307224a7a4c0c173196120269518cb519660cb43b685ed0fee25fc4c0877d10120f8c1ee87b325922f043c48cbd25ae0ccc94fc75f238132c61d492e290134a8c65a8cb3065a2cac3b6897f17824b5496b8cb11886179c1d492af25be165c4044cb1996a) (q (ReplayFast.packedGroup 6 0x512ea25844ea8df0744631945b82e250d60c693069aa3516c63181cd1ab63564a378d590eda0f2c3db86f11aa250d4199545b96963564a2d8d2ca93b1bcc3db548f82b6060aa2dc5cb0f763574951948f1a6d50f6a1d943f287a074c0e8949d169e2c5c51c8b4102ee06342f385d10a52163c95d8b47014e516c5a88783076e50bc3b48803100a4a4c44888ed08b611743d68b490d9e14142608413082e223c2be8b44a8b70634951945b1686200c1cb9291034d5276a1e81d1293a50faa4fc18d269d52760ae85d112fe521c62c497f82ba17440b8897ea9371ff4426416d80e205fa0b3c16d001e059a9a1c071268552460c7934ca87b50fca1e94910f762d32a4cc5910d16113aa48c15d0ba21eec697948782e625faa1ed43d287e52445a892a3290e2d0aa4bc7ff26ad52563cd81a4a92350fca1e94911a664a8ca438d26a92305cc0ae85d112fd518e9489356a87750fca1d946329221ee46ae549196960744a488c62a927003404054918bae4a8c69b8d2d291f0ea41cb948d82b6330aa31d43f28c650ea956c171031a15fc0ae85d127b614f443f8889248a1ffc95681aea91715f49ce48eb81a223aaa31c1d128c62d0458b87b916a24a8ca2d8b4310061e141d4946990924b7aa31c1d103a61ee42bf815d28d231a4951876d28c64f52a40d291034951a60ae85d1290215fca345481952e2a9495194811531518e43f8889248a1ffc9ab8c5b1a4e2a640c68171035e0344a315489808e02f2461c09b1185520e07884c8a87750eca1e943f0f7e521c69c92a32905521e0c7934ea90b1a8c16d8242a4a71a7492954838f723582a40c3970752330aa1fd43f03a22bfc5f193bf175551fe9e084b2a77f173c0b8875f277d51f62d585faa8f7025412154798dea13ec262547780be4d82a33d2bd0f61512e02187caa88b0fc42e0543fa8962f9c5f28be315fe50f4a1f87bb17d150fe5ec85c50eda519ca1f8bab07961edc3788be109ba5112a3ac0d5035d51ce1e286f3242951c627d874aa8af0ee4a2b546f8f763572a36c5c50be551ae37884c0a8d305c4199807127ad512ea258be303a22f6457f857f17561ee45f49467a5462f6c9f988030cfa4f52a32c303019e0462a31d45927e6345c69a946187921bfc3db545f8cc24b82a2ec5750395516e9518b4327e62d02a2cc3b328af033c0da5455a5c21ec2a22d4450665514e1d681b2a8a305c40af818325521fac2cc924523f1513e324944d8d2e18a2a25c7bf17c951260389288a88f1e341c253f181a24fc4258544580e24d945ec544381a20452a20c0d1035d4f9e0c893e6a87f294c0e68baaa87b50f45a585831ab150f62bf857b169950ee3df8d58a87301c49b2543790c22052a1acaa1169634b46ac943380e217249b246f78df61bdc31454318c961032a10c7b10f661b3c1d29421096550be0c691f8a85b06340d84421884215daa15c0d1275150a629c939b08fd509e2e69221273614e2a12c0a707ea3df2a11c7851125508643d880b0365507e3af8161073a4192a0ec7f5248a21cc9fad3f5035d506e98c871508f550663278408a82f024405e5415882e13022cfc59f08f5504e0c681a4a8230b84919540f8de21ec2a06c45d1125502e3b5875aa813012420554078092193c207540581a206caa01c41526f15006207864b094503b607580ed004d08ae032822aa42313ec9084801900217ca9ffc76d0f61194e32987caa7fb13a42f953fb90f222929fcc53d0cfa4fde45085f2a7eb156425753f3875206449b953f18b4206ba9f7c4170a454fb62ed923aa7d701cc0bf53e98ae213229ddc0a7277510de1fa85cd086e14ea9f3c3b126914f960b98184a7c7012420653e18eb247da9efc17101a206049d7cb2b275d4f762ba81c4a7b3105406893d9275d4f6e953853ca7b3219c21a53d782be4a9c9eac5cf02be1d7c29e53ad8b0a1d742a583f3275a10ca9e9c5890ec6100c96653d188f64f3e43787faa79b05740bf53cb80b602029e4c3d127894f1e00b8162a78b1e343d953c389624f0643c8806a77f057c95453bd808600f425053bb8baa4a4443681a30b4211da9dcc04501794ede2ae88690869119623286e7098111f62d0847ca76b065c0e553b3807e02029d8c01d02c54ad695a8538a75f201443b8f28a75b15640c3469f8ab210ca25ec69f097a11a29d5c41709854ea620a84aea74f010c20553a5a52a0202231c4630b814e8e2c785faa7430124062539f82e206340d748eba51a06ba256c8eb09594e761fa853b08ea4e6e4378884a6a717341fa93530a754e660bc8026a72f193c20653958eba1aa43d0539388c213029c8c6d509654e3e2c78602a71b47d43928316a71716842575389a56a10ca9c3c88b10fd4e164d391f4a6d717540ae936aa70716342fd53818c8a10329bfc70f09594a9e9538180a6fb17642c385faa6f7194c0fb537988ba12b29bbc5cb26e14dd623084c2a6d70fd429d88890f9e4b9a985c4810b814b262ed85faa5871b4425652c196564b9a957c417089d4a7e4519370a53b021494ac03f0086151293fc0610aed49f620292cca4d31924325877f0ae2113a92cc04b0a9148b626886ad08ea12b4914c87310d547fe3b092949e53178c9b54f1d86be4b0278ac5d12539330e2f392ae9503174496148e78bde48b246dc529245123563b4930a91a7) (ReplayFast.packedGroup 6 0x341aa36c89f0af651b2ae3cc550f763142ae2ca930f762a3aae1c6792b83226c40f55bf899e2a22a6dc5eb0bde026c03280fc86b30584a6d435786b2156c1ab55bd8b220212addc09b05b2090aadcc02f23e9208634e8277104156de4d486b6a87b0234a1e4033806647d2adac44124b950f634a82a7062250f40ed55b380b256ca3a3c2e1048502b61888747015956ce32d82ab0622498c0ff55b18c0a181c35b54fd878e53f2ad7c41509aa12ba508ca131422009aa7ec1cd29f956b62ba87b10f6656ae33582e50411556e01e811d2ab556a634b86c2ab4f0174ac955a58dda106c26055a38bba118427d86bd080a1272ad0c4450c8a010c207544389a6510aacfc53d244e4c02a14c57d2851567632086490efd02660a88099004d566e7d6910904de468aab9c241048e025414e556d80861914222840ca2ef09ec02380c4a2cb09f42cc5133859a090a786c1e303c20794ab6917722660aa48b24f0b9e1a087410b82211e153c36786821f04263c62786d5731e195666889826b1f6d3c9e79380bea2df45bc8c0911f049646828b7d16f049a097c87f516fa21e094c8b755978d4651eaacad595223e3efc13091a0ab2b56547d9825f1f1956561358265221d456e1d381f922b5564e01f8084aaf7564cabd8f9f04ae3e22abdc25d2af5564e7e0912104aa460aac8d59104b209ac88055919f4e094c7c754f9876653e2ac7c213042e4422ac6c02100260312ac5d58b2b1a462412c8fc8ab1b096c1388fa0ab1747348bd825d1f7146a600c801b25d9449e8d4958b224e099c88c558b84be098c8e651a9a21646a4136919aab1319340fb53f98af64fe2ac3c2db040d5616053811aab07267419689a0ab0313e42fd557f9ee6094c7b7557d8156029455e557b84de43e2abcc047249d55de0fc83a7044a44da9fbd29127ed20ee444883b06a155d63518240aae708648765571860e07a483e556f82e648962c19224aadb55b415182b3227555b68ca82a1229555ae2e5815b2699166632681fc8457175405581a8835719ac11541a1834216640d5556982c6009c1f68544aacf12c4ab2c5950be5558e3da87b70ee64b82ab0d2ed25c253baaafc3cb26a15576024955b812202faaacc095017d555e3a684bb0e895556025804f0a89554e30d861f0e0955461cf81a6aa9f025c05f554d900e21e440285e701a21054447859b095d552e0e485bd0ae61322aa1d2cd2a864b3aaa4c3e30bfd1d5e76487590eae1ecaaa3c19703a9551696792cd02a6550e0268162aa8316b42d78386aa7f08c414a553d801602faa9dc0a709ca0452473d2012a72072c47385bd083a130aa9cc57302f6130c2338026aa6f131c26285730b7a072a943c589250d54d60ac9356aa6742cc150836aaa63162422b552f9f5e067c8cd552d84861a8c34e8748aa570aac84f5529876a12b2a93c04500921512256c6db082a117425687aca6a3544c9a853e1870e4f841c05351a6a21166a8981c9038e05ec22c5525a5da1edaa91c0db01c2009aa5bc047296d548604880f6aa3f4b84977c7b325de1ed2a5fc4ef297d4a863c692a0aa3b226c40a551b839a0f0c1f4551981ca03643845517832e071aa8ac8a326ed038e20e80e309855366a8a94d906820cf48405515a02a43041a3907ea5630e449585513832605e40e25437a86e0fdaa88c3c3038d543e0bc8cbcaa1b0e3c80b550b8cf201e4a84c7d311694e1618b8639270a20ba912c15b0b9648949825507807a02faa82c45d0961540e0b09064a553057c95455018b761ed29cec75906694e660bd9398a587138c22e841525854dfe271845d26fe4e72a7fc3c307420fa2a7ec0e5038d539e2ed94e6a9f7029c7ae54f982ba15fc0c68088a9ef05cc0b88baea9eb389436a8d94a9e70f1c07281c8a7bb4f742ff94f18aca159c3fb53dd8b5e16b41e593dd29df0f2c3d954ed8bca178c57754a38bb6528aa75c58d0a32180a9dbc5e3082a4edaa74c18d2691539e2898600a9cb03c40e354e3882a4e1aa43c15f290d538619683a9072246e2a6fd29310855376a3f81b6a9b71d7c83754298b9a0fd4a1454d9a02e0cec80654d7875a2d4a954c5cf255102260bb808926e54f7e20a93de910f14f4443834ea9ab3edc12a9172a9a716b43d954d1910e32e2a67c5670bfd5326a6494d1299e459c1358f9ca9a3092c130825f1f3d533e12982551f595326a6491091f0e096487b54c9a9923e1413290f8a99b092c131825f2305532e129825723455326127824d1f11531e12582611f5553160a7817c8c6b002c31a54c3809619440fb52ff8b8a4bfaa60c17101124d22a5fc073251152f62e6845d26a61c849ce53df80e64f7a255c4ab0f59111e2e6853c8877111c21d85768ccb19943318576a977171429e443789c610da5c4c57b0afe15f45c454b98b9a11ec9cd853ca96f1934a5b4845908a2222a5bc28f03ed52d60b98182a9670fd429d54b181a235428fbc75523ed52be1c29231070152b60068242a90f173ca4354ab8a0a1802a54c2810311529e1e094a584620e1a443c8871071528e288860099730e4465c546f82be4162a1fc17325e70cb41d5876926764bcc1ad543d904620b2a1dc18f0bae0e5c0d34d519eaa3b4c0868fdc9a9350fca1d943d1ab635440e98aa1169651bc2bc92bb1a92030c053816702b60e74a50c3e31ec9)))) (q (q (ReplayFast.packedGroup 6 0x10544478896ad3b012c0fa569b80965622b4cc09101e55a5e0a98338ad2b081410380690cdd5a4e2c38cb3272e587ab48c441252a1032b47c0a1048d165634e824488ff077c0f1829288f311e42ca847ead1b5a341d883a91b955a366f983b71b415a2e03688a6a70310fc9c056899a1a0c2c579568782a60e12b42c0cf0606045ab41c64d03e95a0634e86c2acff185c361561bac360ec41db8ab8acfb016c03f567b97420fd45c6567982e251022b0c5610b8159de308861d0d85508e2f39422aceb1a741205673812a0302b38c83706a159be30681f4acdb19440fa566b883a132225ec5eb082e12f2b34c23105d9599e04d82f2accb0f141f45663878a4852b30c6870d95597e1d695daacbb211c1b546bb8d7618a2b2dc31f07d1596635a80a908f559062809640acaf278c4f28026a7df11549f78452acab105c06e565380be020ab28c4c50992105c293564f844a0daab26c00b001a03ca8dec58d09fe4aaa8c4c45d01a206bc9e084ae8b3f165c2cf5179a222532c8b8436386c646248e2836523990d8e1b1918306c245e21b1c36706c646f2b25c3ef0a5e15da8c5c0b1016a009a223c83b088d3ede7db85371ec545ae8b58269049e462a8b5d1ad04ba45aab24d19d234e14dc82551d1a0b6471c29b91d08f97115c22886450f95591e02d803d0105591629485cd1121590e4aa8957004d4ad64a48947004d10c695a8430ac831bd4a0a54238322508a4b4c96712d2009ab1fc3cd2a2d533e0e381c90b5e533ab1ec50327551dc63b88334996b032465a45fd8a0e17f42b18567098658ee2de81c2a9671734a5955b3842e56ca954c75f25514cce2ea9332a7af15fc9eb548f82e6523a21bc57d086d4d4e2be9352a4d3190493453f9807e01fa2e2c5c527f1532e12594caa8b305dca2c54a78742529aa09c5cb2825561e3359586ab03176cac055ad80d256b2b1cc05d298944ce3519132a2ef02548bb56378082493aa79c1cd29e54f562bf93d483d7075c0f542c983c60b22252c2db0949587e2c3961ea7bb07449ee52758ee61dc497092bd0f6912f62969274813b170404e84bca45b11742e9922cab5f1174ad756358b0615fc51051dba3b647ac2398fc4935726ac35686b5136126ae50a86af135558ce2c385d9259958be1f8861f07de186c283962f098558c63c985c0ac5f03a438184c0a2b719d48ad50f58e061322799c6db13913c8636a86d11399229e7858f33114e43d410d8f2083cf079cabd826d2b210de61bc85c0a80b55cc14a4a0f87625012502ca0f099e13845024a0f941e1354501562d8a1251ae1f883ef28d5450e28d807e9e673c2c799910f0422450aa4cc3ed07de52620b4c7bf02d158ae2c58544ac534ddc9119304ac4f05c4912556982be056c4ab546f9dd608448065015a02a0d0c8064169a8de18a4ab483e1004a0ce44fc83db002607d41f6801b041626444f0832d0f7228b43b681690f660e442c585ad2292445496682130ef246eaab4d2a30f7228b2a37c6290026009400d833503ea264410589e128de271c0fc8301227643b419681e9067627e44d783a1227951be00980250042006c3dc8a2d0eda4a8c1e489f90f660cb42d681690b1655a20b4c92f00260094510876502d21d7ca37562587820fa2b11d049205a083c81c4467942e28341fa8a26844f025411340dd81ba119c26155a9ab521b0c34c87b0ac434a4446c931b0f414dfe20a85d50b0a0fd40ae853b26a621fc439937eac3f17642a24c5f814a029c62f43cf879e4f12540c57f15012a7eb0f8d1d019e2a7ab0fc0d501a22a523a3c09b0d461d1aa54c09529520f04920561d84663a4ab04d24105e13a6e005801501813a16b048e8504be09b474d4e859cf2099c74244118092192c2084eb98dde1ba43144ea59cc23ae429b8ea4ac372b4c1d48ac6ac330254a54561783ca078c1c456158eb618a242bc1d910ad584e09994769c7b017c03f4e399c7238f2b08c6170485583ea8e8676ac1b078c122861f004d582e00880c4ac133ac474982631cf9581e04a823eac0b191c4604e6f9cc639bc1318e64ac07199c1034e57ac06394c72b825f1c9d580eb018e7904ca39f2b01c26104d63a4aaedc1912691529602081f6a87b1f4c4094e818c2e1b1a724c24f287939062548aec846b16cc2d894a48467390410d8e7c840708d411982032bb6082a71cce391c92086c7404e39843a38e2b00cc0518260eac61d55ff92b657f63dd8962abf719ac10555f988960a2aafbd5a905e13a5e22580828407186c10180269c7b39e471e821f1d2d57d6333820aabe7017c02d82eeabe3199caf7c05f041557b634981daabd7040c0cf8a549c73088471c4e878cd6081a739c065040938ee71d8e871c7a084473c4e3b9c76083c10a8e389c7738ec10d8e72abcf579c6cd55e98f7e3662af3c7bb0f72365aaf2c6910d6d578e73e8e93041e3a2aaf0c05f0411577e02f82049d1b577caf08e73043a3a32af0c217041e3a02aefce791d2e084c74355ddabba31541d98cdeabbb0ee41da8c46a40f481c3d64c4d81a6033c62655db803618a2a6dc2d929b5576602b95cc8403015c10055d78d2a076a38dc71b2bab196433c55d380b20b0cae655d187560ec462355cf8cc217ac2f686970e621c02ae6c65f03fd572e2f585ed0d46198438555c981361c22683c4dd09e6) (q (ReplayFast.packedGroup 6 0x5e7e04d8246af3b0f440cb93c5242a15d43a381caaf375a0c14c924eaf330c0489f579780825e5632381f4af27026c11f57918eaa3b229fbc5d3014e4fdca1d578f8c62215c1fb885b10315db631f885b2ed95d2602d80812b37003407b516385520abc8b1545dab365d2204ec09d28b9599e120966704895e363528244aeb71374bad578b8982131420e80f2af1358ac3b25787808207d2bc2c21d00655e0e02c82ab03fd5e0602f8084ab375e04acd825f04c23f02acdd7811f6a09acacd578184da09bc1318facae935e04ba48f8704e2566aba4c2672e915e068888f8f04ca4482056c08b04d211cc056577fa11e403429b9084aefb19bc210435d8ed20d72995c6a504814abe27b92aea633117426980d309624cac98c567bacf62e52bbdc15102c55de62969778897b4d7425e97798a621d92bbbc76d24764e3c2d687390f6117f607385fd039e16ac2d784c32eeb15cc0e157738dea5cc2a0dc45d09a603442ea80a7031a06bcb808803100e21b43f3941aa2bb0ed40fc915caee31e343d85037868e0d2419d9037228e47dc89d576f801e002c19a861904155db60af83f8805700ac31684732ed710b41fb576986ee1c22bb3d2b3014e2f5abb2c51d271d1a9e3538242aec70574a6057618b1e17fc95c85ad0b86347c5eb876d0f660e949ee92a318ae345c1cb8b3f2ebf0574661572b8d121a0c97055a390e64914ad1568f8f7e2e7ab23c8072e5621e42a784b2a7e30344922887303660e943db86cf27e1588600c801f01e549f63b1858b24f917f60e785fca4d3164493454bb8af652eaa59c57d2965567e08e9646841b1a9cb4740c785ae0ddc063820d048d4c4e98a93128407078410154bd8ba2567a26bc4d7297955362eb9620aa731364aa644ad899a12b2a94c7692a5151460bc9538a60f05cc983536b8afe4daa9edc57f28a14dfe2bf93daa56713349595277ae1a49da268c4d126fd5d769438764aeb713cc2778e02ad4b1db4b52531787924c5c379831f293a1e2c3a486bd25d94fa69f487b6aeb31d543b2546d89ba5d64a36570181a25c04258575989ba06cababc6830832113abaac15f0b894e963f9841d27495d4e1c287550efd4ff635e874c9e53137406885811192105444f93fd10e63ca2ba8c17d08415d3e37993feae9b19443b2574b85325a0c149574984d23e22679ca8d00e633caba3c6490ec90c6e118831b053114ce299853106695d1637f9730ae871374a1957418f7e5cfe3dd8ba6ae7b487416a9564ae771efc3dd8e2aacd71184b3557398b16151ab9bc07726c94e2e00d802107de03cc26141b390e6491406881b5036615649c5573582e206d2b2ac5032ca95cce35a847aa88b14bca22573181d213f4b97c46109895cb627984dd1b7d569623084fb0945119629685eb08c213ecad28464880f101c2a2547988c251e2b63c85b1161568e06893f1a7e2156425954538322514aab2c46109ee50529fec807248a21e444f9565095d48462e393fc88cb568cb6343ff89f61184ad285eb082e119496b86bd07fe484296bc629245e4b5a9fac45d01a24fd2b95c807248a21e444f9566a8a7033ca295729827204dc3a652ff82be4bfaa9fc31b2a7d5c9e1d9818d26e5488e9119412a5b34b6495e572582ba14f2b89c0a32e255c8e008802302c55c8604b80c48a974b3c2a5858924b949d693a87b2ae3f095c853571d85ba0474149571b84de42eab8cc855103d4e5e2a29397259d5c5e025924eae2b227446256ed86365bb2b89c143029a032426584aeae230854aec570f82be30eab86c1e503c60e02b85c0e90dea232ab84c6c1064a0a72219c415099a10cab83c2f12e0b019410557038c961924966570190f6202c0d756f989ae105406a96f8adff4b14993537589fa4dd2b7ec6170d895beeb7d84ed09aa379ab7dcdd109b6375a1c1c69d07055be61d686d529b94e4620a9390adef05c490581aeadeb143c1fe849eade7576cb78d35b06d55976b2e889eaddf14540a656ed84620a4aa00d401093d5bae9238118a95752ac0d956e98a2a1282b73c51502915b9644a884cadc71ad43568d30941f064450756e1983e133461756df80ca03cab6ed527017d3d367a686f10a0a16ac2d684c10ae21ec2a01c4cd28055b6e93585c0880b1014b1956d98a361d32a0ec0d108ba50740d356d7914e2f4ab6ac51d0c054f4605393d126655b4e22e96c2ad9b034422e96ccada30354a1056bd882a4d4ab5cc4eb01525af4b5c56cf8d623dfab5fc58d2d6d103692e96bf08195b360da93c12d855b2e3538468ad93134c91056c7a45e1702b62d1d308e63ef2b61c4d3095d50ae272845d285532ce2c38cb2ad83163420b84ff08a15afe3258294ad7b045c3f48870996f139465b544b8b0e549cb4951bd89fe105c2c6944b23795aee3258641089d4dbe922936ead7313ac05486b108f552ae92381169e9b1bc428294ab1e9a17ea2f3c5e708ba03442699189035e15544488802ad6f13fc2fd4cb188ba5912044c17101124dcc19e8cb0ad6b088c149537988ba21cc449855526f15ace35f8651052d5ac6023966cad5f19bc105567f8c1a59fab18c6230c3e0fc4b1850f58c360fbc30f83f121e95ab600580c0ad57372c1d98d98ad5309dc36456a780b603cab52c3c929395a8e59b8075148d194e0278652ad431ccc3d8569f88ba) (ReplayFast.packedGroup 6 0x37140ae857f03021fac3f69245252206bc08293eaad872b143ae84cb11524df46e453f7981206345b8817100e6043c0848daf035e200c94893eb1b8a22a42a18dc91b6e5f7c65953eb8ba205740d14117822e4fda973c58f03a2180a690d2a32f9d045e97380c90eba2b14bf28dc91a4203c46b58117115313bc27497e6822f2dc46049377114622a44338b2b0fd24d146db80a7022e0bfc66e4d2196e237243ae8c09158a36fcb968d2126ee228c59597e902b25b0c6db854327d55b0e5b88c0926ee22a43f488a110da227c43980a708ba518cb6195af022a0fcc2098daf00da162422857e996e23024b96937711462cac43388a110da227c4398dbf0eba4d146db94632b5e0fcc6d785890a914d163ae8b710a8617749a2553589b24ea2973c75d25ce4fdc5628a8d2a6a368abf2c1d1257154d6b198cb302b20fcc2ec85872a6a1fe49458b2b1b7e2dc42fd84ff27d74fac6d75535981254d46594a8d832e2a32b64c6db0f5932de5b88413082e36bc2c28cb6a5171fec43787f910ce2dc460494631b6e150c6d7858500e6136494554638baa029cb6453f78ebe37129d6c76d27914b9e5628dc9275a5f846e293f71b4630245b885cb0b0617cc4518b2b07864ed40b792e6a7ef30245b8815d0b96160c2f9946311414eb66e48ac52fc230245b885cb0b0617cc4518b2b10ce1d74bf28da32fd24fdc6db8543268b36bc039934527594fde6048b710b064fdabf4cb710b0630242ee93f71b6d5f966e483c3276a15d4bf257e79b6e150c6d757e5a5425f3abf1d24528595f86bf084ef1b5d4cbe182932eafc313a4b96921d1b6d518ea318c08afbf056498046658cca1a32a0ec18d014e134ca0e57dda42636dabedd453251a50eaaa8c0a52aa15f661348f40afaf1d843b1926eac7f0394b1f4acd82e22b32beac6450efd5f4e30686612fa31d943bf57cf8f763732be6d7c92ef64a1a960d2c10ff15f2e6d192a31b995f262de85af0a1e100405b849eaf8b164422b57c1891a5572bb5c4bb0e0d5d9ebb383ad075e3152bb3cc49077233b2bb0c6512d39534e3b694d324755bf616087ab19a55bde318976aaa23197c34a82b72f81402e8c09153056a3fea804c1ff2b8219da803c18d01a25bda802c4d9200e1ce48029008a00f402c803842d1dcd4016771842d200953762ee83fd0939532e3dd8a66a7f7019416c82049a43148c2a185248127024c05f4d1d8032007c07b4d1b83ca078c1c541b7aa7206da3edcf7502023be2057c7db015d2bc6578907c97af097487b4af38c1a5bf2578d0a304aa3dd254fcb3f1a422a5657881d303a2352454a8c5717ae4df42ec817115e634745788d4926fa2f5c0e88c57031a05c40e98a950b0a01cc54f84f90fde346a68ec15b17ad2a7e54a80730b0a2a7cb7b4af39a324bac27f850b1a463474a0d8d1a95e34fb45788d1b167e4ae47a58d1f1a3215fc2e683f52eca4e3c54a850500e65d9c68e4af19a465d843dc8d248cc7500c2c085c727f5103e33186650872162c207471995e21c648ee870f23bd2bc68f091e50e4647a2571cae3299a532c8b34ae3a212448412890f8959b01c42bf920b2bb52b0620a84d901a253723e4c5d10f912ac626f95a2840300bc1008e4523e92a8615686de951b0744a884a798d6a1ab46ad4a61948e2bc456692a30f762bca523ca61151a074453c8a47159a4a8c579839d2f8a0edc5604a8d94c2163c56692a315e617fc2d685af0bb60e74be48a7907862b04523816702b62a3456683a1294e416c1da8ab0951b2a345718a611542030c05586b503d23dac2cc8f5eaf9329841ce858f0bfe170c56692a315e6291c56097c7876e5232b5ac6b51f81596e0c7839728760dac05196b4a6b70f1cb2d4393875a597c9ad8392af8b2984b27c5d729192b365608acd2c9e4ac453c564f9582291c5668a6102e64894a1f8af127ba2bca1c9c18f0726593abe1c785072a593a902c78524094fee9fd85f2ad47118c3145591a52e1e249ff552b8c321d92a49c58f0eda1dfa933c6bd0c5147ce12183c1048922ee93388ba99e71db43db47c585b21f1256cd1f319e601dc0388ad8a3e75a8c5c351c188da10a41fb44f58e2612a427a51178ace42f2854c341068a423a1b0d0a9219a0d841b390a6a1530d841b290a8a22b1b0425050bda4e2082c0348576a06b40d485e952b1fc140d681a82b10586424a81acfdd055a3f6a816c71f0e5e1ca48f94f71802a524a1a4c34920264034107900e86930d24840819f1edd0d2619f819f1eea083c7b8433fa166083c84b433b867e4704ac883490676416219fc33f205a44941a29114a05b0cf41a59116867f40b4817833f206956468e09055068641928e0c34d068e0d048e0557b802a003403f543daaf65644138825b1f09209e38a95e4889b113404347df806250f403c40d7811e3d3c06b87df104d5f060ff800503b55efeaae955b08a15ef62df81caaf77073ca7553838a324e0a974c58525d15ee62e384e926e153961e394e4af6f016ca9041938326070abdac88129655ece0af888127a94fd64399245031a4fd22fec5070bf94fbebd693ef0a4d5ec620c8454af5f193c9f157ad8b22163c29357ab802e007407b57a9801a5ea2a81c75f2a055ea604d974aaf4f05dc97957a587aa4522a1ed43d03d55e8e36681f50c8e1152bd0c39d1811))) (q (ReplayFast.packedGroup 6 0x5702a60c18d2981595e0af94d1a9a24f522a8c55125ed52d60af815b17c5310e62194b4ab87171c2f953198db64c62ae0d22517d154569548d5caa03190439886c4a97b015421680792a1219ea363c6970e6a1b1a9c0c48d270151f632293e2a49304ec24680c2a443196c10c86792b824922852d47d214a09741289221297a41f40f78f748d63086435854bd87c251f2358c65b085a00c431b978f10ae1ac4ae1547d8d5248849dd8f732887011ca0ac249249d4dee027824926f54296910907b04925c5c910907b04924044927800f045a07f48578611068a0cd485253f7849258da9f5c05d00fd4fa600a80bca78b025c05e52218d524ecc131825707c2428a7b9d2211ef23dcc12d8f7ea77741ec845825b21014ece9d9826d2e3d4ece855825321a94e9645888b52eda1f4c03d53958cb640229c1cae7015629929b5c77f255f1dac19a4dc99b924abc9a2d34520f609ac853534584b209548404dc9a416372299fd33f015202ac519533f948602945844dc99b920f8491053318ca24c7612481fca55f0f846e45221a44242ac12c90d4a44309c412e90a69b933734910928b049216646e4528ba5163dcc1258f6ea5170984127907aa44337346e490a31eea095483e920b84921662803d6c70cf5373612480c29b9309246e280c31b7d37166e2826904ba428a6e2d0ab049e42ea6dfcf751efe09447b94db78b1a13fca3e94149b5f401ca594da3a73215da6b5c41508ba5c4c9104d2181521ad423c41b782ee1da41db81b68967105426c84b298ff16dc9ff4c0988ba59625b8c76d263922a63b695910efd14ee0ae853a822f045c6e2875f022e37146048b7102ba15fc4548dc90bae14f46908889292e368a454c8a90bb636dc2d785ad18122dc408b8dc502ba14a42eb811518fe482c6e685e50f0653ac9c78daf0996141ca598dbf10fe117443988932916500c0c796e30db6368ca538d6aa41730245b8815d022a4ffca75938f0d9e36bc28394b31b7e401e43f8873280531fe0e98114958b1db49e249e383a648ea454c115270636bc08b8dc516e230242c785ff0bf6073c2898c7f1b6e05c49b54117822a045c3a8c1d3257112f607293512a4e4a540a14117822e16b425e8dc8822f2dc46048dc90a5a175c08b8db70f7637342c58d210eda368cb1484e1099e36bc6df935d02de489208bcdc9022e16ec25ec4bd18fe1eec6e6876d29dd12f65b88c0908ef160ca2d411796e230240ad97a11b9214b42eb811709964ddcb1488a11b464a444689413031631fc2f785c10f1a5f3a08bd7a116e230246e485d70f763734951876d1b4658a498287850fea1ffc92288e3022e36fc26a8daf0a864e54a6e4117822a2dc4ba28d6b2cbe31fc0e683cb29de039c2df81c6822b278c4f28ac5022a132c08b937d1b925f8427784e92e5a22a46d78db708c2105cab283fd0b124a1c2ee94dd255e114424f86490d2e198494a805b012218a4b2b8751029e12f208bc11718122dc46e285d102ba15fc29e88890ffe11dc6e487bb26ae5f2a3f7c5d12e4911de08a84cb022e2b145b88c0925ce4df463f92ad1b8910760ad83f3a67e068208ac3f318122dc456281150bb64cc420e8dbf242636bc039923b03a2401c63f441d8bb613e408b8ac516e230249be86011b8a07449568c7e822b302420e8da3031e0fcc08b8b71158a36dc05387ef1b8a11dc90587f50ff649143f381152fca032463f8cdd2692597c9f38dbf074a35ac6e686ff242f54049f4520b9812029ca1d47ef82ba15fca5e441d8fde0fcc5b8841d18fe05c4998928b2416485a945cac516e201cc945533196e21614945d2131b5d485e1f98c09158a2dc408b92ad1b8a17642c3818d02e251040d78dbf019213e490e93a524711fbe6048ac516e2107463f818d02e236dc90b8daf0b0a01cc3f78b7102b6302290bc41d18fe2b146db8c0916e2045c9568dc507e617642c3847719ba5adc6df4cdd814e4fd43f09442996f17642c396b688ef2dc4562807119b910761f9811718122dc40e88cbd02de10749988dc4883b5f941f9cc0916e237242e596291a42368a0d1c015017d045e6048b71158a1d7408b8c7f02e206349fb841d00e636bc23b8dc90b964ddc44f88a1248a4a444369441035e36fc0648101243a4fac0d181a71b6e37140ac85890a920fcc3cf847888ef2b145b8841d00e636bc03693f7022e31fc3ae97dd181206345b880a708ee37140ae857f11b64fac1f987f52d824fd46df44779812029c2ea818d16e205c4b198cb307e605649dd930110061fec94581af10de36fc064847708b6486220ed3f71812045c63f818d16e205c43ae8ac52d86371420e8db70baa029c9a2963319660fcc0ac93bb2602200c43287ed0ff64a2c0d7818110de36fc064858508ee32dc6d7845b242d4d16604841d1b6e17549fb811718fe2dc40b892891b911076562811718fe4fdcb618dc516e205c43ae8c090a8636bc2c2841d0302056465993451b92219ca8a441d958a045c63f93f72d8637143ae8543181206345b881710fd62cac92288a3288206bc9bb8dbf0192372491c84f9196610749d987f2ad8730240c68b7102e217440ae857f03021fac3f68b2b248a4a4433e88a328824fac980853b26ee36fc0518db707e6372423085db09f2127a9fbcc09022e31fc0c68b7102e21d7456293f72d86) (q (ReplayFast.packedGroup 6 0x4bfc157807718b9115e2c5859106662a7c59f8d191a3e01dc3af82ae86cb115c0c3876d066626941b2899b1332348c68a92a31a2e22a454b94ef2562315a54bc6eb167e26644cd876d0bda16b42df8789252e1dfc3ae91ff1a3e48fca6848a987220cb495193ff19e65644454878907aa0f6c1168ec9114a563c8dd49a58bda3a1c63f969486cb061c3b692a106ca0e940c383d507ba0f6c1e589a4952b07e445249a5934a2d046938c5907221e14aed8191212e200c4249532934b0ccc0fc909721261e743cd909d214216643bc9079043a426a452c32d0722452476489a5153a1d5481d90ef069a45621b2c457030e0ccc6798ac52aea2b143ab83651a5e26b469c4365958a1d5c3b687b30f1216fc2d68cf30d9e17b41b289a3134234ec5a186f10dd64a5c95e8b711a6a47fc328875d114a34dc54c82af064e5a2a1b2cac50eae2a541b28391229246e4159917486cb2b143ab876d0f6616fc2d68cf30d9e17b4ac183651682267c69886f10dd62dc469591ff114a352454b832707d10d960fc83a7226e0d948a64a95958a0e8a440c1f92e59115e0c385ed06662a6c1808a950b6e1e24440877b2d2a115c1f08b44935b07e4ba244579536061c54a87890e1a4a8c2f685b711021decb4a89ad0ef23b242df876d06662d1c19483e716921fdc0e38573025e049c22b87bf1a5e34e48ad8d429693061c95187bf1a5e34e4a708c64935b0f6c5a34881830e4a8c54a87891d9216dc54d85ed110233cc1ea83db168e5a54102858b001618d4927833a910326b40c392a3152a1e243c585ad15361db41998e870f5e22043bf866102d2191496687bf1a5e356469c81f90ebe0e9c8af4881830e4a8c76483330602162c6a494f10f7e34bc4408d3918ca0f84a7049ad8f7e26b254aca9b0e1a061c951876d06664ffc3d98e872aea0f541ed8b470c221864298861d03fa1c1454a88cf0662005c0078155169256f43be88a696931dfc9ae868c952b0ccc180818725461efc6978a951a712d1e1998301030e2d163df8880952b07e454a4a9b8f7e2a7a54ad131227a0d9489d4a3985ca3a1a440d2a31d9234e4697832d03f244ea157c15f110252ea0c3c2af196e163c1998a95010e2d443dc8187271e4ae42ff81670b86176c51c934315362f745ef8be3296a5ed254dd34314a7056c7754a3995fe2d3c5a38b45169628e428280a70afa0fd499092b31691061e0e88d491ac24df495d85050996061c58b8aff168e2d2451c932119b9061e9a1818718ba34fc6a08bdd19ba2a6a0c3c0c3030e2f645ef8be114a62eaca7b8415076e5b320c3c1871a52316454b8cdd1a55061e2c285e50ed205cc0c387eb248a50bc6308a6b082a317c71a888a96a3351c5a88be91a6616140b994352a2a5f946344a958b1e074c5e0938f2eca4ae42838a951a8e2d446a78d631aba355c2688be8952b074c9c785070996278c2d797650b1e2f043c187b91a9a045c6a28d61169e3554a7e9529152934f60b992e8996f0abc69e8cb71aa64ae40e887b91ac3045c5f38b4f18ce356e1db97dc9aa734f43dc8117169e521c6ad4cb79a7a484c6a78be916a2056c6b18cb71a92059ca7580c329f62a9265bcb511a6605cc5f492b9196e074c0e88d57154a506c6344d3d9e964bac2ec8d48896306342bf9762855f12c415787bb1a650abe25882af0f762d42157c4b1055e160c0b98d3d18d250d45f44d3d8f7612c2157c4b10f760aba692c583291d0abe6998b51055e34f24d9c58307ff05cc99242af866634cc6a98d2503f22d444d983c3032e1efc6b183ff154a073419395172ebe424c84c82a3055e42443a3909e87ff17240b989b3136a50e4a2494bf2a2a353c26e8d470bba0ffa6a9c3330f7634cc4da89b316a235840b98d49039a2fa46a98aa487ff0ffc6ab4d619a662d446b08d3dab8234f26b0cb511a6605cc0cb963f29ca2a946ab85c909ba51226a9c0710b9655bc94494391a7a13cc26e8d4f032e358c6ab84658bba1192258c333135a34bc4d78d61169a537c6329659074a0ed41d587ab153e34e40cb94fd15461ee40388d5f063e2f942eb815b073a521c0bf934d1ab21fac3f685a10b1621cc94881a1014e352c2ee84651aa65f7c1f197e7276a05ec25881031e564fe482544b19fd6044425857e78b1614b42f780c9037612d420984150aee350c3ba8542afbf543ca8b80c901da12c494a81111df159666b094df18ca2d344d789ad066659641e181972fbe53f455180712fce543ca8b80ed17ca056c80c803f1dfd5f9e1998b4d154601c41f18be502b60e7482d8f392fc34fe401f93c6afbf0f0c2f78d2f169a05cc1998a9f03f2235441f867d27aa3564296858b2d2a5f7c1f1914d073a2f92befc3c32131537ea6f8d2ea5ef0cb40c8839125ed537e5a683b72fba2f92a2bc17311aa537ca2b57dd8bae0e74a46460b8c163d3abe7c19125eb4bd41ab57cba5264fcabd0c1c9038e15d42df94eeaebf081c73982050c36002c22c5745865a5cb61d3914aac4b0c7cb125725804200940ce9444ae3f3b1c7c5821b1f5d50e62749438ae2701c49a6556782de53ca9a0c5cb268152460388be50bae056ca4848a58b0601c417f84dd01a604643f087e710e62294ab356e38ba25d7ab61c5d528394be619692f8ad6f1d8c95e5659969a34bc69c8d6102e64bcc5f255c182e6) (ReplayFast.packedGroup 6 0x52626a9c5250fe5286e0398aae94330634963932693b34f244224929925227624a9c5e90b1e592a494c9531432521c49449f1a7664eea4a9c9d912a6287450d89290f7655bc4f84a1d87da004c01281632c3d27c650e92a313e1353e31186270c26187c30d81689a9b15f43af8f149a8f16dc2d885769a8b02dc6a1c07d029935066a0826104aa45a26a0cfaf04963e82371c0d11b1d1b8637086070dc534fe2e59628968f05c45a34d3b87421b2269cc0ab014a2ba269bc139018534d63af97548d771afc35d4d23919a21544144c57882a0fd491649b38ca25d6231ac3dd1366067e9f68d350c6a067c69183c70796315c69b92b90f72364a69bc5290c6a0f2c1e38d23033e34d462b87870bca173c69b8ab51afe36149c78bf909fe063c1cb8d8d08ba224c3fa93329a6f0f2c1e38d23033e18d469a87b918af2adc62b8d9b1b02361c294938f0f0a173c27586ad17f613fc0c780a71b1e178c22e889318c134d631a8d23078e0f2c69a8d37156e48ec5fd85db1b0e236c5b14d379a6a18d40cf8d23078e1ee455a923b17f2176c6c288db16c134d695c819f078e0f2c6c987b91b2918d61e183c7079635ec0cf87b91af1067e0cf83c3078e331c5aa8d2307860f1c0cf8aa9136607447a58d6f00ea4ae46ba94a31ae235940b986351a6715f495394b28c6b05745f6419f9366067c28292e6833f26cc0e88635033d2ab60818eba8c6b16bc91d419f936607447a58d23078e0f541ed92b929460f0c1e5819f0386159c2ba817902ce2ab400686351a5f5e54696d66d0efd2ab655680871a5a34ba698c15f1ddd34be75d8ef91dfa3bacaf58ed29a5b02fc0238635866253620cfc9b303a23d2c69183c7010e0f5495c94a307962ab431a8d2d001a0244205819e9a5b34b407b4635af5618d4acd81649a5b4ae4005840b010e18d405f8aad033f3c0475d8efd1dd6067c695cbef17e20fd45fa4aad9a322b6451d857f1559349e04896ad2a412abe20a83f508ba10cc99b84ae955b2a9c55b8a55147629845558aad29da2abc0b987870ed2063c29485d12d3d236e0c7858507ea029c0ae88da9a333464596807319913466038807516ad345e6b48d191b3126ce1e383cb1a2e349c69589b317f534ae69383c3078e2fb24d9cd27078e2c041e38d231a4e29541e38d2717d60f1c3b48d2b13662f0a695c3a50fd620f46324d298ebe221a693c3c3078e0f2c69387bb1ad9345e1e38b5f07860f1c6bb8d690796345a691c3c3078e0f2c6918d291a5635a46bb8d179a2e3662695cd29039a0f1c1e585fd1a5634b40b997651b3636342f287692572364c5fc94eb29ce14a42bf815d1afe3614a7194b29a5b5d9408b455d8bc61572695c5fd1a5207341e383cb111a1ee4a738d8f18ae34ac2688d869a5753ac6c04c57a5723652446c7b917f5157626684150a5217341fa888d11161574436886310f2315a694c3cb078e2d8c6918b5f039a1ee4bb28b609a470f2c1e383c31a46349c3dd8bfa9a4f349c3dd8173244a35ea693c7bb16c5348e0e683c7079635b43de8117064e0f0c6b283d5198a2d4c5f5838f031e172cab590b32c5201b410a84cb029639cc84b4d1f831e4cec22e96e49a332d7c68bd43f17ed3456787821521dd3376a5782430c3a0cd265dc1e303c203941e3831d05d532de078947898cf00340fb4c6582e647ea631c4d319b93186435847a98bb3914adc4c5b8a0a180a62cc1712835315e219806d1ad514ee2e88585271214ea5f0c1cf2ec92f6e3c18bd98ed20ed42564bab882a1b44068947f28812d46282938e8f4b17540c685e508ba134c8c494412e02155440187a511212d3e2c28f0287e7029c1f94b4d81a2136420a8171275e4ba259fc5d308ba134c9fa80a7283a21ac59f4b49814e3d525a3c58500e64f625a2c5d126112d0e0de80f8968356b43e3c7c72ef910c62be83f5099a1054218499b831a033c4cd4b3f8f3a11ea58bc18d1501167e2cf87a095470044b919692953f0e94bee41b1831a504c94681b090974cec0b0884b110652ca54ed20307152a6e0bb92f695331d34a27874a83034b140c04a9782e6235254accbb05e126a61d8948c934326a40f5499d80625bda4cdc303014e52aa4ccc68727f922a60b18544908b006c012817d2c951d5e3af96568df306bc44f85530be50abe3b68cf328be1eca0c3c1870eda0abc1e487b30b7e33cc37c83cf0eae5a94454884513321efc5a68d2f065a266c63294e107520f848ca87290e5a4714a8091c293370e4419994fd29222a8a4cccd5f169e34c4ab78be6915321140c3876d055e0f3c69c87bf2d4a34ea422c845030e1db415783cf06660f24b5283a319e61ecca6987570f120f9c0e98d491336266419688a907224ac4535830b232526662c7876d133a267c4cc499b8b1e1db41e789a313422666beb926f0efe1914b1948a99a6234ec9588c66908b4f740c342af830e0abc2c789a50be22a7c19992a327ba0e8c4228bd9152a2f6a422c8451682349c62c88a5875a5f72422c1f9114a2d0c62d845787665f721b2d13d1fd60ad48b34357a3fe1dfa157c18706660d9422b858b1a9253c495182af16862d0458b8785074e0cb41c881f92f9d0abe951858b055e34bc69c8d5903f20e9c19693d5108a0d5a157c58b1a9253c495188a90ebe0aba454cd3718c64ac469642af8b22))))) (q (q (q (ReplayFast.packedGroup 6 0x184c2f8861f0c3605a47708ee312520fb447a81872bfa1eec4d8897d126e0e7c0ad922326ed03f6770892907da008400d80fd25463ba447a8515064e061c3dd89b1139a25f44cb80d505f23fba774c5f12546186c30f86230c4e184c0b48ee38f7628c2770c9290c3e186c00d81cd2c7e08249d6870b0786188c31386130be2187c30d81690f7626c44e68a310a2a0c9c86d9163216d3b763dd89e89db707e48074ed982e20634a3a4ed58b06056c99346f98b96063426e80d12c8e568c37c4d858c3e188c313861b0c2617c40b44d5383a6539a504d17f22da097c87e49b993e2061a4c1c1cf29ce4ae423349818baa4f4248bc98d122d23d628a80b9222914e628686c129b90ce6b0f94c32c6506be0c896f8822b24a447a81af09ba3d5407f853906be0fb4009861f0042186c00d811501020ce4492891700ea15e412380f70412246c06982ff1dc63b6476b8edb0a4a0adc3a0900486730d7c29c88f51eaa06bc08a89810eda17b4b2580ff0026006c040892909ba188c01280210c2626342bc80f70ef60ce44c181f501a63b5476e83431dd1260e4c19433137126360398071131926060b788f501fe004c00d8115010224a40d784dd1eaa1db42f6853906be188c29780250c36445c19c817d079617244c08925122e247c03a832d0af2220448d4981a89252fc4c641159eaa1db42f685912c9623d407f8d530a7224a40d7861f0c46189c30d86131302137407f861f0c46189c30d861302d2264ca198114835f3d543b688f501fe14e4494861f0c46189c1f7861b0c2606bca778a090b22351c6c28d538b220fb400983ef0d164fac22a4a098a7223d407f8f55125206bc1e589e1125e004c010801b0102282426c80730af203dc4e380d3074e3b822bcd6a51aa506be497876d0bda25e40c880d102e206bc4028b2b108a15e499289909eab24a429c88f51ed21eec7aa892e9ed324dc51684dd1a7e258a78ac1912cf123d629c89291e2a277447a8937121a28b44b196291363135426d8a0d1aaa28c24c0c169126524fe009802502c63eba47ac53911ea2774009802502c63ebc4c095692c6a24fc4f08a2112b60cb41c78d28930300941af86230672004c0b18faf0c3e189c010861b0c26006c48f892b121e0cb40b0816912665a9419382470412246c8249041054240e249fc0250026058c7d7853911ea55a47b4802506be188c19c80130c3e189c010861b0c26006c95a832d130224ec0b483cb041624fc0fa89b12c453ebe3b685ed07da162c2a285ad29de21127b4c013004a058c494853911ea277498296290ff2135426d84cf1656220c6928faf27aa3da27d7c3ed0b1615142ee89d49ed328946aa8a0691eb1db41f68013004a23c448488f30b06063c47a94ef0b5a058c9a7962b14c123d6478890911e6589c47a4f158f763c5429c8f5592b650fc4f04f4784160bca78ac5391e071eec4974f0182d228c2725c16912bd38d630f86230c4e186c3098d7f82d225ea0f3c18703ce50f26a0c7bb12f92d266a0910b21f6093c7c54801900250b24d8c61b0036082c1af861f00420c9c18e83211326091c4e49577136127762e485d712b5225e3d08711158116960688b488a7324a400980250042006c29c8a1d1c6a16944ba964325ce4f740e8818f09961e14513923b13ba16bc1cb8d7f14c25eeca7e8a072a52270a2d2c9290a7238d4725845d08d6004c50e802502ca17a41af85e3004214a42e685a503a2074c49d80bf11ea063c0ae84d3014e4c047b487f50bee224c3c097248b4b38d42e68529125214e4725845d0bc64e3c780893b031e05743c283970b4a225c3ff8883266652cc47a851912dd3c064948539271e132c71a8e4b002600941f6802100364f743c28f01256a258c1d58f0317c235ac4798081129e0fd403995290c6a3d1a781c9630f72257a780c7850b9a14a422e85e3031e0574a4b85a49c97117450e85e31256243c48985290b9a063c9ee8785126e247c427c5a50756213c96f4e358a7228747808e35124e392c4894f0192ea284c725c1d127d938d61af8e4b0bb648ec0e88e349c9715fc4a8818f260e2752508d2c126ad14e64948a11143a392c29c892b11e2243c2e78397283914e67258a1d004a00840d6835f033a11740c885e90a5e3c0c3c296311e02170c6b585e7120a298426685389e0706b46cd4f01804200940d6835f033a064429787852c62170c2f38ed392161ee44864e4b943a06b40e9976529d6366c3c28e4b125624cc49289370da2315a725ce4b1da5366e2c785e91b353b4e4b18a27146213445064e4b88ba06442f193e71006201cb228879144a4b0c50345e782e2179a508c1ad06be24a45088e358bb6163c2f4852f004a00840ce96311b371db44224a119b36064400980250042006c4938171288228744a8880314220e5c2eb815d2901366e009861f004a0084309801b1b36249c4838d8f2eca4ae40b289510d8628441cb815d162e1e648104d9b8bb6064491d81d324262874479890514c20e5c6a64d8f83a6241a29cc5d30a520fd42be942310d621fc23a87990a71363630d861302d136160b48a2a9aff03fc2f1846b08ba175499980a7017e1fd472588929af70cb482a4d6b8a2e5262454c3ed002600942c585dd1151358e6ab9213141535864838d571215356626795c29aaf163c95d4d558a36) (ReplayFast.packedGroup 6 0x241477a807711f11be64f1818d0bc6117437c8803285e23fa37cc7832c8906de00980fd004a28740b2858f0bf6132c00d81cf0042278c07a8929036e2cfc2e8818d124e05c40ae92ad2882200c9489494836f24a4068818d0f4603f430f861b1aae484c38086f9124a15f40db891e8df303442bf815d27be3f643688d628cc703f408a894d143a27d44bf89228b3b06d46ab89c081fb03f408a89f90b3a4a8c516459d81fa073c4bc895b125e16743d597dc8b3b03f40e7897912b61e0c4f084ab876e1da4903942e839f073c255866327ba3b4c009802103a248ec2ed80bf2572198c012859d142a257c51280a7126605940ae8f5c8b3b184c30f866303a248ec2ed86c30026008405f93dd0f72167495b89628cc735ac6ab81151252004c01280210036074497392b90996198c479894d12a2253cb218a8d0afa032450d890e8cc7074495c80130042355c05f8d6b022a0fb433189ed120627aca1289f48cc7074491d85c325ce132c95c858f1ad6355c49480130c460094309801b197e02040b287650efe19cc3318927124a24ac3af84308cc7056c3318907120a5af45304663931a3baa255c1cf01fa04540098025003627e4484892f12b612ac1d08163073a056c4c8807f00e23bba255c0fd039e2424255895b135e02940098021017a24bc012839f02c6056ca5044ab81fa04544fc892f0786065c0e7890900260094010801b038e03dc37c84ab0cc51be60e780210036045407e89f90786065c0e380f7125e4a8c48480130c3e009430d870126b60e84331c95b017a058c4d780a502b63d72255c61b00360c641059668839f03f408a89290c3e186c00d81cf13f2065c1e192a329fa28b44f089c70e16082436d915d1321073e2c781cf178212ac2ce81cf0c26187c2c78bc117c21b0c08a892907da186c9ee8a010e0228c4a7589832c7e3c8435691f08b3b4f7450b44ab8b1e073c5e08be1022a24a430f861b0f461c0425587b9142912ae0e78be1095658fc37c44ab97c216740da866309561be63dc89fc8cc71ee44e4459d89964b9a255c1cf0c26187c2c78bc117c21b0cbdd84ab0f722792255c3b509561e0ca9444ab94160f0c35691ec836b1b4479940fd925203f437c81b509561eec2ce8663275a171c2678d55141a160449b89e912c64dc40ad8c428cc716749d685f10c3e188c313861b0c263c022cec1150026006c50089230796073467997a12a3203940d58989137a554c6aa832713d6021498f44ab822a27b425593ad142d12ae08a89ed032e24a430f861b0f4653f438589c10db6065c0e683c329fa43744e083b513a906d607e85f10c3e188c313861b0c26198c0da8169142906d633185f10c3e188c313861b0c2605a40da8115254627f20dac9291c6a36145188933099e171c2f1858302e24dc444f924511ca045c1db91f90ed206d42ce85a30956222a331c6f901fa24a400980250042006c6aa866312e225bc2c08d5911462cac4b489131a4a24ea331c929022a03f437c8d55140a198c6aa879f0b02267c4f68d5911462cac4918ed51299267e2c0899f1ab2227c4518873165656bc06480d51346246c19389dc93470c9c4d189dd87820bcc30d801b0415268e76a8944933f16044d1479f9406171c3cf46639aaa281449486cf133e25c4331896e933f35544cf8a030b0228144d1c5f113ba254449385f311462cac76a499f8d9e355450289290b8e198c3cfc92526e2228c5958ed5129d1be607e81151252268c3cf8d7f0df225b43dd899e8df34a8c36789290df235026bfc7bb1afe25b4b31897c9aff267cb318a17167e57f24cfc4dd13da28043b693f1113e5ee4491479f81fa1e7a4a0c59108a91e7e2e489291346137408a894113da2534491858326e22284948886d0cfa1e7c4fa893f0f7628024a0d3ad1252268c76e93ad0b9213749b888a10cfa25049ea899e8f3f1174053815d0fde11ec3cf81a0933f1eec51349418b9213749b888a31656228443683c3128230244a88d2513a925061f680130c4600940b183352c564bf41d089411a4a267a1c2c3350709268e08a8ee1120503f66bf80fd13463b8695187bb12191be637c95fc9c9716b42d794a69aff35fc72589a3275a3b763dd89369c9724a4454892b002600940b2890f01fa17c4010801b01ea244c0ea80d102c23f526bfce4b125222a44d18d7f1dc24eb476e4ee18b0613742f889dd0be6228c595889f0bc6004c0128021003605cc6929643129e14a420a93ad11161da44b14e4b8b0624a426e85f11dd227742f988a31656361408b8173264a264a6bfc0fd0be224a430f86230c4e186c30989dd11523b847748d7f0b0613742f889dd0be6227c922861f0c46189c30d861302e251040c68e4a9dc3160c26e85f3113e4914009802502ca17c40ea801b01023b840b894411e5206344a74ee192de24ec4ba80731dc138d62f88e34934717c408a861f0c46189c30d8613132e03f408a8ee913d6268c4a64ee98a1a52624d1c9a312053b860ae8eea9347248c2e588c911462cac03988a9279a27d207ec11512520fb4009802501fa248c7708d5511ea14544f589a3129a22a426a839f26ee05944fa88a102ba4a4480e9413039a25b2770c0fd022a17c430f86230c4e186c309899693630f24679499782d227f21e7c5dd2c5503f607e89970eda0f3a4cbc6230c4e)) (q (ReplayFast.packedGroup 6 0x51a578c0412f35291e32d97828cf318cc109865b0cf128c62258086944f190439d868c944b0ab4b884a1b8cc2286a500c42d1401286e298852f0c82513250bc055020e01e22dac297030d102e2da852d0b52500420545618abe158250ac2dd168513d6084846d09e9284e1268fc0941b28345098f9d04b63eb2509c27104ba459a506cfb522e209648d149cd939a0984134824f220127364e68f8f04963e9a4e6c25104c63e124e4d25d2ec24b324e3c6492ef1270e306860f0e0503ce00d802101e527062be92f0933713ac4cd49bf802e007407949bd8e064a0c7a8495383d6241c8eb487d8d2a0adc04695d924c2076a1bcc37b06f113d64ee84290fae21f427a49459f6e3ec248dd28b15e123ee47d91b30e4246d247dc7110e2e46c2300c197288d138e20494192fa9127e24f80810c0214241f883ef0042006c27189cd0de2132467983cb01e5180624f897d139a138e27187bb138d138e24f80810a0a138c0e9860091b7020428292cb0c03074449d44e381022d4424fc0811426138c4e084f90bb618040408a1309c6270427c83ed07e2176c24f83ef2472283408f93dd1275138e50a8a0d14261db44a988db137e138c50e89c291b702041f683f100424864b6081bb024a5a9a271ca0d1426272435686130c3e11ac361808107da138c1fa91ef0a0e23ec95189bd128a236c48d4a1593921ab4309861f08d61b0c509808107da004c01092b9271e270c28384ff128a02fc47d89bf014e0fd47e54a0d94262724040801307e2187c1f780210c36184c00d8703131a262426080f311f613e44e081d10d8628344a24a139a9e2722506c0bf256d0fe621683f8941707a46874a078aea445a06bc2bd01ad28160e6955e940725f498b4a0180625e3a4f6c0372ed927ae04897a889af105426b490b8076242a13cc2790f491be62e986f893d3143c6a244318b9a10c24f2c3cb2f41277631b91c093ab0984bc243fb8c7e0fea047c251011d26d613e9252833f07440cf49af8d2e54024d5c1232f811fbe2bf87ee93470104bc0499f85be5da249dc3f11275263687a8080931358bc0404983808259b21c1c27f0705028605096ca8d4f0284353497f8bba49f24bed46b010125eeb16808092eb02049894127824e5c724b8c3092d7125be2f1937889af15f426b49698ba65cca4a8c5cd2915253e05c970892774e2c04049338bba5bd2497c5d9289524ae025816287f700ec1fd4929a51a4cca493d7970299249628692be9003172c400491f831a554248bc03d282d243ea2e890e922740fc12a8f62921f0a740c3490d807a025409a80bc921718fca1b81ea87a718d41e949098092104424c95312861241e31c91f4811f0a9404795ec920b364c5b09487022d240e13182691edd101e2ee840691ff343c3dc8d1091f323e447f910d042e44a247fc213041e46ba47cd1612282087487948f38d3a48f23d2c1fd249e183c00682448f3f18e4adc46f989a63022331c2e12b9116962d2909f054e42422d2c2ad054242b22cbd09721660ab486b45518786039ca8b4467aa260cc486141cf871e0cb41d4819102ee5234a6085970aa106de14f82071101059618e83e8822b3d947b1825f1ebd03f639f860281030fb40098623004a184c0e780fd010224ec08a8d571ad625c44b78a1d12ea0fd40b587650ebe058483941158102073c08a896d12f64a8c3dc897c8103020433180fd12524a8c4b1818d036e05946ab8d6b142e1be45068415231224340dac1d32ec905960408663254628c407e81b712c624a430f86230c2605940da83a12476278c4da86c5143a1d941f2890d0d5e0c24513875f236d06de0bb89e882cb198c951808101fa258c0e7892900260094010801b036a278c07a890d126e2874068815b144e05947eb879b255906d651883ed0c3e184c2ec85db142e1b0c356941b121a074ca75846721c1020633181b7036a02022cec91711f106d6311802507ba0f8c19a92fc810303f40db80130042176c0da80bf0036073c07a879f0b5e16b43d186631252186c9c7852101021e942ce83c1063e3d1a2cec6db0b3a23ec2d289448f4b1484494861f0c2602043d28fe10d96034406a94a711f5020649480130c3e186c309801b0e161cdc39c94a703ee082c04088a7296223e20dac79f01fa06dc2ed85d90b5e16b43d186631252187c30d861303a65d9438086c3036a43a44d583a10f3a435a0dac6130c3e1b0c1f686d1036a289450a8a0b294e0fd44d590e08f3f03f43cf88f183a653aa3cfc0fd036e184c30f85db1ad61b0c3d1861b0e02073c49480130042006c07a80bf0f3e1e94368895f142a169448547a587da3f8487490e31f02034423989068f3f163c1f6801307de006c2fb879e8df3163c1f6801307de006c265938f03a61be43cfc07f08a11be637c8d8f09b2280a37cc4d3099a24120dbc0fd0b1e24a44f185fb143a132c0db8957148e24ac0c681710df2355c9098a251756281a37cc9570f4a284a0dbc0fd0b1e17ec26589e3125206dc48788f30afe034437c89510f3e1b444af8d6b1436253a3cfc9292b4621fc9ea46f991e6243c00d81cf004203d43d180fd1252004c30f861b1aae484c380895f129e020436880731dcd06de00980fd004a28740b2801b13c648ec3d189290c3e186c0db88f102ba1be46c78d611aae484c36887010102) (q (ReplayFast.packedGroup 6 0xc2c5aa91930dfa0d4c85e913c920316b40db818d073a175c3c4878d02b605c4468945b269a4aa43fa858512022b245308ab927a60ecc9378aa89203163c2d685fb09961db43c4878d00e24fc46738ce5100e2a8a440c18d124224044e797dd11a20ecc3fa89bb27e251844f748798f1a21e43df89f690f31e243c58d8d0f7e06dc1ce86fb031a1c342eb878d16fa056c66188d1074a1fd43fc8cf3248a220c9ea8deb009a5f5c6d093231aed1bee3df878d10f21bec4fb93dd12d521e64fc93dd12d91bee3df81b7073a1c343c686fb19160f2c6798b7d10f227946d081ab290e37ac02697d71aee33a40fc8301212e0f8484948798f1a2df41e58cf3036e0e743868789039a2b3c1f183e71d923684674948700e20c2c6f5919b23263cac02697d706a6577c89e46fb8f7e06dc1ce878d0b5a4f7491d858f13c61bec5388c7502b6521c64483e30e1a01343b6878d07ce0f743bc8c4919e601c418583571e56412cb1c8d46900f3e143b1877e8df72df49ee8b1c836f1e340db8b05100e06dc58786fb15f621e40db8b03065a1e343c48ec907960e44b528d35160121e63df8b108df706dc37d4807836e1e349ee8afb160a1bee9588b02836f1e243c68be51102201c1c88ec9036e1ebc3c5878d0b5a0f741ed83d524762fdc603832d1c8d06de679878d0f123b245f28881100e16b40db86eb0df619ac43c8bf7180e26b45e8487987224f7491d89e307c60f9c07c88791b0a24e408b8beb14ae3d446014939a5620e9c5d6487997524ac45e241b797ca2204403876d0f121e2c3c685ed036e4f742c7887929ee2114005801700324aa40b186291dd23f820dbc1b717ed21e65f2820919e62204403876d0f1216b42f693dd2476163c4f194f707c60f9c42292a910f225546028f1d177121e62c785bf0b5a17b476e91ff0ef200440ef893d00fe229a403c78d182a2fb45fe85ad0b1e17ec265878d27ba2ec44f18a5928b2201c43c87e71faa305ca328071178d22063c68be5110225344a585c90eda1e243c585b70bda3b245fe94871826162c5e396950f7e305c94b8b710ec618a495e86710832106c6068c1109aa5cda440c7bf17ca1e343c48ec91272251c19683cb07223da41d389430f7e2f943c687891d9224e44a3875707220f2c1968f69074e2fd42c58bf912ae05cc67985830b9216b4440894909964dc44518b2b03060564b5b92ce910333cc3c687891d9222045fa8c39074e4af435f92dc910333cc3b687890b16567495e8bd31d0e22045fc4957927e255a4a4c3cb0f1a1e24764894917f234d61d38f6892931e243c692970e9a0c8c1d183e72181251e1e58cf30f1a1e247648947022e252469a8fd90de21d7c0af8a57180613742e2493992724f5443f92450eae2ebcb2f8bea927324e41c887890b6e17b47f0893f0b163edc5de8bad175e2dc41968763257a5a545d48cf303f25e927dbc5c92562045c5f58d35252e234c67984cb07b61d2a69acc05022e25242c58fb6809b1db42db85ad0bda24fc2c592cf259a1dfcaa1804d2e563e140a7840f0d192f96b528be51a6a1efc4ae4d358eda51841e48cf308422f942df8d3529fa5a9480487bf187140262e493d50cfa1efc4508c3314ca13749b84be59a6a4f743b6946101020f2467996a50f121e343c08959182a30f493784210722059c61b85cf0ebe057c9ea888311ba1e8435787210e522f9418c90530c86413a69ac76d28c20f246799009203a34d42108fe09a6b0f243b694611a6a16b400c81e1003e078c4ac923b13c641ce07a83e705d540761e4876d28c233cc69a900907221e042e7875f27aa220c46e87a10a6a059c0af96a50b5a4efc5dd8bbd24761ca41f183e7209540263c6894b176210840b892a9182534d61e48cf30eda5184b52878d2012252c60b8c110842136c69a8c12a0135a943df9005977a3fbe9588116927324e495889468843162c37e80810eda1e242df85ad0bda49bc8ff8421259d3f865dc92b118093f663c687892d4a3b241e58cf3257a1e2c2df81cd140a0c9c0e394f107d25e7c5b883a3016a5aca0dbcbd1182a3b24603832d036d3f563c685ad0a224bac7a68c0f181a50ac6084fb7a57a1d8c5b84fb1ae063e143a24faf8b5a0f7491d4e47a37e464c15382b11c8d3e163228643259938de1d48e3725bd3da68dc8f5587c6119a210c60d0b6e16b4aa192cd002e053c2018420954713fc37b84f915453d4606983031fd53d1e1d6899a9193172c4644f3384921ada794c0590cb60aac8044f21922a1e2494b8b3a9e03336c1968ce89deb4d5ca4d92049b1f363c8a94ee98ec632ca773c18f0f924c145b64ee1804a004c1f681632c553b7696792cd29260fb43229723055d3b5636686512f113b4e89e82c323493a9e14994c9030d39fe14a8ae3030d0d5e2c5876d0b7e16b42f6866906ad391e7f9979f22e938debe5884c9c6b3cac10c91a09b1f087c8774d85a29a466c1078217042a44648e597971e712f7e3568bde9aff0b64bc94d6399a60edc6224d6188824e9a3e1c2b106211c5638a869108e61ada297c1e30a6214bc3e14d559cf608747534d4f9a9e087410d8e469a9f38dc1108e7e8f871a749944609842e291a0ecc05903b21f743e186092f0535161718e729a83215436e4c43854e575a604c04100fd00e6235803897830e7c0c34bab8a1e) (ReplayFast.packedGroup 6 0x1de44408e87069e336c46d88a7066e2b0a1a7c15b072e175c196834f106e23743d087290e42465a46ccd97022e0cb446c8d0e92d755bc4e74361a7ba06dc1ab8397031e0d845af93dd0f0225ac5b74361858606dc1ab8397031e1e043df8b61022e0cb446c8b3a866f4a54502422787c20f6c1b0822704ee0f9c4e9422787ce0d840db8357072e089c19b89d7a1aa1e6486c43378f121e2c3c685ad11020a6c123833708ee5362113c3e70f161e3411389d3836e0d5c1cb87890f1a274a4e8cf450f323d021b0c3e70f1a1e2c12082c313a206dc1ab8397030e0d844eb8b2716322c54357822503d2460c2cc90f893af1e343c58241072e275c5b08b2d0d5e07a44f9836322424834007924e93e7166484049d7844a0eb48bd43618f1a1e2c12081b706ae1e243c6815b072e405cb4b836093a73b241b049d187c20f9c3c687891d920f2c0db8357072e1e2c2df81c72f3e0d861b090c0939f1efc08b496d83c2078c176493f874e3bd248cc3a725bd201e3c4878b257a5492161c2c327ba0f2c0db8357072e063c3c4878d0f025a9467986f11d92201cb91891911a21fd43fc9291108e220c45093d5127e276c4ef89d70b0634fc6ac84d513a64a1c4e8493f82b6078c0f0832d2ade4b7c81c90410566271248cc919123a0e9c196846723720f9478648078b5a1db416183cb19e61e243788081257a201c7ec96a527ba06dc1ab8397031e175c3c0893f11a21fe444193d514c2236c66c956f1a1124fe1cb818f127e1bdc4e7493f96ba2db449e8b368c9f2e249a7441fa82e002ca9042c393e6162c2d6876d100e16ecb5288790c9e06dc1ab8397031e1e243c5878d0f02107c49f877f110226944b692b1123a2d4c59792bd19e60b0c1ee83db067d25b658d8b19127a2c5220fc5ad0eda27cc40385bb2d4a21e4327878d0f123b240db8357072e063c3c0896d083e0cb4251956f13f731bc46c8c50883f162c2d6876d100e16ecb5288790f1a1e247648967252e4af49708b7119e60f6c6238881134a19c44538419083e4a724f9d6a50c9e1e343c48ec9036e0d5c1cb818f02ce27cc0ad9055065a251cbee88d1075a1fe46b389f591064f524f9c39713e62c8c58d81611af527ceb528397031e175c9588b6d16a63b9c9a783ad13df1fd42a997e2939f2dbc5af896b927a2ce2327c64f0f1a0e8c1918357036e16b43b688071dc2162cb52878912d625b41ea8cf3257a246448e832d1e1925b6b52815b039e5f741d283ad19e626dc95e496b92d61e242d683d52a9233cc95e89772ade259a4b5c78912224af41ea8cf28c9f1e341d187891d9206dc1ab85bb0b5a059cb5288790c9e25545918b1b1632058419683a712af0f5482b4955872e063c4a3956f0eae32944a4c58f2a91251e63d89438ebe2a02327d6a5072e193c49cc15b039e5f741d686fd1acd193eb528397031e24fc32783a929ad193eb52832304921e2438683970bae1e0449c87650c561afc32786510e8a1ebc9588b6d16a6058444b904d20d2419c818821d00764e3249fc70d0f121e0494b8f211232247449ec32d11b124e61ea8359124738dc5b64921a0de411c1b390589203002c9e348db82b65c4a46cc3a703f24bd244bc18f251e514a161d12321de0b0c15b8fe32f3e43e2440d7611da91f966c78f1a8df7087c84046f78af64d3a285c1670eca4192251c58f065a0e5c0c7815b11a2415477a87f902ce0e9441b8edd0eba32e223bc00d27610d5e251878d0a1606dc37d8df108ee32341e58b7f19e6056c4fd89fd073a1e2408b8d25290e1fb45958ded2522228c026858b0ec606849bb875d0ef21bdc265954d06ae5bec227847107fa377a23bc78d08ee2dfa37dc50b0f1a128c4fd89fd036e16b49ee8c8d16fe5f741d289e3112d128e0db839d0bae1e342d684a327ba278c7a68d570fca1bec51f8b79283a2dda3f2c5ad09464e8c265923b2d4a236c6ab8f4d25d6278c9ee876d036e1e340ad87e52fba22041d28897920233ca3f2cc6b14e231d46418c87190a05cc5a7807301a61f94a9d44a3ad4a1db425181b70f121e342d689f713f235dc5be8da108ae322c1e58cf3257a521c6f588078b16201a37ec75f162d128e25181b7073a1e243c685ad0eda5a942c588070dfa056c2c1893f112e4af467983cb07ba0f541ed945b134a165c635489783c25c8c4dd89cf130e07e480783e3207521e61f7808112f603cc37884c88dfb16b43b6858b100e5a943c4878d1242248c5aa92bd19e60f6c1ee83d5134a165a37dc78d1639128e0db86fb02b60e743c696a5094635d437e8c8902e2504c0d887f5074a49146798ed90de2378a37ec78d13e627d40db85d707963f646798a611b3e1bc46928de31656137494f44a382b60e742eb878d0b761e042d6875f27aa521cbaa88891106132c3ff88dd03421e8405186a908e2128c6ce46fb8f020e742eb878d0b7616b437d875f02c215ec29e85c51112220c26587ff11ba06843d080a30d5211c42518b768df71e345bd450b836e1bec0c6839d0eda1c342eb878d0f0216b443c858f13c617ec26588810dfa5f745b28a3f02ee4dcc401929111b21f249998b7b16ee013428595810eba2dd444b8b788dfb1e340db876d0df616b443c89e32476163c2fd84cb11021e2476481ad1b360e742db85ed074a33cc1f183e712022d9451f8b310766)))) (q (q (ReplayFast.packedGroup 6 0x331466383ab19a5259e19e83db0632259c4dd89d312ae5d9a4e9d2a3128d26ee4b3833d06320c8c6688c45199e26ec66392a3138b1ef466949bb875233124b3c3190646259c4b5ccd10f7e333a4b3c33d0646259c971896b076a344c4cfc7bf1a2125ae08b8cdb0f7a337a4b3c33d069625964b283af074e337a4b2ccd5076a33b21a5c3db12ad0cf61ed83e1067a0d2a47fc8ff0f76344a1a5c3db06460f841a589578eda255602687b28697433447f87bf073a2f4a19ed0cd2572059c80c834706960cf484190df1366430a4a3d5dd1ac633124a1c5bb0f5e132249fc5dd0b164b32494c929285d247648e8c5118922ea4623956f1629248e28a8a02923b24745e28cdb0f76337c3b6804d0f660e94bee8b2e923b24744918ce90f7633b449cc76d009a1ecc1d297dd1661248e491891c9263235c3d049238f0a38da48ed2b1178d24663df8bd289db1eec5ea44db8f1a49d20e4c9bb093e18d40e69351123235dc0e48d7116aa359426d8d79064e27a46b78cc709da2fb226dc1cd0c6a24740e380e71ae624646bb84db17da2d5448c8d7726ee228c5958d6516aa24646928d7692430c9cb77491d839235c431a89bb039a127c9a897c91ade2fb448c8d77198e2d542768d64839324646bb8635039a171c48e8d7301ce071c0e48d650b7a15cc96884c316aa35bc2659737198d247648c8d77099e2d545f6937711462cac6928d64923307342fe94e71ae635c495c92e717c22fb46ba851916aa35e42688d6e89db01dc48c86351376073424f93510996138427684d51ae235e46b980b7064e039c0a449198b964d92488c58f2b0123f63c6838a912f2734888917104aa3ed241bd555249d1fde12186a70482066c2e047819b8a36fa300d07921060d4c83f409d8ad202722dfc5910eda4d8a2bcd2272965142e1e88600892b1c3caf244518c6e00d41fb40f7813603da210c633043e47d21b3cb1116021b5458543618c1a3a021abc1212a410b0e0f1899f2c290a368528f7f2156095484541c180c60702113c59108a107b604087052a3e1c020dbc64d051a1252026c337044e01341e482c3036e0d5c1cb87890f1a16fc3b68cf328c210840408167069e142ca7e8ec906ce159cace81ed038e0f9c1f1836102b605843c041ed809a0f24113876d28c202041a781b706ae0b0c19b8cf30842059c28585bf29fa1e343c48ec906ce159cace81790ae6063c0dd82d50cc603b41f483a303da0a5c02480bb007a148c2288f230af2193c56c436799e61db41cb878d0b7e1fdc0e583e707c6198c1b385912e5656743bf83610ca2056c0b08ae3052a2d2a1b3c397031e021c3278ad91e723c941b38f348a1701341e482270eda5184679842102ce0cdc16181b70a160d5a3c0d68f1739142e3c4878d0f0216b4764850b072e063c2eb81a50ff2220c41b889727aa25ac6e1489796da1bdc5b748378bae0e5c0c781a50fea491419693f320aa255459186f71649142e0ad816112462c8a19bc227009a0f2416181b706ae0e5c3c4878d0b5a17b49ee83370eda33cc91d858f106e51842108ec9108a0f9c0b3834f2b3a0d840ad84a389462c8a1b0d04b20aa4184394832d022d0cde02682c3036e0d5c1cb85350ebe059c0b085350792063c3c4878d0b5a1db467989e3106e51843678ec920aa1f24540832d0fea2dac19b8117156228f21a7c7890f1649bca924227858606dc1ab822706ae225c1ab9723036e0b0c02683c906c216b42c592cf0eba1db4a3081e3003e078400c87810ef20d3c9ee89e320e617fa1a7c15b03ca0e5c4ef8a29065a0d3c1f0905486c3077c30a81e50f1216b43b2833b07c648ec4ef892d0eae287a026c04d2e46078c30a81e5058606dc1ab83970f12089c1b085350ebe05843b2850b07aa24821b0c3970bae0d8444bc91d125a4f74958891086c307940ad836111b2276c4ef93dd0ea2259c44b88fc91b30cb41d3895720a90d860ad89b7138a073c9ee8964844f25ac3df8930809b0b0c1ab81b70f020134113896b2d1e25ac3af816129761efc43f8b61022e211c48c4227809a0d5c0db822705460d84251d2b116d90d861cb85d70b5a05841b0889725622dbc4f18a3c86c34ac45a942a3872e24e2113c04d02ce089c0db8357072e0d84151878d0f123b240db8357072e063c2d693dd128e20dc25142a3854632943ab8c7c8547056c3c687891d920e5c0c7878107960a8c19689431b850a8e82b904911b2370c6b493d5054621fc423836c91b30e9c3ab8d9086c31e343c48ec9066e2c945af8b6f173a0f2c19683a702c2415a19bc78d0f123b249ee8b231636058441b8d7a809b089c16181b706ae0e5c3c4878d066e01341b088d9164e2c645928751257228d41818ec916360cb41d3919307b2465246cc2c306ae3fbc1b0804d044e06dc1ab92b1072e175c5a98b6f075a1d4451e88972fb60c0c05188371f5e54ba1b0c04d066e0b0c0db83570f020d8471b89ce86c31efc593404d85860d5c0db896b036e056c19b82c306ae013408b832d039e24fc638404d836e0cdc11382c306ae0e5c2eb8781009a1d741b093050ffe238c3d087290e4220dc3bc91a0906f16b44a44361872e063c1b0832d256227ea1b0cd69114a31f219bc227058606dc1ab8397031e175c3c4878d0f0216b41e593dd06c23b244b588d919e63b84026858b0eba) (q (ReplayFast.packedGroup 6 0x1db402694ef1645386e3dd8c3a9c331eec9518c3a9c2f01349ff4e1181aa4e426fcc6b924cd253e47a86cd129d376e26480809abb516c65449998a1a266267dc7bb1741142e2858862972302cc99a48fd891a0a722a8c1cd0aa1142e67d87bb0a161dc66f7878d1721142e61381cd0a164a8c64c450b94c20f0c0cb8d5d2792598ca3985750de24ed4bd587710a1623f41d0979c9abb059c5d08dc718760e746b18d250fda2cac94888a303424ddc08880a51aba0e84191904a99f733ec3dd8ddb0f1a37ba6edc16725c632645d08dc718760e746b18d25202e1fb41d083e1252234340c39013034207a418280a3201a29846d9d6371241363e05281a099f71eec6134c998f7e38c2613caf11723255c95183a518263224bee8b7a95e32e846e38ca91876294e2c1818d260d02263b483b701125232431ca531c36218c3dd8e1694a7294c9518dda94a71e3464c92b11b651e361e58956813b1e3404e486394a638644318c9927ba2bc2529c863193207447a58be11bf22e445308073184e021c0b38a5290c72e4467d8d8f14c2074ca758df900ee1614bb2938f1c32132c28386750f72384470d932d2546534c431936f1bb5363e613818d0bae0e7446d8cfa95e31ee470d49ff8f0a596a4e5c0a51eb902760cb85ef07a24f2404e92149393491c9cf49b99372244470d49b9831e0e5c5a8938f1c62132c27f85071c16298499980730ff61f9cb4495849317262c4dc911f04e23e324dcc26d04de3efa4c5cfcf225a09ac8f14987853a0a4cb819680925b02841bc454baaaa2724b36854a922b07f4323822d0efd23660f181e507820e02373c8f7131613bc4c745bdac3e12349be4461a96e2bc40a34027839a009a1c4cfe3069a3f5a199c33506750726a6482930665070e020974a828b011cbca40e39eca418412e9042804f0724073850901c6009c46583250e6a44cc4dc9637008e0512013c50901ce07240e185731b1e16ec76a80270b7a038c0e38327029211842d585750ad6159c00c86e70bfa17bc46c868b07121dfa0e1c50901ce3b540138019038616f496888d9864e02140a548cb829600f40a443cd879a1bd4a9b44699d0e49c446541c981ce3b542848327039a052c0a4803d004e038c37881c881c7039c28484c5119616f4bba402781ce009ca28963b01c5072628480e7039a0c9c0a4814b007a058c37a81cd0aa20cc41c685fd1f4e072449687bb1269072623481c9139650fc4db446988d227fc3dd89f688d3056c46c89e70f76277a1c4d5ab0b8211a437a86f11e3e14247c98389048e0f4c193814b007a5c8401381df052a1cc47d381df073a402c1b28f85043a261c4c2898f2ade24527d3c9590f7625821c4c3892c2e462c1214f93810217aca224f1d9e3a3e4c12f82611f893e4eacc91a69e3b449488982651f252826857908f049642fa126ca09049a094c78e424d849a44726a7cd4f1ced3d7e1a6919896e33d7c5b8902a9f3b39ccaef8142948f0aac5234f9982724202523c8ab148d3e56005801501893e1e02b865b2a1518be3178f289f0b3f8c88482a521f13da68c282b11fd13cc601894bc82ab05540be4ed587e23b52791ca2522693c8675c82ec849b2824126910c9e3b45fc125919e9e1b3c34129825f21453c3683e824d20f53bd684090a7049642ca260c3ef07e213040404ee7830e2b8e5718ee71dea093413391009deb444412d90f69dcf2b8ca66826d22f1283650681869dc30fbc1f880810a123b82772d43f19591a0637786810e9535c604a8d709dc3130476ec7470dea1a9c2614ed79206061a4e0cc7b2ade32222e6c5cd13813b561f78d8f01013ae637a80811d713b2e6c883b91c5d3b0e00f960a9963178c6584ebf9d7e085c10a8eca9d7f3afc1108f989d033a047f382211dad3a0610b82151dc9391e7618f9504323eca509c1470cc61d22506ca0d1c8e3a041278a129d03391c8c182651f4d391e133826904a23e7a71bc01d001e0312641cc83205536fe15591349b3b16640f881fd0e8a555c306860f0e1515b62b6844e9b3701040a14d8f8a12130a0e7c15b039d363648d8d7b808256226bccd67012a240a22cc16102b62dea076c0ed08b135ce809824b2021359e8528d6f1ace42ea6b8c03d018935be85290aa9acf092c84549039ace240c84582611efd359e83e971b1ee927361f1891a912f273444b4d65ace21fe26b1c16102b62e8269ad03f04d23d82673d1731f5609a48c84cd999b2093c12e905099b33d8c1288f6a997300f47894bd78d2e1cc47984897912e32e41378bd699733e1c12b8f9c990f3e4c127910499072c641289032837306e40ce4c71860a061a635c01d001e02f25f2c03f02c52dc6127902896bf0644b7893f296ab3b24198861d003a091259bc25720a12c66822903f04c640a24a8c45d12a12ac61d08186900305c42c18800954701cc6254a8195222a4c3de8a8e94534084811870f203d280e38389c3237927f63de8a9293f71b4c3c184aa93e70e7449449e9a57205aa4edc7bd022d274e5e987b917a926ee30c925e870f0e049ce838689cf26ec54884e7151126ee27984e919fd259e02596970c2207d24b2c7bb19a50cf618c832106460f841ed833d12ce534c91d894712ca16bc0e2817b299e544c2d6858f271e550497e927701ee3c7c9b586110c3213fc346496592ca) (ReplayFast.packedGroup 6 0x1fd42ea845d0bce134c4e086f9130225cc36781870d5256441918744872702745bd8c891bde3d341c98de314c2074c96594eb2daa16b46e985652e9e105426696d11ae91dc65918ba1167e3d345cb41af8ee20274044811910c606bc53089db16462e845cf8b3f1e8e1db45cb946116b9276e3c283970232218c2ea93330fea1ffc92288e31426276c08d86ad0f421d7443394931f6601344ab938f27fe0f5427f927321a9284e99987f50baa11742f384d312de26043888ca6835f02240e994eb271e141c5098b2317422e7c5c38b9729a60f245b681af16b9284e0e9938f0a0e1e141cb811910c6284c6dd81cf193d284e0e994eb119611740e9938f0996278c2d685d529a64ffc1d286cf12de21ac46b8a130d5a5f746534a1383a6534c1e489e30b5a4ffc9c78507099653ac2ea87a108f61d7405180ab2926061c1ea83db253249cc91982989383134c4b748e7822e388c7048bd91b25229636480c32d9e061a433cca927e6371a285c76d09475674ad44393814e02742ea8c891bc6117426985e72d864fd43cb8c60823736ec9f98c9e813b06340c78c888113022461b8e19094502262518089173a4a8c67d40898946046443185df0236022404e839314c25ee44518b2b1a4a3e121c9c3c3032e0734a7e95171ce6059c3dd8f8502b6365476d8d0c8113046c2c1811910c61754251835f25463e9c7c2818d0112309a08dc1190bbe128c4318393013a142c53080a702b60e740d087f91656046c0bf450b89460f0c0cb850b039a53f419395171b22546c0b38dc307423424739815b030e36740fc81e9204d0e4e65283930945142e251850b25463262285c50b1c59201eb2885228967365476c8e248947128c61b8d6f1825128e25984a30f761dc2251c4b3100e33ec3c684a2900f12cc403878d1f55201e25989c10f762bc454f8956896737ac5ce8dc325623294a1f878d1c5d046e0388d08823304649f6811a886b021c77542a3833e533a08dc46b0546046c08c8c37173a4a8c71787b91c5a0e4c652816702b60e7421a8a61202e0f841d08d0918e2404a21acdc30786065c0e392a31c5e288450f8cbb2c7e1454193880726a203640c383b5016e54b46ce8b4887274a8c71797dd076e370a08dc46b054630dc6f58b9d023632943c68866823711ac1518deb186e2e7408d84351c5d046e23582a3173a30dc6f583932d4a046a1c9c46b054612cc6f5411b914a364208cc119122211ac1518a2111cd046608d83930102239c2ed921303a607445308c9325464e8c6ab84cb02323822473c11b072611ac1518a1f186e2e7470392a30b2238bc4738e2d0a1a1a2c6e18783142632942f783c302ce056c1ce83e320b6397c82f87ab076a0f9c8318d911a12266482586e90d02085c40490bd2075284e0d684ab03aa1b3c193874a91cf11ac15183930a174a8c3dc8e2e8237046c488846b05462b0470d8ca5039a29840398393254638bc28584230f7238b4509846b05462b04652811b196e364427d8e1b039a298403983930786288450f850b07420f940b3818702b6029417d8f631dda00f448b88e69583046c48881ad02360e4c23582a3186e2e740ea92a31c5e1ee471697731d965f7208dc393023607449518d57168e2b025a7c7b9194d2d1e08d8d5707264a8c0e98a6107b22d3426ccba10f722e7a1ecce230f72389208dc46b0546388423582a3173a30dc211839307b232940e68a6100e6136408d846b05462e7461b8a1382ce021c0ad839d1ddd046e1c683a1030e056c052811b060a34221ecc46b054630dc3f48b9c87270e4c6ab839303a629840e883d92426176c48893a30996284c560cca70f7232a2509c1191bda2e7c7048e311c4605c42c283b127ce54e43d48191158104663dc8ba11c1638945a3858500e6034438b811887b30e4c0e8846b054624445098c890a16329c1cb895703a2327c0e98a6107b20f241ef8c6d01f23d42509c5db2746132c488876d03a629849098a13161a2e1c5cb818d082a034402694209427176c9d184cb1222074c53081d12426284c61c8c131f5e1cb478a4a138eda074c530818d0fd238049f887f511a11fa62c2945a872711ac1518deb186e2e743c287e90726219e717943f1b8510d61d897dc872711ac151843508d60a8c6f581ad0726075450981868fd311ac15184b39c5a1ee47178b4f086b1e34652411989e21054259887710f6219c3f484350e5a04625a7c46b05464ac46e1492382b62d3a465cdc71c16161498348079b2218d446547e3900e49d21c9c46b05462e7461b8a1f035a0e4c0ea89231b21046e0d087e302353c562ed921312224e8c60f8c2f099601cc78a80d12dd53ed699593fe9f670f744ab4b479742382c7128b4719513ebe5868bb9183e2d1c6174e1b973a0744591450b986e07445dc41af82ee06ba151c50b054635be6028d6f0f1a386a6b7d2b1177132ee19380b91242145436088f52b421d32112c2251add276e08b93f3194d232e18f85152ee6020465d81cd26a2039446542a38546142c4ed8f938792255a4edcfaf1f2655bc4ed8dc69f5f5a9467d8fabaade3e127d3c7bb195132663dd8c989f272e843de8b9e9427145436088f501720c9495f874d24b65684509829685470a8c2854f858f76371a151c7bb06be3e145b68dc705461db402694ef13813e16ab78ba12562))) (q (ReplayFast.packedGroup 6 0x8f40cf8a6107262fd41ec8c3b00d62c346029457179d0f66067808900d6046443196631e9a30143678c2f28b2117426993c2872701ac0cf8a61011204644319473078230ec1c992eb0a2e16ac2d685af2c82529c6178be30186134c37c80a910d63f1c3d595a2872701ac044819f14c204644318c1f09ca29845868c1f00e62d346178505010e1fca11ec06b025e304c0358c3925460272097c06b1fc102763dc8c3a80d7022408c8863013a04bc035823d27ba065c1e181d1151a2e840e28f4b01922db43c18567170e17fc30185ad099614742828a61172e11749d48bd910ea2d7443694a70df22d2a11ec11910c6022404e812f00d62c8c0da8a61031a4a8c5d089f316d901ae044812f013a0464431806b032e0f0c0e88a8d038a3d2c2b3817b0c0614742828a61014e1554a90974915b23aea035c39314c204bc044806b1e9612cc04e811910c64a8c5a883d90d0e182c11e8b4d1a051a1e6548c93193e31b45ed8c7a80d70f74035441988321c2a11ec5d51c02324c3c1818d0bcd01ae04481d314c212cc097809d0232218c11e83a106464a8c343860b0a0a4e8c97e806b0d1613648de406b94c201c4043806b09ca324c7058d7d28ae36aa305c07107b2182c17f9319193e515c6dd4687928e5f74627460b98da318c6c444d98d7e1a1c3a6423d8232218c04481d3025e02740618d49047a0f8c53080a709b214149758db7082e3b74aa0423d9a92046404481d3018612cc097809d07c60f9c4318a61014e13642c692eb0a2e5504a96800d2af608f43e5857108324a84385874b2cc21d22259c3930966155608c886314c2029c097809d01123d2cb1283a101862b642aa44b38232218c1c98a61014e04bc04e83c1011251cc25985050dea36dc9d185ad0b5e2b6404394a70fe6030c2728ec71d9e1eac70544b38726298408c8863014e04bc18f809d0782022425985ad0b5e17dca5380c31a920f8caa084d904764afc93486ca89670464431812f011202741c98a61014e0c7c1e092eb0c160e84118838115b2021c25986b28db31ccc76744b389660bc417586ef0346082a359c2931d8a26cc3cd8ed08c17022409792eb0232218c1c98a61014e030c6a483e309b32b64043839f1d8912ce048953d01e9068e00581a287b317546548e25031a134c2f396c30f2e0f621c9c12f033f06d4044412f813a022408c8863033e4f741e181d1151a47f40bd812f14c2029c2598b9f1c62045c30584d90726364c1da8f7b2ab6557477f96c100e63822305c8630d92030c36c44b38232218c0978a61014e067c04e808903a20f0c8fe8567151a4f7425984d90c150e4e1c987072a423e02305c3a10bfe180c1f495412ed65aa413a8f7f0e223e0226cc3a103a20f0ca89819704620e1a259ca6110c6029c452412f813a02240cf8119032e53f49ee85fd0e0e0e4c0e883c323fa159c54688630c0604bc091951b074234ec0c380ab14f23f421ecc0a70baa11749fa8c608727182c1c98e230da636220cfc19f013a4a8c26c419f813a022408c8863096629843b8819f194e382459f858d1c46105c27f96bf0b5616b42d787a70986529cb26967d0f95067e08c886309662984053809d09d6067c3dc83d910ce1aca1ecd2a31b29067e08c8863096629842758771014e027404487b92546382c0cf83d909fe5afc72587e6912313fc3014867819e2724b4247e78232218c36480c314f23f323b8c5850ee2516c65347a78232218c53080a70d92030c53c816702b63daa3b8c09d0b0a1ee49518d5c8967027404481d309664a8ca758e090f72382a359d2a3195112ce04481d3013a046443185d50d664a8c9c784cb0a0e0f6438385e308ba12cc1c98e71280621d443d880b169e06349a487a7112112ce6548e311b2a12cc9e08e108db329e47bf46b38112074c04e811910c60f0418e83e9074234ec0b38a7902b64082305d4f51c6115560438eba8a5707441e380f1299d0e4e36d86d11b25067e6548c591c610276044809d03a2046443183931e96067c5bd8dd317c22984039808702ce1164775419f811207447a593dd0232218c3c2852b17422e1c91d8b510b5e2e5c5b68bd9033e07140b792f28a571e141cb818f011207447a5811910c617542958be116a2298499987f50ff22cac2aa8dbb1a7a38022aac5e503a211744e088930f561b6c0cf8e6c8a57063c0e88f4b27ba232a1c9d3dd09b20e4c6f687b91bdd0e4e1c98a610f0a0e5c0c781d127ba48ec2d792e709964ccc3fa87fb108e23943f3852b07b213fca7289b90f72045c7048d9307561da4039836b0f5a0a9cac2452b872e063c99987fb10de1174a31898107d61ab47188a230a550e4e3c281d127ba48ec2d785fd29d653f41ec83931c62371c7058d95074e1b54a01946910e90e4e3dc88e682371db4a30409d813a022408c886302360e4c0da8a610aaa32244f98d9e8aab218c0da8a61072e1554591892916d915561cb8863036a298499987f5248a4f9ca1f8c7a8a570e5c99987fb10de1fd443988470f0617942ea845d09a6270437c86d70db2260444987ab0d661554295836b0c165b4a1c9c7b90baa37b45cf8ca7035f0e5c4d4411b813a022408c8863035e0e4c0da8a610ee206d453083970232218c99987f5248a219c08c8863072e06d453093330fea49143c28f4d0102046c99987fb10de) (q (ReplayFast.packedGroup 6 0x34de69b90b29dbb3fac1318ffc9db3048c0614ed3a27a098c8aa4e718e1a09247118e711d953b460178953102a1f347678107233a468c8d2863f2bc93b3e7fb8feb1ffe3ff431f88269d9744f4877915522ae3f943cf87250f8539c6124870d17c639fcb0182d71ce23b1e89087990ef24492738c29f005e39c44a9880f105a3a8475dc10706213a868d18e978f321de48d34e719fee3fac7ff8ff51cdb07ac39292549c97468c717c799234d38a67fe879920013896aac8e7e9c47092473f87c5227a43bc8aa91570f3e203c4169255229a425c710c2dd024602540de8f269c370b343518e1984ea51ea708c66b05b60822705c05f1bd5382617281ec9c0f21744ce4e0182760a240614def887e4972621c6330cb619e445788b10fba203c0ff800123e9000e621800323e937b60188631142e542438d4dd38e82112c6e94449a7d6020c22496ae9bd700f409a8e969bc711b44854ddb944a5c6450347c3820e1f0a387c70f2ba910e63bb8438815f193414394a4806b00d405783f69ba704fc2934dc38c964f8a6ddc4a9186536ae0548c2a9b3f0fd461c4d9d94a22bf40398bc89b2b1ddc85e4d9394ca30840398b108abb15f42ae4d89897650425f9c0711b11224601e967c8f4f1bc43d3458d8b1a2242368cd5f0da21b4c5f94165878e05926c8c6a52f3d33ee6c886d319f5364671486d51b31362e6f98dcb074e3662551caa3163e01d458a4aab955601dc5414aa380e22a8a6c4c07319e935f65288afd179a2d345e440d59aea297c06a8a549aeb033c0688bf297732ed45d983f51771357e6208bfb0daa30d25f3cc2d07ea308a31ec63d048d128e3b697ad09452c8e5908b2307ea2c7a5efcbdf17ce1ad46154bdf8d5e2f7a106c295280a08349254d4b8c5a4e5269ecd3d1abe1ab46a54d6f9eba3df429b8f829907404c806826320412cde35287929633320c58c824b166d35760b1977b2d0d354685290d49a9b09848404d4984c240ba4dcd0d51372420269ec6af0d6a3872686c045007e2482684c15d202d340e0558fc099f71b446c54cbb84920e8a65bc1e9060a41f2654c6af0d6a2e4a653d1231f8609548c24ca58d6a50a264fc32501725b9a371c0cf0dc510c633a875f086132660b094b2992705640ae973900d5322668b8d7681bf4ef406f808498f70c841d0951a98e305742bc4c6d954a0e845694c67846203da632c75d06a1318e1e381d107d131861e394e501e2552a62cd0d7056e429a627d5e1028d30ee09282f2985f3cac8cf8429233911a67398468931b02040738ed51319309e79581011fd5307e34a80570cbe0adc609c1ff2e321b724e0c0a51381301619280b92ddd2fd65b383f516d1218e2e885d510c5239e0ae88e695430cb4233492f8b0e1764a9380bf08ee24ba54dc3a91535281e32f8aa08403084410043cd81e20f3224ac62d092913d601884f487f318c41fc49c98ad6281a48bc3ef1391019e1708066884300bc210445188e61142479c11d122d09fe13f88f293bb00c44ee49d58c6627525f1c04927012f3e37586e50de202043144b9f87524be2207c60d081d2e7601b93a495371e1454d49d98bda27625cbc39d1a99247e2eb891e955b002c10247db9aa21f6c0838aac853b17642c3829d052a0254b6e4339a49a0ce225ec0e5144612f24e4c6130c4627225c3c3ef07e2376a1a7c34f25dd2dee3b687630ec21db4026946696db42c485f834320f92b665d18ad91c652d76040850909811d8e2c587630d0a1dfa5a7d55503e92a5675c8a94914b08c44524b4b85b61c2a5a3d43f022d2c36423933a87e7056c1f9406780ce12fc07b4af18a5a25fc2ee922f2d45118e3b78809245e118a56cc117287e37c206ec0dd004d2b062709736955f045c6cb81f91a1d2a7e6c18db503f233f2261c4c3010129e692692588807100c2a44a2383c2078c1754a218a1e5d5a473c5d111cd287e2be84cd155d284e040952293e7178ca0641938326009a4edc76f0ed61aea2bcc0a70af1272675c83f1290602024e0c0ab15c926e61378f789353372c68881f91b3115e62bc81a09303120c0614973803a02fa4a1c4f9272510de21b8cae91cf4a6ca594437993a315421b8c969197190496a40fb8ed21794a17817701f510de33a8436914b5c1cb344879882a13349a9486798ce090a3f9c05b01ed1f9e80b90cf0a6e43623e3d21d0d851e9e4a187b08f2f3fac96991668ee33b4c7f545758f6e1ed42ba97bc87a34f241e8857527691ace84990b904323be2343c03d1ee202fa305c483092217022dac295028a0a622aac2952d620a62295c2951dcd144e44b85b4896707e47cb443ba0ca1e6483043d987e221e21c9c43b0f8d08f6ab98e7e833f4b849ff412f9d4215da08cc18d02e24a3ca20409d81ce4dd2044c513259101ae08c8863011201ac09793dd03a230ec04e8f4b183e067c0cb8a8d197a032460285670f0617fc30185ad099614742828a61185e11745ec93a917ea21d4a53886d0df22f8a0cfc06b011204bc0e8809d033e2d44617419f8232218c0358089025e074404e8f4b183e4f7461d8c130f0e067c5fa8bd91809067e0358c13011204bc0e8809d1e96307c9ee8c3b161a046443183c70a56533c61796e1019211749d4887710823014b00876918c902760358c39011204bc9ee809c825f01ac5dc812f1826) (ReplayFast.packedGroup 6 0x33fa106d1a3234a1c4431c8659041a467424888b125021c3c8d384232f5d12468d1880f120e392c01b922b2095120e487805500f23cac01e91a3234a1c4434891091cfe025409a80bf0c7211ac24686b71342467222fc24911e6243a0dfc379037d01e603c8f70885700f4712420d884e378a03ccf4700aa01e47a1820d0e4901e648780551cfe01e4124842b121a3c3a215c249121e39fc131890d1e81031e31f803b07ee5b1c33c4079921e031c2488483091a11ac7a380551cfe02540c380b900f239f473d91211e1e446c34886370d6e1f34418925522320de40df8fe305620c3a0dfc2dd037e5a9a03cc0c71e8e01542158bd2800301e445c88bd0fba269c0f58907229e000415695cc885711ac487848d0f863d1c3a2850d1c16567c36f842b08be01e43a788b903d61f74ae98ff68f873d0479d89a100f1031e02a8e7f121e02540638f430f3f00f409a80be841b112c9af90d6818f015448780c7027204d477e40c79e8e015473f890f012a1c6c12480bf0052011401e80491e1e3bbc4a9880f105a495479c820d1e36031c1a08f348e37061cb39803d0e333c3c1318f408e27215441846df855a0ac47f246d78cb2197c8a9445f9ffa475cae98e4503d510ae78d844b26be425a1dec2d72c050eee1dd874f03d6241c8e3800124aa498cae643bba29e39b48a6420d855a0c3a02ac90f00aa08343a483bd233e468c8d28713077642cc08f84259fd65cbc6dd43bb88d644248d191a5233e1c4c34883110492243c1dd8425282e107c0249565233a10a46104425a3461a4473f82d9103644f21ddd1a3234a467c3898feb02120eea1dec20d1ee10eee76e972f1c810836106890f1dce39fc4878055041a11ac88491a3234a1a4438883110492025463593b920960d341a091a71e3e464a1aad2310f6a2fea188c6392b6e1e7a106c055121e1244241848d08d60c44106818706aa39c41dd911f223637b47f143bb84c63b748f18ded23ad08364878491090612342358249017208348f2912323b210b448543119e8e0154487849109061234235831106aa0eec7f1810714a214545e943bb830e3b74487818704c63c540838a5086ab061c7388e851e8e132c73f890f012a048c1aa8e7b22421b7c34890ef1036376c253841e86ab061c7388e851e8e39fc4878095005e098c7568eaf1d56475c31f86df22aa28946ed8819094e216c1fb84250856107c512881d10a60ab40648187121e025416e881b224e1a3c22f86d7048a4ea41af8877077a0eec0bb8355111d1b7e6bf95bb1f02065c92543119e8e01544878491090612342358e7f012a092405c820d23d2448c31c879f101a205440787dd0f9a20b4ad886b70d1e1b7c8ab83111da2294236fceb31d6a015c0ff8f63053e473c1bc824686231f1473f420d84923d1c73f890f012a0c4473e8e7b2242446c34886370d6e22e43e687dd106228943e1925521de3f8c1069118862309247a38e7f121e02540178953101a205440787dd0f9a20b451287c324aa3b3c03c8ead1d6245548e6820d9f020b641bc81bf837e083203cc639104d01564878e7f06223aec0c38b9d0e321b7c8cf9109234646948d0842f005e18e438788b1116a216c3e989dd233a0124b3980ff1f0e01e4769805511863faa36fc7191ce2285c890911f223a1a443168659085e1c6c45787dd1132289476988c31fc60ac425486de942f00bc13191df23c6044c21786330e363e1c45a8ed30fa6285c4618edc973b243c69b81871cfe243c7388b9d223e3b647f18ded223601247cc9672973b061c4878e7f04c6478c5ce8ffd1bda475c0248f152ce537b62168dec973b18cc13181232ce60114024906123ae10b438d8b9d00ae230c7694fa7805e4e327c0c2d92dbd3aee18882491d76243c88491a3234a468431c879f0f3220548d3889b0e1e108c21697af23393aee7a383110e4b1d145e943119cfe243c04a87250e923e041888ebb233e468c8d287131f4d3eae8ef9121022600bc03c8423085251f48eb4311921e092475080571e8e0c448f491e12246044c017879f1026217c3e989dd00f24764211947c8623289415688190fba203c4158311022644743cf91de9f03243c39287491cfe025475d919f2212468c8d2913d0e263e041248fa7818a30ac0248f8588da46727c0c02f233e1e7c409885f0fa627748ce947d08461f147f58055021201e27b8c7491e8e2f4a7a8c113020e3fe275dcf47121e1c943a48bd29ce347a413191228e4b39c43928ebb1a6d206e32f829f05ba576440d91269a831eac6a04f2783c648bcbc64ebb9e4e061c1318f509bb7061c73f8ebb23d228941568ddb103e1a3c42a82430dc20b743d591269d77098c8918e218d22376a392c05717c639fc1248725221246940178953101a1f74ae995cd1fd60b048cd8e2121651c961248f810e5209247c08f711f0a3ffc89182ab1d7600bc39289529f0b289440c87dd101e20ac3cf87c31fc53e068f49121144a00bc72289529ee309247b891231efb289415692649ee3092473f802f12a6203440787dd105a28947b191cf1c42435a7b1c2a9061d39c67388f63234646943888bd29ec73d1c7388bd29da73b4c8774e239cfe1f14711913d0e5245527a3c7290e3e47a2738ce711e8e3d467cc80c29e8f39c469b818704c63c9e0618f1582724352773c1392165)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ffa228c0090d9a0024323969d08be108c1fb844d1e8e11442ba87790efa1a2c2a48a4b022e521c53045759e8e10ac08687c51f863f047bc8f970d220ab4512865f07ba207c6a08fb889eb31043dd8c3c88bf002432383f7089a3d1c92e969d0ef21df4bca800b001a57d422f84a793a213d4528445f8a9210ac22f84a701ea03dc2f782dd18c60fa428f806b03761d240eb866489eb08547cb9155229e11cc52e445f88be3b147a08f4308923cec78d86910c6e281cb8a8714898f45648a78537207511467628f411e86112479d84510d2211cc31b885c89233b14241cf4108e63cea0eecec50222077222fc10d1f863f047108f96885710ac76281031dbd113614c8a0c88935f64762442b820e04347ad4425821a3d0a1fbcf470012011c1fb84250e8a10ac08e9177006e2fe4af982ef2cde082a215c3f70012011cabd80be884b0fdcbcb800887ef00240238f4707ee1d145e9966d07f70fec4e8822123cd0fee4e887990442478a1fbc14500110fae1df8f3f042e3c6a1dfc221042a454a031c06301e90ea6b3683938f3245621aac23317e601cc158c7bb19f108ce59c87bb1679075e75b8ea30a6e397a0dfcf251e863c6c150830f105e20ac45692572a2105d61ee82f0819b3b7c1108ffa8197041c77e40bbabea1d12047c6670efa3652041cf251e82023c76f403b988a2a0c6678ccb28da333201bcf69054e0a947ff4009806e00248d191a50e2200ec04180cb017644f4ac791a1089a28c43a4919f2592299461e84ef09ba3084ab28c32819700ec004805b121d02ee01d805f26c2243a041c03b0012243c02d890f085600ee00491a3234a1c4488480371cfe243c04a8f2b0422087c89e91a1077a1f148cd8feb0f560b14041803b049202ec1aa90b32e6204e43a48dbb233d02ee01b8009221200ec1248e7f1e56084489e821f2342243c04a81bf017900ee041846b0012469473f9109006e3cac108913d043e46841de919b0f561f1401791a30e221a4431c890f030e1adc05c88bd00761f5c246919d07ee01d46798a66810700247958009234a39fc8848037042244f410f91a1077a466c3d587c51fd6468c388890f010642cc09c8749233e310425492171865020e0048e7f221200dc108913d043e46844878095037e02fa01dcfeb234a1d248cf810909522be490b8aec801300dc4878009049200ec0418ed3041e10e4487803d1e2639fa041c037001200ec0658e7104923d1c4878e7f118632e409a80830e925cbc05d8c331fc612a488e40cb921e01b41248e7f0e3604c4840820f0176020c76940bb843a026613191e28107243c09886672bc20b5c1f4403b806e002417c8e7104923d1c73f890f012a1c6402a820d0436230c7f183bd224e1eac01d808306aa5cc404c87491b76447204cc13907d1020e0048e7f006e015410686670492243c04a80bd0016082a01dc0091ce239fc01b80550e32086c12488c31fc6448448780951b9a420409c911d09ea4e8488d40099e8e00dc4878e7f0446061c04180b90176002401d8e3d019a02643a280ca819b39fc48780371e8e061c04180b90176002471e803b04461d24065ca6505fe2fe411882f30c6a0f2460b83a5177a31043c38b5f022d02660c3890f017228c201dc009030e243c04180bb017259f2004c187121e020c05c8f47006e39fc02a820d0f8a00247878fe3020e29943a4850d14b601dc51940098f8a19cc2358f4703ae086c7a08f431c7e3b7c34886390d6e0e4c15883bd117222f445f87cd0996123479c885111321f5c4188f3b0f560fec1f5803b0dc21b7418983f7019a032c068865d0afa00241df8175276d020e7a380371cfe243c04a80990752448404190ef2b1e447cab6911b0f3e1d24212911c810702641d491231cf639f4487803d1e8e017caf8874504664474aad8fe30952042c0418439826242021d4cf47006e39fc4878095043a083c1d4915322aa55b48a7879f0e924544212c46d18550ea648780371e8e556c10e803d00be57c43a291e51ff6355475491e3046647742548c2b186611b426384c5246e47542b185ab2812564c9cb4083810648dc576423380be00f409a8448813300dc04c912304363d0a04cc03700aa08343338e7f0f8a08cc7a3890f01320e4c73d9121223a3c3c7f184f52236272421c947c87271f1410d8edf1e7a0ac408584a9077a3ce43d586e10e260c4a106c20d1e1e088488f420d843a086c79f4099806e01541198f471cfe02641068e7b1e1e3f8c11081070562447c33389c90efa0ef488c87ab062620ac44c86e1094e1ddc1c9420d841a061c04c803700aa3d1c73f821d04363cfc76f82b1077a3ce43d58bf9188208c42ba8c17177a0ea408b420d8e8a3b1c4878745006e015473f8095043606fc05f81391df906fe00595f4813300dc02a8f471cfe243c09182d90f8a1d1403cca6505fe2fe202acd150436083c78d403780aa01e48d191a51e561c4401b8249013206fc3a4919f08be10920dfc249121e243473f4099921e00f473f967300b704c4859403780f2468c8d28711221218e434880551e56243c0c3848309821d248cf820d08d602e435b88bd134e07ac483919d006e121c24b904b084a243c01e91a30e223a447498e7f012a078c02d81bf0132466c2e087ab009a3102106d1a3234a1c44884890f041a4684ab6919d08da) (ReplayFast.packedGroup 6 0x20564e187070cc20a2c941921f09fe105cbdf844c894f22345fc44838dbe33e418184f481071984941400580121c3400280ff09060a7c37981b51a621f64253844d008e493c12483131056495c40a874d2e5204d409183e901060b941df481580121f643d784a78e1a0b7c17083e907d61d34b6c851526be129a1f5c737028a0faa3ecce7f169639fc48782db12a5120e0028009036a1f6424147af828a11322afc015001a0212241c55f000a06d40048cf90f5e1d34b6c85090a2a497433c8483089a5ca409183e914720a92241c1b51a621a8c43b83f70e1620641df860d03ea010424147af800a06d467c8d3105f2061c2da80090e6e00140da8cf91a62157c43b8e870f5e0f7449347af8d0a1de43be969d0d9a36142a482a9098e01aa2afc005036a002473f890f0d460254acb80b5047a4a8c698855f06f63a1c02a80070c7b1a8c33086850d16021400d87790eee0b0a2afc3e9026221721f5d797028d00a6378876d0dca17b44ab87af07d619443b1877f0abe00a21f5c9570f5e077c37886e50bda2f3c0fa8531001a00a43b088268143242c433402990ee5ba42ef80288127113409182a480530284496863c800b1c3400483eb0dea024c6ab8c63000a00a43a68517010e0e242538d150899129e16d82e122ee0efc740842b11e50e266be8ba8805300241f58093000a07c425382db0b6900166318d5700121bcc37a829f0e1a39fc4878cff05b60b8404a80c314a22f545e68ba9017e092414e80d100520114024800500d60e249ed8afc812700241f586f501021bcc36f8d31060a061c4e481df0ce601c46a08b4107ba07546ba8041010e3024abd967d03ea21544cc805f012620526bacf3f042e3c6c16d855507f5350639b81452f2e07724e4ce7f19fe0b6c49289c897871cdc34580870db90fae0048d4107d61b94951823d1d0e129ca49966d2d620034384844c87d735046ab80091aea3a1c253874d0a0a145c04383eb17862f545e58bc9179a2f6c5e244a78d9a355c39b87792f2e05140ee84a69aeb35046ab80091cfe243c04a9597017e0a7401e806b1d0e01545e2948715f935060048d410fb31b94951823d1d0e255c1ee83cb123a1f646aac1f1121616d26a0c6df19f20bfc698c4ed17a13456b58868707f533fe73f890f05b60254a83805499f32fec3dd8bf6999b011c43b80bf01220a9265cc1d700d507763a781dc8bef17a42fb85112a9d304e098808692a704c402a41fb83c6013441341d985563fd2003c007041e085c88f4007a1de08748a94005861e20bc41589a703f6254c002800721de07647f141fb934e22b44a981fb21dd2fce8a8846d229d2eb630c97d2973f521c5254b9d878a198a5afc24904812d2e16f83e896830fa417287d8942f47748a891d30c624e52506c7290e5e477a503c7290e5a478a4e4c08700a9268655b87bb156516feb3685be92171bc404081df0d0a1bac9708779104e4b6400e82370661013e2c8888f009e242a4a1ca4d0f762922485c5912f6201044474907a38e47342398fb891e7112478d95b31e7d22fe17092fa917b3314666948716591f4e3e995c49173260c3bf48b58bde368a457cd51030d223eb36931490ef09ecacb485d9d0e015242ad3990395214e31c8f2890a3026488f48278de2020437586e525da0b0c3f1481f802a090a40ec6f101021bac37285ed179e4bb497085311681206e07c93c90cc5205640c8103102920667df82171f2d20567fd82171fc91f668698217212d1f4e4e881071c510a961528fe905423f923e1c60d0e150a961528dbe8e9f044c0868fbc8e373f8c7f983411fad1b767a88f3d02163b7a065c0cb1fbd0fde351866b169500261fb91a3234a1c4438d874f0dba158c61992130bb600242c780890bfe29940e88d93177a3cac068804127963faa36ec71b07ee468c8d287110dba30f23a7c71b07ee468c8d28711001230ac3cc91a72d621b343a7479f9b3e46723c3c9831e551d9e0208e3c8e9f46742398fac8e4b11cc238919d1bde467a38dc3f723463a5c3a247158d9a4672389cbad1aea2952387c0472cda38ba2a3c65f18250fde7a383f70a8e2c4436e8c3d0bb6484c48889e327da07446108c3314ca2d345de45639286158cac0454787ee00240ef87490e8a144427d85150c8e0204ac886df0ef21df4b4e85472f2e0514339806b089a15d469846dfa996298a35bc09b00c703d403187d88ca738b43dd8e3088a32be43dd8af487ef3d1c00483f708a21d1435b8c2b0dbe29944c186dd187a1d440e9865300d653ac8ed8c210f320fd48eb46df9e8e11443a2800907ee1adc5e9844d060a0bfc0c38bf90462305c4c187850dbe30f46318bbd0b1e1dfc08b87670dc305dc5cf46df8f7626c462046b788a21d141fb8f4700121adc5e98c2b0dbe30f43a881d329d6194c035814307d230846a283f5077e3cea36fcf470dbb1eec70b8c408d6f11443a283f7089a3d1c5e98a6505fe10ac5fc82d907d519c67e182ad1f2d19762b185650ce25152228c0092f2e00241fb8f4708a230ac36680090c8e3d1cb4e87790efa476c2a48c390f3219748eb445188a2002432383f703be1d2428d8b5d0a3a4974ac886730cf25a743bc877d0c7e15240af806a8cf330a43dd8c2c8ce72c3c3dd8b128cbb18fc29b91da8c7f41847b2847320b9117e36f91570556)) (q (ReplayFast.packedGroup 6 0x45ec8e782b7229912de93882070ee61e9a238cc7f0bda1edc2b2969488df567c28097b685770b0415d913488db13244a0851e88875e343da429b88de475a0f3c29b03cd1026b62847108da3eea1fbd1511e3604247f24097a2a23c6c8a78bf3085237ec3dd8dfe8117446c12b917c806b45fc12b911c8013011c8bb80c3017e459c12480910d2622ec7f540058012022c01a80052346025c8d087210f32469c36697612c3e12da004c08b006a00148d180091cfe243c88480950c720fdc27b91a10e4210242c792c90112560424680bd08864674124913d2b1e196cb0781ea89ef1a8c330858f2b021c047c9870487ef243c73f80950012022c01a800523460fdc8d08721081202fc27b8443227a563c5e944f78a0e4df425bc67918711026005803d1c225b5a1fbc3f7001239fc351890f011600d4330858f0eda102425b870505be534c3d981390b5a17ea25bc409121e022c01a80052346141c8cf938f0e4e047c90f895318551026004866107ee022c00291a317be09248848639121e39fc04a86a3017e002c007803d00923844795919d227a0844adc881310be27748cf84090a421c143448818881300143b680350b1e3a4474980090dfe12dc4138577275a05f21fbc90f1cfe02540458035000a468c004809723421c846158799234e0fdc05f88f10ea23084bd7879e87ef243c005803d1c22229c4e94097800a3a82045c00907ee1bcc372803501161d3428280810a22145c28e80052346120c20488b924ba4bb48ce80971f5a1134239881b184a2fc452e80d31fd5025e28b851124ba4674375850501024b84379851d1d223a4c0239177017e17dc0488097257217d4695881d06c9102637586f3234239fc4879597012a0a7405f9409001600f48ce82091e56229c2168bc887ef00d4045874d0a0a144428b851d000a468c00483f724ba467420484f71f5a113423982e1184a29747f580d1176a074485944f7a346030c8bb85551c5d1026002803501161d3428b85110012147428283f724ba46742c791a1234610247d6844d08e61a8c60d870b085a1e1c98a4409a4ba46742c791a30c5a1c340239177017e459c00a80911fd61a1c4478f2b041210b4910913c87ef468c8d0862d1cfe243c88483f701861a1c89e8f0b04923cac32d8057179a2f2c5e48bd50402257c3ca8bd88143161c2a5408b806a002439b937d000a467c8d18d570d0a1a2c204919d08da306c2148f2b036a021a01ac005234600d48d087210a0602843cc92a3234e305cbc8933d022d00d62818f930142001440a8a31006a2f4cb019347022d00d600480a1000a468c393919f006a1c3c22640358cc2191c346843f233a18dc21186a3246621dc4338d8909ee3eb41248feb0e4a022c01a4a318a06002495188268a07028400291a3182600243308503014200148d184f51a621c9c8cf8a310c8e1a342c8843f233a1de4b4e91a7209628362a48a0c946339fc487910905b60b7c89e83e9042204e45188f2a9827468439084f48cf32c440b3815f2095028600291a3001219e4379876d2546209c05091a1009a3a1ca77913d123a086479589c9930638ba050c0090cf21bcc0504679800a468c0048503139234c460991a10e9a1b348ce870f1f5a113423982db05be19e489e83e9124a08649af8f2a98272724002868516831de43be969d0d9a469c2a4904b233a283629b806a9393002428180051cfe243c88482db05be34c489e83e92b1e08448d08f2b0d16304a281c005001233e46988e87227a07e460587bb180d028600486e509061bc40408685055e140c0a280a10899140e24186eb0de2020434292e10eda1b9473f8503121d266602785010e15257e390895dab1e4e524a9d47d1f0924b6485919a924f033c551490b87ba42ca479c2111e5523b639091a091a7309c7d648b98ca238ba446c1091fd51f661a0904a8f973c941508f1a89c32c4c0398c228907077c0f18e7e86bb198c43b842a800b120c7c980050f96281c241835d17f22f4c95182f9182e2c440c384e1187a1d4408b875700d513869518c170f0a2c44004882717f2257c4ae876d0b921f642268047017228146158bbd11a613842678c211866164445c93688fb3305c5fc895f12ba088c3518247001a28145de8191075a5bca3e5c4831f26002442e84828a0702543bc82c289070d7400284830a06281c62084f50f06318c0e98bbd07d2045c1e087690dc2305a281c48306ba0014004866113a61f64323828b11e213d450683070a06061c38086a30b69120e1ae800500121c1c2418a0709ea141c253c1d3271d120e00284a70012270c383835d0cc21c0c94186a11cfe113402389d30516581418085910a0658f420b80b909ea4df408e87ca86bb120c7c9835c90331bfc04081e305be0aba1aec483000a0024367881918c6274c4468a0718822ef43c18b11022e53dc1db87690f5a23a4476884125260d749f38217182e0f048e5488d800a206424180090cc22234323828b0f5e1a8c170921f0e0122360048661000a20642418e7f121e1a8c17087011222487c3bc8cff0d0e36744e848198dbe34c418584f4890700142418a0714ca20645fc44838012120c42ed2a3104e1ebc95186a3048e0034bca48279cfe1a8c11e481597f21efc5fb4483800a002438384830b1e24442538815140e299440cc2ff17a5) (q (ReplayFast.packedGroup 6 0x469439b919f13ba10a443087d502b601ea188c6910f560b042a34201a346442431c80571d223a4c4878e7f012a1c3405f80bd08d6092418895b90d1e181c348880d102608048d287dd10be1cdc33081ff233e0a7c3cc89dd104e469c8ce8643090e125c467837923260d4c8cd4393805e4e1202dc0830a4e016c89e84b3000e260c1c944b38a4e5e5c041805b1d163a24293890f21de00f43f3843c80b7149c041805b115e085c2598006915f468c8d089c92b1d016e293979700b510e655a8f9308a1016e2938083121e578c01e805b041e39ec21c843c80b7243c01e8e9100b610f63bb877d27d610f404347b3849202f2293c083000a1ecc89e8f1b00aa0efc323969d20761df43bc86cd02c2149a42cc3a922a9085671a8217042a3cfa388c71123491f9e098833e8753011c1d447b38106086422145f5898e149e2a4806a8a470f743f142198432085c10a8f3f0c8e1df43bc969d0d9a3d147778a0d1e75086679582192342191c5a044b3a3c6260c24ec79923cd115601e80bf124a021a221c05511e64422041c34b0105105eabd870884eb01043b68d871a5904fe1e580f8810722bc2fa87bd01060f9c13a813f010e112c4af898313ad09d647f83e70f7a09d424e909684eb1b341f386470ef25a7449f8726810722bc3de85f504ea0f9c2218083027e374cabd8d75082e0c644e1978712bd105eb1b913303cd020e3de83e7088612cc19083190a4e148cbd68083082e1b34bd1845500961de42a487278fce01aa259c4b3063a020c0fe81f1138635d2041c1e70a06020c42c44b3865212cc36681f127dd12ce0f382cd10b1110e259818706420c6422144b38d563de2221d5e7088612cc08b444389ea110c05384508d5713d405584428beb22bc13a85f50d5626f43d9872704ea22bc2fa86ab06321b3414d881c8e4f455439391508f6722bc2fa82750d561ecc4dec6cd09411ece22186cd05351aae18c8a9f0f661aac33089bc953f1ef461c95e68beb22bc13a85f5249a128414d844303e21eca2fac5f5030d22be19188af063e340c62c481d903a2a7c3dd8d0103f236e2681c1fd249e183ca564c5987ce09d41918d7e915f0c8c0c382750beb0f9c4dc45bf8d6a340a24ed0d304323bf2164c0410b7e021a13ac5f5012a09d424e82c9115e04dc099831d1c32183c4608c4d0f7922be2fa8275012a0b2424e87bd0bea48d401e809504ea522462c45f58bea1a8609b8321115d17d66ca803d2cfa36542fa849d06960c6414283db056a579c3508da312c91a8635086ab0896364c6f546a1938657e43504da387ce257a6cac5f5050a3164669c3e7067923fe62c87bd933e23fa3a0c5d10af60684913853c8c3b0ad46698cd10f7a333a2fac70f030d0e4e1c99154893b0c9c6ca809504ea386c0619489017a00f424e87430a0613ec18f82c92c0e107cae2896507ce0f6ca8b85f4893b365413a8095018602f40248c6b0e820c7c70c96070d4e48c424e85af0c39367e0ae903b20c60b0482d461d8c3a0e124b2c965199d0e161ed83849b2b0f9c6ca8285115d10662c897c5255610626cac32313e327c40c34d938a4a59ac2934d918f722ada4cfc7b9133d362616982cf19e5361e2c880869b07191c1454d7f9ee6061a61cc3e71871110e70e87bb1c3d0b2670d96630592110a6bec7bf0f722e926bacd2b23c61c448f24443acc6110a6a8c057272934ae38b872123d133feaf38cff11fd34561ed847099ff0f6c1624cf1826600f4b2949c599e6271466746a18cc21c1c38189c30d424eac1454bcd867a2f346684c5987ce313684b8efd042242024f8c3e713e130e69ac8116984f45448bf82b723c1216642c8711224245541088f4090b3455c89182111e851ece3d991df0e4247723d9c7270e56478a355c6ab23c21c448ef46ab8e3a1c9c8f4467980ca03da1abcadb063e11ac3a184fb091a0d5c0458679133a10b442c8899184e087c1ed912122461ecc88c86ab1199309e6648cf101a62a1a158c2b119e92f361ef82ba85732f3415c451d9e4a14747a14c13a246095c8c24bf38c1a08223dacf3d1d8a041476f42c58f6a47947fd82c523952aae68c8aab14752fc67a78fe28bef17dc7a1435780ca0d5a4a0c9411e1d022e04591d6885f2f348ea82b9885e3cea15ac2b905692f3621384291e7d2f2e7ad8fe51ff600cc7f14bc98066196c2fd8ec48f4f1e9c84b4adb8e4a478a518d1dd223a087c79e495fa102425c10990d2857f196c2fd42b985723f941598fe885730afc15c913492a73c3c7a0894184ae3c9215acff5229a0ad48bd48bb806a477a45cd1e523020af47fd488fa2f6446412b91cc903b361c3dd8d829033081c102860d001607da40acfc31f2e0adc7cf440985760f7c27b429b8812477c14d8fc08fcb475c7dd825d22f91ed63d9821f1e863b7c1628f388f67448c7f182c522311e9e7bc803321011e7e1418205040e08e4bb8860d2351196632c85fa8067196c31986772a3a00ca281c5030fc91e56b318d9127fd1e1e1028207002a58423b9d6631f691c9688f82572301140e281821304323c3a387c3e71aa11a1e3dd8ada8cf33ff431bcfe304ae3fa22fdc633043e583c21045f79e4a3d3c76f45f5989a3f7a290cf251e860af476f451d856e3c6a281d11f1e7e08448a944f798b2425a15dc4f70576455c159918489ef) (ReplayFast.packedGroup 6 0x2472014c1d9005a1ef49518275104d0026002800100b6020c0ec87bd1f264a8cbcb8826800b000404180930e9a1d14002813d026a145428483e9089a243cada86a305be00a402087c303e9001604180930e8a1d34000800504ea0022002c08301261d143a6800100b60014056896503f61a8c4cc808683f711342378096815b243c73f809508a900160368483000a1bd404080872af608cc49285910882175ca83844d121e0b7c170804107d259b403f81d5120221542a4818b00d6057c9a640938106000404980ad2f2e07ec4878e7f104e00f404a813107d20dec31e41fbaf2e243c73f8131169502b603d8000812f0a941b240938002020c3a4807b026a5e5c487407b8d16021a02bc45f0ee100be1c983e880131bcc4878827053611bc1e283d103aa0fa2000c05b01060014000802f001200ac0168cd10f7a4a8c4138b3b00ae01ec8aa879922b25d840ad903a80f74a8c6758785031e0a84154836b109a1ff44684057a3461e648d3976102b6412a016cf930f7900ae50388ed23450026017800100b6020c386874d001203fcb6c85150056015c03d8965005a024c8aa8f1b22a607ec43b925d1f2e453c216847319dd01ee95181bb12ad00b6041805b000200bc386800901fe5b643a685150056015c28480050466259415082ab055201ec92e809701261a8c43b870b0c1a219cb4e8249062e20bc3eb881d120e18fc1ee802d02ba433c1fc90d2812f3c9443b8491103901ee487812302723f7a02bd13d1e564684188865b24ba0faa015c00101061d3400485152db203fc02d802f0e1a0a7c21d8315105e22cc0158f1b22a607ec33d925d085a453a015c29f062a20bc45689a70892215c02b91e303fe1814015925d090e4754170917700623fec0568fbe8057447c42895b88013020c02d8001005e1d34265870d000a01ec7c992a3104e1b3400480970402455478d9153229e10b433d88b110b62674015846b199a3e5a100c4cb05420aa4100835d045245ea100ca8f150a28dc9bb818f0f0a597204bd2a3199e331c69f8b2c80131c34004843a80f7020c02d8001005e57141d48965001201ec78d810d020e3e5c7f295572a42068c492835480f71d3415082a90852125c086809710ee01ec1008fb8812f0a94853809722f5125e15582a10e9a483c7928edf012e01ea214c2a905f61d343868e7f08521a8c03d9557012e1c2c90791192396195c2fd40098e1a468c89e8f2b2342196c31686771162227442d83eb001221dc7d6802b0e2900268d191a10c5a44f432d870d089a459c1b280090d26555c20f846b1e650fae4878e7f2212565c12485fa8753020c02d8001005e5714386829f07d610ec24b91551e3604341d48f96892f0a7c2248057020e121c1708ffb1a963ff2243c44d2d62011c0fa862b272a12748f14449853e3d0479f865b0c5a19dc794889b1dbe20c4170830f04a23c9221dd1a3227a3cac8d080571a950fae14f8e7f05c20fac2148f1b020e3f92214c429020e3f8c7fd8ffd04c60afa214cf411e1e3cfc4298ede87d7468c89e8f2b2342015c316895c87270f2c1bcc3c512390c468d18f2b23424674316842d00623e1a14dc90f104e04e4b32422987960f1497d835d05490806226842b2aae285204bd557168501ee06583e9117e0f0c331402f8002016c041874503b1000602d8083090600bc8aa913d0e5200040ec89930f7a3e4c95188270c8e06ec1574001805e4554041913d0e523c6c02d80010e6e454408981fb0d1601ec6aa86cd03e2253c04b41fba27a4554769839321dd000601780831e36016c3a480010c8e1a2c0fd851524ba5a743bc877d0be907ee02d8083005e44f478d87490002216470b8379089900068ab9155227a1ca44878ed321de2f8c0c38ecb000211ac711402f80b6020c01781d90f7a3e4c42e41d98f7a04be951891d00cf0f2c679402f80b6020c100873700ce00bc36681f10b6a05141f58d55129e0a6c170881c805f3a8403387370d0a19fc3868483121e39fc04a87790efa1ddc0fd812f07d2073408f891d1daa48bc017894703b22592017c0ff053e54fc18a8187105e1c643e88057005e44848f58fab069a02dc6ae9060805f00bc3cc9124825f39fc351890f012a0b7cae588272a360dec42282c280cf019c0978d551a8257120ddc3cb123904be39b868b1e56467c03d810f028a3eb203dca8f150e571426a86f11515019e342890f1cfe025403d87790efa1ddc0fd95c51786275c170806707ba0754ae5896503760aa4097407b80f63caa100c6850d16016c0418483000a1d24100822916ba1454ac8925d04665a743bc877d0a9201ac0ae843a84530804386805b01060c440f885b5028a385c11483798aea5712188c70d23463cac8d2805706210806041874900b6120c487820106f22d7409181392b22117c1f4863512ca0eee1e0891c86f3020c02d82010e92243c5f1868b0e1a1de470b95c513ae0f741aa8f411e1e1c647a1920f077508064878e7f012a1d24795910900f6145410080b51a6d0d4e7a38711234508a67a08f4308920ab432f86911dfa0c3c1ee882b1e7222641144311862224b2017c263005e18e4adc938d101e044c4168f63239108068d18639234a1d2428a8123018a3fac1248c5d2ba501ee8d19109005e015c487870d000a08040248045233a412c485919b0622)))) (q (q (ReplayFast.packedGroup 6 0xb3e88f8fbf04aa4602162d11922f609547dc42b780020adc2498e00856f072c0ec800105120ca44d88229054b0f9c86842298452343c54784df09d613c46828cfd2e7a33d2114c22909e627f2114c4e71522341c277973d19ed07660e5831f07ce0f6c67990d7219a5bf484b41cb84523a9c02a81d904523a9c02a803d000e578c0e5843d1d12083c73d422984520c840c383e7189a04cc11ed3451ef108a66d183e7189a1de47358e692102436421e834d007e405a106caf70f722bd20ecc131067e42020e5c00700aa578c748843c828b025c08f84f6821344f48b382b723490406386873b0d1647848a8917f2b3e307c79e40cda7fe1e24265874b09821a2c3739296800f001c89e958f234101562218055227902360848efc80070a9c187882f1056269c92b800280573cc47eb400180563e4c0008e871c2d00d665787bb195500ae00080cd028a00040668229006a040404681d9039608f4366927100560b5c1f481cd04f6083402f8041027a56f422789a2841b072c10683fb00965dbc152420d839607d4927860d0c220c6c1058ec91202083213dc6512cda1decbbc800b001e082c0be86190cde169c440423d808e09ec927422f9d0e00da114c0cd006a113402381010f7a0004b3681f52f2a1834308820b002e017c4808335041b0fec15240d7a34a459c7f5919f0952035a066c035121e39fc04a8001041a3e4c9518709019908360008101006a39fc04681d9041a0b5c0ed83bd1cfd083601a8101000239fc04681d9121e00ac1f48131020e1de4afa8901067614cc0f9d61d011d03363b68e7f19e64ffcbb882d70f1608f2015c035000200ac22680cd03e607eeac39663050507ce7c980cd806a0004015890f019a051610382050c1a002c0fa40cd806a0404000802b089a02341a9890f053e10e416c87670535023633582db250500de01b8796805700040468e871f2600d4046800105b639fc023966d28ee0a7c0d581010f7a493c12495fb0b6a1b340d1802b08d610e44e880cd03f50236000808d008e0514b378206828b02341148035000205141e487b705e219b4b824145811a011c114803506a6040400084510ece07d4306970505e20f74056408d806a0404000808d0289076eaef8106811b0234b018000811b00d473f80950202000416c82d7170e0fa40468145a8ee0764083c20d22123cac10f91a0820300d4000810103e6041c08080350002076c51c83e9028a5ca20fdc1fb1e55041e0008101006a041c0f9d5870899041e00081010cd6081c0008035020207cc11480472cda1bcc0d5822f0e9a1c34afd805f05c2068c124846b091a27440fd83fb0fa5033608380cc845f0004080958703e600d43d741f38002040401a81dbab0e39fa080c03500021d1408081cbabea002cbca4101806a1d243a28001121e39fc0808139077a0fa2080c0350e8a0004b0180350e8a000473f87c5170e243c04a82d707d202360f087770efa49c4afa81d5001601a40e585b91169020e8848f2b233a1f7c8ce842d234100e636e81011e5500b60168efc805300a43da4035800200d4ac3808300720234000803527f635d4000803503e60b1caef879f19fd02360008035058e580a041c32300710176306860f103e082201cc001006a0b1c3c3403580020d9401c832100ba000401a9183010600e41ae8fc1011a478c12491e903b6577c1888f4083b71a5414f82cf03b6348c8e6403980020d9401a800103ce206402e918323d21a541ae8d75030e00d400081e7249a1f948f180831f82023414f82cf2b16233446388c50fae208c117835f06c618ec17b89670f6e47ac07180390d55020e191808280bb00041b2805d0642000401a81e710320c7402e408bab7a34b202ec00106ba017404582c506320c467398001006a35d414283db08e21142045c001006a079c3b382c500ba09241ae8d75000200d479f8ec5062239cc7a185f70a4220a455a8bf90f9a022a188c29f059e0b441b542c586460172045c0a7092901761ae8d75000200d40f381870ece0174041832905a2022c142c3e70059022e6c48450810700d400081e7063e206201ac00106ca00d40418323050a4484000808b23c6076410f96131e81022e04183110001020eabc89f0806b00041b286a1006a0a14abc40358002584c000835d010635d401a81d9063209241ed8e73058a2ad41b5807116c100d60418187006a584c4a94035830e1c946ba8329030e304c34880c308d60a7c16782d1111e00d44669249118e022c3eb899c81070c9c191831f0186020c1ab866b05c20822041c083118200545f943578e8614346788323030e0c9c1ab894087270e4c77e41099fbe042486843938df6434a1b5cf251e7e17dc7a18f390d26348a1b2c2d31d0d0d76000870f030e0c4618c9602806b304c31b80352e5e042472042e180164fa2152d04b234e0d148c9429b8856234a114c09504f65222100c06b0bbe3a942e041ff8ce222ac7628a251f85016e02d8f0e83f7468c8b391a1233a18b43498e06820322348cf40cba3261f6488440ad819642ca049c42d200e2672041c28529110176762825d1e49016e0f58f3a805b3de40808fde805300a47de81011ff100a608781091eb5002602e927e800b0aac93286088003020c241805b00020014004802b1326076401680290f7a4a8c4138041140a) (q (ReplayFast.packedGroup 6 0x4025869d00f6598c0f1811505ba1afc5c39563079609f4177800712390bbe5c3959085bb599c1e4824085771e5416e8cf2824f0624a398594820b3fac082919e822b01ec000804b0d3a09dcb3189b1048101ee000804b022a26d403d8127000e04543de420f820600ca085cfad02163ef20aac1551e39049e0258001022a01ec4da83e712be1ef2016c3e700590456025800122ca049c00081150d82061c03d874b092656542868515000e1c3402595c5010e0a6c04d8189053e34c40528f890c66083a093c3270096000408a86c1024e0c7cabd81888067001c89e9109006646820ffd19d04c2446a0aacfad1f2e18bc7ad411580f60554003874b0e1a012c000811504920a0415d81ff027a1e9c86941ff80f6001c000804b050209240ff82ef025a0fa416e859712c90bbe0a1845f07ba0bcc4b242bb800204540258281049201ec0aa800706361c34ae282bb010e108c17780a71a610bbe0038fad1f2e3e247df867118850aee00381ff06a60aec0868f7d1f2d0aee7878f1b17923cfa0ffc007227a44245e491a0822b01ec0aa800706361d2c38680010096061c08a80ff0612146c69880ab03fe157c15d411580f60554003800100961a7436582330c92192c315818706361c34ae280a90186565478e8fad1f863e5c7c48fbb05f61b5c9ca820f2502014c043807f1162108c01f89ed0229083e7cb8d511d890556000804b0d3a09dc365873f24d20c9c043812780960004410873f00f61a7428195c5063e386401440e1948e3d6a03dc04b00f64594000407b800201ec093832f0f7a03842458779127e083c03581671afa057c0aa40e18002012c070807b024e0bbc19787bd2bc619040ec8779041e5684b9c844500861a3420595a7081d083e27a893f0ca6059c2638161041e5922197c001009601ec320968085df0254140803d057602f2093c07b0002190493d804a822304440818ff880f7012c0f180010d3a1cec260864101c21cf417786c12ada01ec33f862910121a2c2af877d0ef2049c09281cd07ba0bcc123922f0eb60cbc5f2854900d6592426391d108be251c67c8161041f083c817412785020fa40a4812724860dec1bb875a863734043dd8cfc85df01ec000804b0e7a038415d868b0abd0aee34e91f3031230ec1f4407b80f60386070831b00aa1ef2154ce7b1d22098472a4155a0c61c7c82540e186360154000804b0e1a1cec33f80e104920a0408795c5029a07341ee891d114a25944a382ef241e0aa48a640e180960c6c02a80010e7613040f1869d0cfe190431488090a5e061c15d8309029a1b2c72b8147039a026c0c48f272ee603843bc877d12ea05543ad42bb830e012c000873b098219fc29786410d3a078c1ab95c50576043c1f49667245e551c41285ef03a90d5e39d870d0186043c0ff8a5101562a2218dc0010c82012c34e873d04ee1b12154cf7d0552473a177d13d234a0b048cd410f85de043c8cf874f1e79043e08781111e550c2692096192952589408f82f285df3eb43a78ec485771a74a5491f301360a6a143cee3145503361ab835c80970334000804b02130104b41404b9c2e012c08483a9043308543de41098212012c00080cd0c9a1ef4b4e87790efa1b342a4821900d506fe0ee81d908a1042600080cd050e07c2025c001019a19340ef804b19e64ffcb5283cb0b5a1a643c483d90c525644184404b80020334a5b870d021203fc19385990492012c0df8215227a459c8d28f2b10fa3eb2025c0010212033419385990d8252dc39d868b029a4974b41804b0ef21df41ee854905da0aec035821912c9042600080cd296e0d8c1d482152b8a0c6c4b282ef02110ea600080cd06d70a1c2cc436380020334a5b864d0e7a1cec0ee95c52d3a1de43be86cd0a92298410cc219098d022e020808a86bf010432681df03ee56f44ed8d2c861319744409314842b0854184913c86bb469438b91a086af1c7c39691e4837f0c240df81fe861308541844353884a3f0a184c3bf1e3506fe18b81bf105e22b41849157230a47941508856867f3d947dd85371f890c267248f2285df2054086851c83bb07747958fad021e467a0ffcfad03fe3e5a106c0b904190ade96d8e370665083677a818683b3076438e872f234907668cf871f23c1072e3df820c828b579c3dc95e8825f1cac38e91e4820328048ee40e58d36201a066c1cb025e03340e581d91d4e03940a2896481cb0bbc17680e5077503360ec8ea703960004066810112d6025c15d80910f7a4ffc1e585bb01f25e2c0d1c4930945040606681d91d4e072c17683c9150204041ee81a32be64d820d1c2b721ae1c7c85941019d4e00040c380c31d4e124c12681011a1e0c2438e91a4820313cc2778d072aca33da066c1d91d4e072c000833f06a61afc0d187a30bda31fc67980cd0eda0f2c1ec8357012e309c04881012c4203e425c81c10cba15da1abccf30796598c6638cc5256231120d1c0010d82259404b82bb021216940de81a32d310d4e0e581d91d4e0cfc000818706a633cc066876d27fe0f2c126869909263a6c36596990ec6025c45e435392ca061c08482fb2b890cfe0ec81cb06370bb4188c3c1053e18d448e42b78492435c77e90971efa42ca0ecc1cb03b20c9c18e840912d507660e581d9056e0c441948bcd07b60aec4e243118632061c17bc3e70479) (ReplayFast.packedGroup 6 0x1568cf8ff923ba56cc8a840418d2e3bc405c89ae803300641a580148033016400a85ed00960004037811502220104089849900aa4d8401e80610032286c21e405580aa3d2401c81c101c2114c08b8b3b1a1e33dc0b985c9297d070634b866124e61c1425f82268227012c03780410222016400a8ea702264a8c20b411380aa043c7a44041822204540378059002a000432694b7136a5a743b692a303ea1b3402083cf03ba29840828097022659343b2878929dd044608a806f00b200540258001022207040dd9619041906ee0dd8ea683833ecc00a411180de0054000864d296e1db408881f5008205320ddc3e9173a05220aac16102be2c0208ac015254601bc000804b01de04540708007167633ac285858b1a1604863ab8116822b1a5c7784113ac92131c150917d208614dc8c3411187ba2552077c6970c9a1b0a037c059002a00040258697254603bc08881130916124c08a87050a4a18342c897b100de09d4abd87090391045624984bb243a021c10a829b1e91044e25180008223005407780590002012c34b811109fa1c1430692a312ae01bc0dd411180b200040258697022259fc3824111802a03bc951800100961a5c25d86c30c9a001c7d989e5123904165308aa9154e1d5c51d40ef80b2000402586970c82198438284bb0f8e289a060c69703be19340f640599f260052021c1cb08a1005600080c10c9a5e1c000804b002a010c02c80c104321a5c5eb866124e61c0407480ef097e12ec60486cd044d030602c8043002a012c00080c10d2e2f5c33082e90e020fa4074810181e2075202cc01500b21ef2070c0e10e5e1cac8d040e1a33e1cb48ee4059800203843268059008601ba070c05900860054060c0070f79016600a800100961a5c320866124e61f1c3804043800203044108043025604841b58321047a061a021c04b002a000434b80c105aa1c0c383841b2ed60164194836b0086140c6694043810e59f42c88043089d030600a800100961a5c0608321063a1c1c381841b26ea0d82060c001002a01641b58da3018209dc1ed83190c39030606080150002012c1b5818706520b3417b40c1802a000402c836b1b462a04144832904520304025800105120ca414f80e10d8e192c9f782a481c311ac24c849323a63cf408083f6818355ec144803d01821264249806080b30054000804b0d2e19045eb866124e61c04b9e86c280af447c0f591d48067015c0888104802b000400a86bf00961ccc39887350066032402c80e100de08cc08a814d02260324119811507d20e943318c7b2b8e593c6984115839a34c42eb95c7273e0634401929126050386000804b0e6a005402c86c10d7e1ccc398806f06365714070810e8227070c75340e180da571411980c787e634c2037c0072f0e085202cc03300020054124804b0e621cd438694b70502001c02c80ff023a047c1f482e912ca01bc3e580e1054243bc063915281c343e48c080c78c663e9a037d13d2212468415f8f2a80b3000400a804b0e621cd4a5b800700b21b0418d803301220a0439986972b8a01bc4b280c7112210641aa87ca818f1ccc39a8e931d2244f48cf91670566134c27484e5233626446828cf50382276c25f8f5280df012c00087310e6a52dc00380152b8a016435f82490e661c3414f8eb90ed6042c208823300c2031c187882f134e016c089806f142d031e003913d221246846178c428067000400a86bf00961ccc398873500660a3c13e81f50082118410a829b2b8900ce00080150492012c39987310e6a1c3400380e105262f2c08a95c5018e00cc0aa831712ca20bc15589a721de27548a9415585be08c41f481cd123904560038bcb041e015a070c04b00021cc439a8007002a0a0404b896506220baa02cc9950f76263a00ac00100b235ec00a40c79f5a3e5c0708fbe802b000402587330e6a061c06394c90e8e01ec0f18731000e0164036870d0d2e055469881150d7a202412386a704860054006855f2b7a5954499877f2a561c2a123cd310466078c00087310e6a3ae40858167083a056c6a4904a822b001c0c386cb06361924055811482ab012c00087310e6a001c3998187018e53243a3807b03c6016438686972b8a055435e88092af606248f98595010e1bbc75c83e9245e551c2c8975282ab001c0c386cb063619240548114818f0004025873500b2061c063813107d252a477a40c7807a55ec05e4061810e4d842c88061089d016600085990002012c39a8731042a061c39980592992043c3a381472b89016602580010e621cd410a81870e66055424c8453048e000424d848909321af4235804b0e621cd410a87330e1a031cae2814b039a01644b29619012d016602580010e621cd410a8d310e6601ec229870d0d2e0a7c37780590562078c92088091d724b5c085818b0c9e01aa158c21507760baa063c6dd07ee44248d08c2f018e4672123c74722de093415c82b082ab000402586970d96184432482b6822b001c0aa95948217162c3b0877e80b33a2c73e8ea91cb20164319895c80f70fbc1f884c280af042c7ad404b8002012c03d966300ae26c49214057822a015c025807b00021a74b3182dd057609f412380cd000e26c46684247822a015c5c382bb0096000434e807b2cc60b7413e81e327fe26c4b95824712d60054006808500a90aee025807b0576))) (q (ReplayFast.packedGroup 6 0x140f080010e622e1cac880070e7a1cecaf880392b8a57d400586410052061c0fb82a903e500a600c800503c200043988b872b22001c39e873b2be200e4ae295f50016199c35d853103e65a0c0004019800a57c4000801906321b2400286671b12001c02186410d1a00ac0148499008100ae000801906321b240028d89000e010c249802c8033000400286670c82001c0f095f52be2006c00c819f005600e4021402b800a078400086410cce57d400d8019033e57c400380430536124c07286c2803357d400d86670c821a342c881e10d2e286cae788092179001e00383270002001401a8007027604cc00c9603026e0a241b29619296e49c4103890906c211ac1c9802a806710bc706402b92d622e4290806f01c2024a00cc31d000f000401a94b7000e00640159619006e00cc3a581350272041c0308964806700acb0180048057001cb52802b000200d4a5b800700321d2c09a8107027258940b2891c80570014af880050cce082c029800700021cec14f80191daa1c3401a94b701fe078401580312c3a3e546fc8531011d00c6124828101ae0c4c41592570bee086c018402b800e001401a8ed5003203fc698823300021a2c39d8667053e52dc105802b00661ae47ca40338cce082c000864103c218a429886cb0ef2023c4808c931cc100ae029800b04921b04140840d01ae00cc1864019800a3a1c00282e5000e1bcc00087330e621c3401a94b7014603fc1f48131020e49c4afd82331a622424480815b083a417c015905c800f000401a94b7000a001cb0c8019000e01767438004803300dc4b5960303b5001e0008035000e0064b3183c92c1101660f086670c825cac346401980320012003c001006a52dc00280070f7a1b2405b849309320164083805f2b7a49c4227808480b3199c320868d2be201069388226800f000401a94b7000a02e414087bd2cfe082c00b805f00d2041ca7986410d1a010477882f10d361a641e08007016206742c880b5017210fc3bc81630a9232e41004057859e042410f95df0a41015630b86ca806b00d40608005064e0154089803501820c9c000800500aa01643a5851500ae1664753869d00ba1b2a02bc03501820c9c000800500aa01643a585150a360924077811101fe577c1028f9d020e002c02981cd07ba251ca1880832396015c8e340ef955a5d2a02cc6670e76313a02ac0352d4a03bc0c38035064e03040028001022a1d2c28a85991d4e565434e82d70d960fa4325813d00aa041c02c831b015634c2077c03501820c9c0008005022a1d2c077916505ae08c41f481cd027a041c48e4115864e1cecaf88146806b00d4002800106420c741f381870b321e1c11e4109a2463f8c15e90f8806b030400280350212044e23883dd1f39042601a80c102120012088c69d04fa19344334109840e580caef82051f3a1834066800b039a07d40848116806b03044d880c1000a00043de80ef136a0b5c1f481cd006a1834320820b00be041a01ac69d0f7a043c36282310222033427a811715b200d43dd92b11be90446333868d2be22eaa077cea705e203bcbcd410f8d9259dcb3f820b0016005c02f974b2d06080c32081068213051c08384cb1a26343c5e98c5316760edc40040ef87ba366a060c005000219ac06087350e6657bc0a340c1800a0d9400295871d4e19ac0008a3901de030490e84fd1346051a077c00101de3a9a070c12f0e2e4782037d1d91fee0af48be405b9fd209547f140599f5a3d6c7628ded1f85015e8e78ff51bda3ce202ac1ff1f75012e8ec911b23aa196479d4033905e20ac4d39257006207ac8ec8ff71e9e45f2018d12317e243e2017c9a70fae016c02b8421223600c41fc401985ca255a00ac66b03c21bfc704400787ba052a002c0010096005400c86f30de200bc0198005000e1afc35e8d26800f005402580190de21bcc00280010e6600bc07c8d1d12fa1bac34b9560800b012c00080190e621cd402a8007002a1bcc0199619005e1bc4399870d012e2a0c6678ccb09ba467c7fc91dd049a00148a84055802a012c00c8001006600bc399897d0dd617b434b81df0c9a011c1478bcf25c21b2c298849b278900ce01780150096006437886f300021cd402c806f1d4e1fcc000804b00321cd40378ea70e62001c399803300a901be00a801900b200bc1644059805e006400a800100961ccc4be86f10de61cc439a8697021e085402c8ea711ee015440d87470d7e4bb202ac01500960064379802f0de22a2c54780010e661cc439a8055254655d202ac70d04921b04adf805480b3000402580190e6600bc00a897d0de21bcc0ef864d0fc604fc000864d0096006439a8731042a1ccc087802f002a1bcc34b8a83012e09f4433402f802a012c00c80010e621cd40178059296e0474098800700c327941bc83e880b300bc00c80150002012c399873500b2049408481ba80b300bc00c80150002012c399897d0de61cd434b814900b23a9c0f18061024e09042af92a10aca15c4b5d92ec80c31cd475381e30e6625f435f852280b3000402580190e661cd40a4801512fa0162017c06100de047c00a804b0032000439a8731042a00ba037c0150096006400087350e620854399814b039a4a8c48e40618002012c00c8735002a1ccc4be8147029a016475381e30e8e198c35f83c509b501660ef864d0a45) (q (ReplayFast.packedGroup 6 0x4ea09ed487172504ee0c38ca91ed504be0c78892825b04ec04781d12572059c09d806b025a0e8409b412d827604bc09681d1257201ac2c780bf07461b245ef8061197e0fd4271815f20e104ee09785e503a24ae403585290b1e316c09d8a5f14ae296c51993d5082a1da40b9857d270d04ee0e892b90b1e316c097812d0bca48ec2d7806b0a5204ec1d08783027a2c2c5818b070ebe10545ec87690afa173431a887f038a05bc445413d8afe057c9ea8885111221a43e7813d07ea01cc21993e5180504f6606875717fd04ee0e8812f025a4b9c05f80c307460f0c1f08087006e061c3d580a90d6a04ec0848d9d00ea2c1a09dc6d91d99017606480d300b904de3dc8b110242305a097c1d125723d2c91d85af00d60f540e2816f0f724aa4588412d8bca07442c780bf18021da40968c1b025e316c08e412f83a24ae4035857d017e30042948c25082a2c249ea8173270d04b605f81d11e960472093c2fb1ee904967bf80a9010504763dc8c2a822b1d743fc88830fdd044e0c681a70fea4914a17810e82230edcb71410f8f72045a086c09310d61be2084c0711b3904060558ca481df02ac35a847d045503b63d088e127a903960ae902529f61e64148902081c33d2c2828c972d86381206bc3e31e9503360c68928819721a434f40c7831e27ca060c5a30f4102fe2ed894881632934057c7b91495024ead187ab03650246589808f8f722c42046c7b914fd022e53380838f722992037c7b9192d01a661180618f72308202fc1730059015e0c6817100ad01760e882a2800b2e542e9967b174211d49cd800480b31abc35a8c9a80af15fc5a2815d030101560c885e680a737247bf404b8afe05740c09356808342a4865834d20fd00ee03b8d3280733be485c821f20f900de85a8f7b021a3bfa019d51301d900b60ae8a108057100411340198daa315a00acdb11b8e25446e040078ebe0cb444340058ebe4f542e68b8c80073af476682571d810006002800700020b447394001800a001c7398001000a001c16c80650056049460494771d4d000600280071ce6001c002802b002a047c00094b705c60b64016870d035601940f097052bea183430b86190c3619b43a58107069e124cae286cb04920064208876500961dfc001859106a90056002800700020b64753802d005606ac03297052bea1664027874b0d8204b400a4031a90e29ba016c001006200b4a5b8005000e0b8c0d5806519e657d408387bc806300147398006805b001c00282d91d4e000432682e32d3a00b401581ab00ca33ccb8295f5037e1664b4186cd0c2e1864b3f80cd13d6003cbb78481091e0f3c32983811102075c752879303721702017c5c7158100b60028007005606ac09681cd023e07642608e73000e00140f0800105b20b8c753864d2d3a0d3c3de84f5021e09ec36683cf2a0601aa015cd4507d1000e79f8f0f1e563c947a18631000500660008007000a0b6475382e70e96124c0488535019a0b8c1f4829f049200642c489ab017e5b74017800f008a55044178331061e032a00cc493002b040428f4007800a001c00a95de800f00140008019005600b400380151a2a1cfc0198030806b183402a403387ce0232018d5c513421cf419181870f0e148445c8031043e52dc08440319032015a015c019005a0054003800500020ca414482771a2a051402182850a4100660168b87002a001c00281e10002006401884712b220e94019829b0056586401b83cb134a12dc2c5803a806700b400c80050002001c00a803103c22e1cac8874b099607ec4d280370b22162c5538ab314762aac53085cf26c900c6018829b0072586439d803700562592018d5c5134200dc0889603020d00660168b87002a001c0028001003207ec9ff803700b225ac066802b156900660a28019008500b600a805c80330a6cb0c8036802b005400c802d2c260012016c005002a006400080af0632061c16382f68033005418c831f000a0b4c00c800700021b24016848909261314000831f06321b24249849908a652dc00282d31b1200c43de8a31025e5d6c019402d802a0c7c00280071b1200b40214031a96e2a041f38392805315947d84015803200140038015006200a43a584cb0002017c5c3835f006a01b4105860d0c2e1864336808726c201fcbb7859108821434753803f0efe1b2cbc497790462169c2e196af02de0104029871b0196040c7c4821d1f7d014e36f894325122bdc56192f3159d0106ae28233018e0c6a01ac03100be33cc3b682d701164d84753403180be57ea014c005002a017c00c80070002082c30686170c3219b4043807f0b2200fc3bf975d0d85005600c801500521d2c00380010062124c01a8281018500d601496a5000e00640008031296e041cae280ad002a05d2018c00524e200a4b528019002a1d2c003800105365714083864d2d3a45942cc86cd05e21b0423683c707ba16ac13d962b0e4d00ae14d94b7020d00a600c8001005600a414d402b802a26c40038042802b00640038005000219ac00a87330de600e400280010416002cb4181072b8900560008019002a00a6a5b8107000e00043de8f49034600e200ac00505b6000434b800705363a9c32680150085006600080190e622e1c39d873d0e1a001414f800703c25644afa95f100a600e4ae28029296e00c417040298032) (ReplayFast.packedGroup 6 0x1ac9be85051bee056c08c40518222369a01bc10d011e02fc00a8037021a0f8c08e92b900d614a49c785e50afe018407781710106141c0af93d50f7221fc619841500a236ba030c01900c2043601b81b5146600dc00a81b5149e05c41f192b9255201aa028c7a9111500de01b808f006e0f8c00a80bf16a22c2457d810d00a22c2a086c019160e00de1f192b900d6006400a803701de05c4091806081df1ee45de403787c64ae40358019002a02fc5a880ef021a05c401b8c1d024701cc9eb410d817e005400c83e3257201ac2bf8b5101de2ecc5db8bb900e610cc432867d27a903be60d8bb5169a3092028d42b10ea21ec436880b0df2283c57f83a1160900de2e987830bce00dc0c88b4d181a0e845ee4019803201443dc80d711e2292a02ec7a108e614fa028c7b900a2017405385d70032035c1c6811301ae0054593405d8f72006406b80bf1725014600c87b901ae2c4200cc7b900320f8c95c806b0afe014406b88f1002a527c53e401980a20f8c95c806b0032029c02e40e5811a29f202ec38d02ba01560d089f50ff1014606b88f101061ee400a88f101ae00641f1858d2476170c3c180bf00a20e8469d80c317be04940c34051977a30cc02a8c16806f134c0864019871a02fc00a80d700320f8c95c806b0f72326c08881168033035c05f811c802b074495c923b00d616bc01b801500a2017447885fd17c253f45c68b9b174e00645b1405d80ba014400a803703a24ae403592e70996163c07280ef18b604565268b8d174e029c3af86ad285103be072805d00a2005401b81d1257201ac97384cb017e29345c6967b1736029c2be875f284d039602e8051002a00dc0e892b900d614a491d85c325ce132c05f8f4b09fe2e9c5cd8a4d0d5a178c22e80a708f621ac0638b81074205840b3813a818f1e14097405d802a00dc5894051802a00dc05f8b94802b00dc0e8923b0b5e170c95c806b25ce132c05f838d00a2017447885fd17c253f4057815d02ce031c1fa94b3110a222443787ff01de061c1d0801501ca13443ab8de881cb1d5c6fa4015802a1ab408b40c78e0e36c47028e0f1b021ab436a875720ee34ec6ec40af984630d46208d5f18ad017601b805103a24ae403592e7099602fc02e80af02ce03945638adf0ebe1d5c0808c6c815f02bc0e892b900d601740ae803700a215fc97384cb017e13fc0b380e5158e2bbc57c845d0ebe1d5c35694b915a602ac1d08aa4815f074495c806b00ba05741c6803700a215fc97384cb0b1e02fc2f8870d18b63d2c0b380e50f822b7c57788ef07ea1054b5e875f134e14ec0808421088d017601b805103a24ae40358c0b14ce05cc02e858d18461384b878d3280bb00dc028858f14ce017462086ad03a2302c95c806b0afe4b9c2658c3508ba5c3c3af87572972306405483a117d101760e892b900d6316c7a58c351846138402e8a1e80a300dc05f81d11b724ae4a43806a806f074491d85af257201ac97384cb006e23c42fe8be129fa02bc028814b018d0146057803700a20e8c19081d117c217f447892b900d604dc3dc81170ed205cc08a855d287e379a08ad43f1bad02be01b8be1017e02bc0a3405183a24ae40b38050815f00dc5f081d1257201ac05f816700a204dc3dc8b47015d014601b85fd010223c40e8923b0b5e16b495c92e70b1e02fc1d08a8d197e0f0c091812909c6346c9a8891500a1031e5888b0b160e0d9c62b40af8f72377a01bc1d1257201ac2c7812d027a00dc08a87b9015e031c62d811715ba212c56840c7815e074495c806b247604b401b80c7022a1e0c2f285290b86291451e8d1f147d02be0e892b900d604b401b80c7022a4b9c05f80af02ce05840b24115818e00dc05f8a42818f04b401b813d03a24ae403592e70996163c05f81150f72031c08b8add0ebe50fc0808ab115a1031e3c180bf0b1e074495c806b247604f401b812d022a059c2bf815d0bca14a42e192e718b605940ba94b310fe031c3b4817311161054a1f8aca818f2afc0638ab882eb2aeca1f8ac882cb0e841e180c3030e02ac35a8f671ed61eac3998f6c822b15fc2f2852915aa2af43dc93d50ed205cc573887f1116316c20a8ae0806f04f409681d1257201ac97384cb017e00dc08a814702971ee408b87b917160584a59875f10fe0404423818726760e845bf4115825a04f40e892b900d602fc0ae816702960e84072815d02c900de096813d03a248ec95c806b0a52170c97384cb0b1e02fc62d81670f0605d405380e5006e0e8408a857d07ea05843af94b3284e21fc5b58b0d16f104562f28b8516ea347c5b34037817e074495c806b025a163c62d816725ce132c09e817501ca030c1d18187151a0f0c06483e1010e00dc3d58115170a1d7c08041158df248a4a8240e5814e0e340ae814b034204540724175817e163c0e892b900d648ec2e1812d027a316c2f2852902ea2e3c5c18b6902c21d7c20a857d0ed214f443f884711164cec0b78cbd16ed05d60e892b902ce04b409e806b017e05740a583a102cb0594039843482cb369ca1f8dce8297030c4e58186828f1ee45c94127814a049a09ec1d1257201ac7a5813d0f722e7c08b413f8f722b9a09ed2e709fe07447a5812d0bca48ec95c806b0a52170c05f81670f061ee408b8161027a029ca438b9908ba04ec1d08b7f031e213a09dc0c30d92))))) (q (q (q (ReplayFast.packedGroup 6 0x486c5cd84dd0be6153444989f308b614e45ca4179871e063c9aa933302b24a1c5ca414d81ba039e3dd8b8081bb01ac0c786f680571e34015407d87320002015c02b0b96073419380dd0b06056c03e83c32c7e32f4a8d8c7b2a2e05bc1c6818701b2060c3f68b2b2522228c0d093710146132c0a6952d1b1a371203ec583039a030419385cb0be21eec03e948f2ade2cac6f488a3073a4dc46ac800109aa37841d18dd90d82249203ec5f11b4a37041ce818f1a7e000437b84d5099e0e8c0358db100fa36e206ec02b064e07342f785f101ba58fc65e8cbf18f6159c2b581872d2a08cc0f487bb16e62d8c0fc82f9122a43b206ec02b039a030404083270b9617c43dd8b8116e60e7419680dd011e01ac6b1857b1a5103761ce818f0f0a2dcc5b1893d0465030628480c10ae605e406e40c181ce06540c9402b839a172c2f880c1032e0f0c63d85512c7e32f4a8781c7010215cc06c81a7071a5d042c187bf022e0514b9d815b291e1fac3f68b2b11ca4a44451931b26e2356426584d5037628bc7078e1f00564d420ddc769076a5b22060d7410f7e045cab780c08373045c5b98b53165e1b4c1ce8301234906ce047806a83530ed41d38b80834f33741c341a3864a146c345810b0d761d3203ec3fd11e900ae03e802a812f08bc04b419183f20ed489f408f839a0f1ca79808f29f906065e0800082330c0c08c410981fe04220bad6911ac100a618f8028814317640504165800a318a0a5c591144104fe16c867882171dac085413d8932370a09dc627122d04de5118a94825f15a4231412d8d460b0a094c7911539049675f8e468247531c643411d8bae554208cc30b1659044e739820502f64ed2088caf9076a2ad2086cba7076a2d82080c707174e2d8459d8b990db64572070c6f518c1037e3608c05193e145406f40d7864a02d406740d18a2a1d243a5867f1bf1033e28d8d42818f0eac1d78b5281831eec6fa40bfa0a246b429b91b6811f16bc2b384bc811b55d43b940578322015a041c6b50ba61e8202bc3ad2f8500a637983c912da1bccba783c9293a0d3c2d6802880ab1624201400580960012028c0cf06063fc2025c3d512ad006603a8a1e802b058426b8ba6800b012c1f18005257201ac00a857d293d00561c680bf002a006402583e3000a014495c806b0a52218c9c784cb0b1e05843af94b3020221fc444888318d21ffc46e83a1191e1e140c789f30f4206a465186ad014e141c62d8af880a34ae4035857d293e3272002c3e3257201ac9c784cb0096006400a80bf071a014407f88f12eca141c02a8dff1c1e3814356875f08ba2c5c0024051817e012c1f192b910c601ac9c78019002a0e34028805700ba1d7c58b8a4c80bb063426580a701c25b0c0d387fb0ffe21bc47180830b1a017470740839c560176356875f0b3d015e2658a7f192e029c070858d02c21d7c6578ca30d5a117423d887110de1ffc46f80c10351014664e8ae91bfe06342c6949f0f9238542a988ea8097006405f8c2d0ba60f8c9c792b9099601ac3af804b18462f9c2e6888510de014453397650a0e31049b38c3480a30f8c95c806b00321d7c05f8c2d0096308c2e6888311ba2214437887f10e62f9c9c784cb0ba600545df858f071a3484a158be9186a0e8462d8c1918821e1435687a0809700641f192b900d61d7c29480bf185a174c00a8bbf071a035c2c68c41186a1ab422e804b074230643c294231261012e00a8019177e23c453383e30b1a30d406880bf185a117406b8c410ba625c45f440379626521c6054019871a00dc02883e3271e4ae403580830032015c3c187b900965d94283805d1731012e01b838d0f7201441f192b900d6020c00c80570096163c0468c5b149502363c1838d00ae291402ec18d0a5217544f9887f1931006601b8083031a0f8c95c806b0a524e3c1c680510baa012c00c808d2eca141c3c187b91c0605843af805c811b14a42ea81610ebe1e0c3dc8add16a22b5c02ec9f30fea21fc46b805d0351020e1f192b900d614a49c784cb006e01442ea804b0032179400a805501065d9428387b9194205843af845d2966040443f8187018e0e846464083802a0064025803707c6015495c806b0a524e3c26580510baa179404681610ebe29f4a59810116a221fc5358a77074211740638a7080c302ac0d093cf12d1015e0c688e680ab29ccbb2805480a3012c01b80bf071a014402b813f0ea201ac37e814680af015c028c04b006e006400a80bf036a2b5453a81b50fd2290a025c037071a014403080a709ca012c0c693330ff21fec441886f07c64ae403583f50b9a1e6423c404b80a2018401b804b002a0e341f192b900d631c4037c7b9164d0186028803707c64ae4035857d293e012c02bc015017e1ee464d4051809600dc00c8015071a014405380550baa044a02ac06f192901460258019017e1ee46fe404b871a00dc025805107c64ae403581610af101460258037003200541c683e325722d4402880552d862e1202ac019071a005401b804b07c64ae45a88b1f00a301ac053857f02ba06843fc8b2b00a25b0c0888da880a331dc1ff8c4a809700dc00a80bf00a20f8c95c806b0afa012ca4f8b208097005405f838d00e6057402b804b190a0e8462f80548097015c025817318f1014600c80bf170600dc00c80bf0bae0054648838d00a2) (ReplayFast.packedGroup 6 0x4040e1808700ea0e74795407580ea2e0c5c58aa31a3204644cd41d99e5e3c647768bf503f205520e1cdb72d7e487c4dd92fd137e0cd2080c70700de04040dc81c3073a2d640668b6283af02c408885e90b1e072c9098087073a3614795811900dd072e10396032d2a18343b797790efd06fe39d88a68233346403a83b316cd044608c82ff16c1042624588fc80db29445278a5714aa070c532405d805e0e849c792b924764a8c2c793ed00d616a40b3805d074a0f6c036810902223d2c5a8808701f20e7405641118222057425890130376521c62341bb86160bfc48241118222068c59d8b1513362cca088c5e92d2a132c03781bf037604420dfc161022e3b6c5b041bb8b1a03e4383903516b22cfc5ad4109a572059c03593ed03363d2c5a88087071200640848eeb1df20bfc0aa401995f62c245838b0b01aa00620cdc0910116521c5e2408b80e25eca036c3a5257201ac9f6806d022a3d2c5a8808b149a28ec5228a43147a2f6c52041158162022e258803080db4ae40358a4f277e28ca02ec5e90b525a540b385c300d60e84aa083e904ee09cc191833d00da022c02e815d202e1e74810405d8bd25a54265805d021a04463dc8110821b058408b810d2031044608a8b9480bb108c2c6806f00ba1ee4080c101022d01761ce805d172901be0378b28811702c40ae819b010e112c5018a29022e044480c406d80da022c04880711dfa1e74783406d80da5ecc04841a3988a12c4596419ba8de403a030c19b003a01820ccc611066902e66be8ba2809f0bfc1808af4806f2a9c1dc8a6e805f013c01b802f0786065c1d08b0f017208c418c94fd2a820e049f08c07290e30dc2c59545037e58aa05cc02f006e4a8c61f8bd107862fdc6038113076a07e43dc84f518f60c8c9878a62806f00bc1e1819725460e840158037046253f41c3920101e21eec041cb1317aa302c5339743186900de3dd802f0786044c01592a307422fec5ea8c0b03f200043df879b18f613d436f8323006e0bfc0359037228e162c0d490ec805f4a8c1d0802f04620c64041805507820e041958bbb187e1e0c5878171180e0edc3b4835b1086210494988e92e6a32d43d64083874200bc1e082310702550418c88d9010603742c595450332155432487610eea0fa49728d4703aa02e49388f20810700bc95187bb07420f0411883810a66550418c823511b2302c4b18b13290e01ac2c59545033206a42aa86490ec247dc972922f05265e24041813c805f0e8402a802f25460e845878bd117762fdc4ad8c3f12b20ee43c18c070ed207e4a2b8a9700021e6c3dc86df108213d419088e903761eb461886cf08d214243a587490d0a19fc3bc87770d7648bc8af91470eb60a9c1bb9138805f00bc027c3a100a900be95183a109da19cca7b802f0f762efa017c6732bfa1eec3df92a918162fec4b084f500d60c8c0e586df129e30b40178c230d16068c28d874b009e19ac37688f9099e30d20e5c58328b248241ff41c98072087410d8f0483870ecc0fc979883330e8411894a70702066478f41c1adba261a0dfc1a9070215541498f1f2a4e12644b941a98d9a5d84b368545001e3c7c97e40b9846255042aa88812dda02e408f95f6834f07e41d9930e83434ac45b441838306068401587bb191e2e045298da483431eec0d081950b06516c0d0c7bb00563204ab78b28832b4ac45b941838be204764ab839d0239049e0b8892281bb01ac09380dd254601ac0b0802b0f761d7ca5d88890f9e32046928b28829b2b1c9918ab6826f1efc3dd8cae824f063437b40dd80d60374093818d0dee01aa093c02b02c21d7ca5d8c7511121f3c6928b1c823b0f5400040e794fe50fc5374033878e00ca051c3a30301020e3b7936c80571e340154055873a0002015c08300aa160c2f887bb02b60e7400083a1030e00ac0bc87f91656523c0b68cde805700ac02a87bb010617c41ce80010742061c0ad8583158e523ca4387ed00d64a4441a858b034234e42ee83e32b8a543c0f48c652a85020e02a802b0be21eec1ce80010746020c07380a319be55bc67640a386460e740ad85cb00e205b4bd9841d26822cac03580a3014e37846d288a30bba1b049b288c9124a569426e8dd081cf00ac02a87bb15a655bc5634083873a1efc3dd85cb0be2010c6fa818f11b61ef2030c237070d015607383c312ae053409387bf2e7e04ec18f802b0be2250c07383c30f760e7400083a1030e060c0ca8b9500aa2e6c1f180e080ab162c37c845d10d621c4436886f00c221cc3ff88a111be056408e88c92422168c5c6854f01061a2c257875d0216032498a8055026d06561d081870b1617741f18837032732dc1194183899613741e68b9a829b049c3df973f005617c44a1806b02c205320bcc3991b1d05363dd875f029a171490d84dd1735049e07383c312ae1efcb9f802b0be2250c07387bb073a2d8c49a893700020e840c380a502f2060c061812683070e841e1819708ca0f8c093841f2a2d049e1f083e3024d05e61ce806b1ac61d7c3a0414d8f761d7c5c684ef0b89039e3c680e7029a1eec5b9832d005629342f8838f0002063c2e58d7d2e7e0e8c191878502f2227c450884725220db49aa943b2666088c0ac80a3172a1774b9c86c10ec2220414b4179805629340c785cb0bc223245c681790fea211c96f81a916c6)) (q (ReplayFast.packedGroup 6 0x1495c83e927da01ac0b383d3034e316c7a5808703520bfc0c58785037601c479581771e3106ee5898b0316122c2c5ec8b06835329640d48a32834f0174028809102be0e44825417783f205da028cc190f72305a00cc04f0b1e001401793dd1f26255c3b6804d134a0e941ee87b125724fb49c7806b25f6069c0288f4d2d423d2c3728737010e0064a02949303525ac43ed40518a1601440d481b9959a1d5c5d741a98eae295a028ca3316022bec58880511611069e52c8bed03174ce45fe417f97f607e4605416d8ed22a6a06ac0d50e260bfc5274019803228ca045c3b107562eba031c06317d60ebc6054075811601d40bb408397da2ff403ac06302fd013e02783db06460f8403a805512ae053203ac04f06460f6c0178074809f00bc0d3804f1f26020c02a83e307aa0e740b6818f031606a40368b6e8353063c7c981a900da2e941d58aa08353063c03692b11649062e4a18af7287e2b0a0b6c02f1be62df456787b900e2056c0368ad9083a05b40c585a1031a029c3f58c8b1bba21cc07081c70d82379406489252a6a37520d3c083005e30540278c071f2601e461f832d07561da454d800117760f547aa4083805e013c0c181a707c63e4c08c87bf0f7631046058083256203845df41a783063e4c08c81a38722000208cc7bb1831013e017804f034e0f541f1811912ae32240d18da11586372c17f83af2169068e0d182ff159e250ca1f8af68233298c6038bf702320bfc0bfc1f902fd069e027802f00aa01e400041a383f205fc1da8d8a82ff44fc1418e871ce645a48d582bd1fd9013e0178183009e0f541f189570dbe19cc03897b30f7601ac0418c0b17f6162c2f581cb2671013e0178183009e00040bf83dd011605dc0fc81a30dbe19cc17f80712126577c77c41a38eda385c1e5804d281e3a1c0d180f903f20bfc7ed80d5149d068e07c90931fba07e4389417f800200bc0c189570f760e4460c417787222ff2045c39117d9018e03183a7076a3062031cbed07562fea027c02f00c60f541f1808b009e255c0a68ad9216a1ee46c5414d987a1ee461f4119980e2fdc1d38c1481170f5403ac18300e9018e017800100c6015403cc3911829018e000818300ba01d41ee8063009a4ffc03c8e870ef2424c85c86b30426260c83e40798f3642fa03ac95700c71efc27a4061980e2fdc4d68c1480bb017403c40398072072477b82212111013e0278ab30616365a02ec30106162952017c061005e01741e083a1046255044f14061874201741e082310702550418c802f0bd248ec2c793a303a2018404580631222141425d814d0231018e29980f500ea018a08cc8a52cd2183430c86670ede5f42045c53305e20bac33595fb217a01d600b92ae80bb017401781d1197a05ec2b38a8d2a1e32fc1e18197074201d419183210bfe180c2d692fd2a824b9463384ff0efe0e1430886190d1901d602e802f03a253fa028c6ad00a1017601783a100ba0c843a881d300d6599403a81b5128e274c0d1808b096206a2045cb2f167a2c544fd8b3a80eb0e84017805d0642074cb32875100d617a403a938f0b1e06d4283851902ce072c045811182ba043e1ce941f209640ec3bc821720bd02be64b8077086d022ea7b93ed0afe022c0af93d510fe22243e7818500ee2fbc41e8a97021d022e0578c2c80eb0e84017805d0642074cb32875100d617a403a938f0b1e06d49f6850702ce072c383806f0372022c0c681110f722d82088c78302ee23543dc883f172632c45cc408b96c60e740b081f9207501d60da809080db175c1ce88da80bb00bc2f483a100ba0f741f392a30b1e01840e5806d128e01d404581110bb24df408c817f1aae069c28296dd010e03e41ce829a82ff4a8c4a381190b1e0e840a6921302fe06a662a87b918a505fe0b894e9100a2cac9748cd708ae332208cd7dd14d10446035816702ba0e7482d408b874201741ee83e7005e4a8c2f4858f039601b403a8bc5290e01ac4e9937d034e14141c44075928e2bf459e8b15165a2cbc3c1839d0956466c156914c80db00bc2f4805d0b1e072c95183e707ba0e8403a806d1aae069c043811100d6059c08a815d006201c40bf81a91ddd00c6018815d0afe022c2584115a9ee4aa2088c3a1023101b603a802f0bd201742c781cb07420f7495183e702220534035816700da057408a8071037605fc82581a98fda19f43cd87ee829b01842ec81c10d9a06a4966411180ea00bc2f4805d0b1e072c95183e707ba0e8490985db2592021c088806b02ce01b40ae811500e206ec776411582ba15fc08a80310117063499387eb248a0534a17803680db022c036411192fe2d3c45381090ef24b3203ac02f0bd201742c781cb07ce0f741d080751aae069c0438111023317649be854b037e0a72088c02f00ba0f741f383a100ea069c04392a30bd2163c0e581010222355c0358167038604643668b2315460e7479d41198bd2163c0e5810102ce355c04381c3023214149d192fd1366507a08cc1cb020206340b38087022203e40e186cd02320bfc5cb8b568233076468c892702323fb20e1c1cb114e1de4a0f41a79aae163c95183a12e1a4bac6b585170d161764aa092bf09b21d2c11c89db237a2eb43854111949a28d451e83b7073a3612080ca3316062bec0d38b0080eb17a42c781cb25460244058811103ae) (q (ReplayFast.packedGroup 6 0x5840034015802a2e6a027cb8b0f722e3201dc147172900c601680310afe01a403b83f502be52cc01d80cb11090136190850b07921db49ff8bad24660a6414a85b5016a34b2018c757180100b65888b09160e10c45854029874a059c035802d08b200a42588031009a013c03b803b07ea156429d404f9bb21ee46eb404d8b1e00142f483c90396022a018c58f000a17a4642808b02ca072a014cb7f16ee2dd40148b78805b2c145fe8c0d181e057c0b9803a805319d443c4027805e00a40c1802d004e33a46888cdb287e2ce2013c02f00320c84014802d0062009c3c2818f030601541ea839d039a175c0268b6f13be27846e5815b26a21ee456c80c101ae36f406f8dad1b6a01dc0278d6929e6023c0b7803b00d5013e2668585075e1b6c256896f0ab61fac0c2404d8f0a063c00c8321009a013c3ab943f00d628b4047404f927a345a026c18f174a24f497995671a2d009e00c81cd005e00a40c1802d00aa0f54a89832113ee27e46f993510f061ee40068da116fa37c4013876902e6035c6f28dd501be37745ec855d036635da018c0310306175c0268b6f18fa06bc6e5404d809a073c772404d964a5e9c5d240318306322cb4697dd16f900b608e802980520064190802f005a1e3433981cd0bde0e4400083d52a260cc40188bd112b6301c61f8757065a0eac0358e9f0b16023cb4a806080630734afe87bb17aa302c4b08757065a4d44035800b011e0814031817f229500b6014802f005a00c403c8c07187e2eec3c287690dc100c63dd80ee805b00a44ab83d5034500a60178c1502322ff45828bc7129a252c60a804d12ae3e4c9ff83d507ba2fb474381f90002521c3df879b00d6305c5bd90a080330064014802d006200bc66a804f165e014495c81d119be311cae897dc80a300b400c802f00623354597818f00d615fc9a7404f805a00bc00c8029006233549ee8c47072e2cbc37e806b1f664ae2018c02d00520064018804f00a2017c03592b903a250fc0e78c5480a3063c51b8b3d0bae1e1404b85e525e61ee499d8b150aae2cec42681d11aae2d4444a8b3308ba2cd2027c029009e00c4016800512ae0f7495c806b02ce0574a86404f80524f74018801925622c52018c02d00520064017803119da2cc40b992a900d64ae40e88d5b189100c600c802f005a00a49ee8939189100b600c8bc5003200a40178bc715fa1d5c03592b903a24ac45d44029803200a402e8cda805300c40278019005e014402e817319d224741cb802d00d600a400083d507c63c04233402993220eac1d38d110052333a02ec051005e060a028c01917a20064017891d0f1a13b2018c019005e00c2027c019005e013c0188183073a33a40c788d10f0a1fd44238f0119b60da4a1f83a512ae3442027c01912322f42018cafd03062ce200cc04f00a20f9c95c806b06320c8c1ed8019000a17a4017834b00ba0e5c2c7938f02ce072c0188d090bd2163c0e592b902ce4e3c1cb806b000a025c03794cf2a265dac198816120b640ec8319055018e0b041968d6c80634ae400281050062533cbb58d9f016100c601880b080bb4ae403585d1000a48ec0b385af00ba01b403a81c502de0284038815d26fe1e6c80b40a197021ee45bf4075814201ba036d2b902ce01ac036810d0f722e0202ecad30f722b42028c04f0b1e0064002802f0bae014402e818f072e01d40538071269a05640ae806b0bb24df4774961f19661b343bc810902ea041a053c397000a025c05381d125720fa403581670c6a0bfc0b0904a814f0e5c0c78b2916361ee499d8b27109a355c3fe93331641025e1cb818f032a0ec43dc92b1012e045c0358d5726fa068428296c316d5025e9a789ef0f9101d6017804f0032014402e8785072e063c2c780050bd201d404b80e703a2059495c81cb00d6059c0884097872e063c2eb8005005e586c37e9349198601ac401815925222124b0f86cd13fd01d651e8a4d0ed224f43708a3b02ca28d202ec00500ea025c05081d102ca4ae41f483d300d6059c17f805c814301c40368c8f18ea0e74a43841d00d6029c3dc937d190a1444646406d831a01b204bc58f000a17a45b28b81073a1ee45bf8d5716ee033458e81d102ca4ae40e5806b02ce022a03ac58f000a17a451f815b00ea29c40e881652572072c0358167021d01d6b0d97dc80a3013c2c78019000a00bc9ee8f9312ae1db402689a507ba1ec495c93ed271e4bec035816700ea01440458397015a021cabd95071e96142c14c408b88b2043a028c051020a0e5c04b40758e12003404a8d2f069101760ae901280a329c451f8ab929f22aa200cc04f005e00641ed832307ce255c95c806b033606a200cc04f005e006402e816500a204541ee8d570b1e00142f4802f00ea035407c80ef00e2022c080806b0a5a28742ec937d25d6141404380a1125e3cb4788829d08fe0a4cb8f821d13b61cec35b8103200501d65828a59176201d403585d926fa4bac2828c0d169a304208ac00525720fa403583a5020306a403a81b901f32c4c57d816d1605014602880ef0f724012077cbbf2562302a06aca572562293a041c0ef177d01d6582948717f9017600c804f0b1e00142f4802f039605dc1ee81d102020454035937d00ea01746ab85050a2e03e406a808701423a0439d829c80eb020c03a80631b0905de2f4858f0396) (ReplayFast.packedGroup 6 0x2022078c013025903be00982ae81d3004c54c40e780265caa06fc01308c9035e009926a81ab004c9a840cd802648ba065c0130c51031e00981cd078632f49a885671a1a101a016c0c70ea201ac0e98005000e061c0da938f27da141c28c816717be1b244e9802d0736057c83040c7800e061c1cf875100d6074c002816702c2405a060c0c1225a094c8c740c184da096c87f40bd800e3b5a04cc0bd223e02648d040bd817a097c13691b0817b44b4133910e8173129405d4061800e01840c340af815e393a05ace951d3a3972058c7b9195502be1278e788157394473a82611d1d029e0098af30d8a188434b819e8103440c1358fa880df001c0c3804f80de26e2011c0af000e020492780a7015602040f780072e2e0f84057924d00c600140c3806b004609e469e80dd009d008e0588ce7004614dc69a40b184a209744a240af810202b6003822c8157019c1ea80ab015e020403183e1000a001c0c381ef12ae006404e815b015902ae0578007010249340318005030e45dc1b783e11a0607f492781f12c6e0a7c306800b12ae00643de820b013a04940ad80ab20e241d47798a01207902be04080072e2d02b666c9044814f162c53c408180ce4a8c00280190bae0e3404e815b014e00ac0408136814f001c0c38063014e00141f181e91a7a422a053c00500961ef2050c15b013b5d0405c40818b06286203fc007030e0f8403dc3e31acd01b61f1890280cf001c1d14063800e1b22028c3e3008f001c036403ba70602946d54023a2d63e8a00dc12329aa444a008c01b0022001c0c381df03c20794011803b03d20f8c300403b80460044002898f0f76255c4ca402387aa004200dc01107aa008c00880050036277c003818703c6077c0f0898503d2018c4db896d0de61eec4f3401b8022001400d402387c2004200dc9cf13bd004631281df0046004430a81e5003e006c1f392b913d21d9419d401f800e061c1cd80008037001c0c3862103c6077c008801f0c2a5324571801b0d9500be2cc924f008e1132012c26b21fd008623580a90d6a1b240618fc08037354c05e4013802600bc010861f0c46189c30d8613015d004e003801b2b1a184c00992a30169006e003802f0042006c04083ed0026187c012862707de186c30984fd013a01ec260803b0e064a8c36284a1023e02c2017c0810b1e5604010801b0102187c30980050a0e163c4c4807b09821b0c3b6938f13b2047c09586630899008600d81b507de020400d970b093e25ec4c68067005e001c0c383271dc20084454806b00a225e44ad83b9073e5b8a017c01b12f6001c1938ee1005e22a40104067803625ec781893680a30374aff4021800e187c309958d0d9602b200dc0070026184c0fb80670c3e006c00380210486184c36280070026008405e818700fe02b200dc067000e004c01080bd0102009400d805101e20f1c050960d2a2e0304003861f0c261b141f180a68143019c30f8613000e1b140038013004202f40c38613019501460038013004202f40c3861300a2032c03380070c3e184c362405180ce001c0c3861f0c26014406086c50141030600380130c2607da050c013004202f4053800503aa240a033c0070026008405e80810c3e184c03380a1063e1bd409d84c10a0a075436581f71dad019e0038013004202f404083f10c3e0fbc1218067127603cc06384c880cf187c00380210486004c05e81870c26030403380cb815a07dc03fc0a707ca0a32033c0670e7e1cd426040678c3e001c010824300ce004c30981f7093e0204009861b003601fc1048f17019a140439d80ca819b006c30d8209002601fc260949917ae032e453859c8183187c00380210486004c05e81870c260304063807b037a07dc06587351235032e00380ad07ae029a063c7330e7202b2060c3c3000e004c01080bd0102184c26084fb016b07dc30f861307461b2c05340678102188c3138613023602d45e7806707b102d601080072546020408d823f002602f430f86130d8a02b4040811b000e188c313861307b60ca45e78cf28163001c0c3801b004a0084009960d0102187c31186270c36184c08d849f07b21b141128996815f05a414340ad800e061c009861303ee225a053c1870c3e00840f3945d00a2090a050c08109f61bd42604097a20e444c1a2902a811f124c964408b8076050a03cc1d3000a599203ac1d1000a4d6a037c06f04da09ac7bf406f9ede09c4845406d830e0f8448d40699eea3de412f8f6e80c70be488590f7056643b2030d45d2c0e2b8a02fc52d0bba02dcb6d405da8ba3c4c5714055a68a55fc11e4051859a0b2c5c3404fa5460062026c3fd029500ee0748a12805f258c06e8a2c802b0054017403794ba00ac572403194ce037457b4015802a29b41da8036805f2b1c53f83b3156d00a6bee8a7a804f009c1da83b718dd009eb558cac803300643dd814c803330fc3df8c40802b0edc01b400780320c840178027000a1d440e9806b036a278c2c793ed271e059c47883e90b5a170c283804d000e005401483970062057482581210e5a1ca438f905f20c249cc831403196761ee459e4029966233ac6718ce109a2339200acbc715fa1d5c5e24007800a0fa49c784cb02ce4fb403580290062001c1d284b1024205741cb904b0f720c0431a80ae800f4fb41cb803b009e15f400a87b9022e)))) (q (q (ReplayFast.packedGroup 6 0x8c0918dcd296e018c01a81090c92017c34b8327000e06d43bc81050002082c45383991a6104260038153296e008c09380a30665008e084827f00450426003812702a60cd41f18007014652dc020402387aa008c00381531976373409380a3064e042432486990d2e062478f813d071616bcbc4419baefe09ac6b741959176065412d826d21f906568c68253225506461cf8a4e80b7016c0ca4025859e009412c819080f3001c00281d3005a01e41f483c900e201820cccfd123d209ac89740d38dc6328c0698c72832b3d647ab82531eb506461298f8c809f373402740c181822b6a0c7c64d00bd00960128fa4817f243c9bd9331021e02fa07ec58f01f90636a0a931d001e0662017c02f1d4d04de2c581368317026c09441898a364a920c3d5730a55060ea21800682f31d640bc40b783c602da03cc07900590426084800683030f841c241038ade040a0bfc6d1022d05e61bf8b3682cb059473b8e8304ce39ea0b2c16504be09b474c41659d5a098c74841018d6a2972034c10100d209946a6410180d242cc135907c816f198405b404d809a0594be6810081f70dd407d4097812e05e4824834320a505e61a08f5e8083010480a902481db0e343af85cf01d905de247930a82eb1d54bc4416f807e450cac9416d819a0e2a0b4c5b70a660e2a0b2c7610a8505767318e5b0682399a08ec371023905667318e6504c2393202cc6a300b104deb81805e822f045c01085f10031045e0038399004200ac06e85f1000e000401181370f7a07a408b8543250e1d740ac8d652825045e010802b026e063408b815d1c1e16049838ba682bb1eec0104155849249b20a9c2491c85029e12480a6805f0924017414d849220da02ec24900b9001e0038186806b092401a408d849202320a5c24915e5051e1248cc0828b0924681413b849235c2097c249130104b612493b88257092419c412984920622093c2491c6d04961248ec2824709247ca412184921fda08fc24918d504761248b548237092420f41198492230a08ac2490b29044e12487a482230924486410f84925c5a086c24903e10426124923c81f70924bc640f984921a9a06cc249295d0356124969a818b0924b3a40c38492565a052c2490e8d028e12492da8127092479b409184921292041c249065101ce124823e80e30924364405f84921b2a02cc249048900ee12482428043017c016800700e6030c0388021010600140c3803b01223de40e886c91f8201640c68171123e1ad43cc87f50ff22c5c9228b2b00d651042ec8e132d7e049c6fe4091800e061c1cf8070810700b40038187073e001c06181870076001457386c92d690086016800700e6061c03880051726292c1cf802080e701c4016807315f24fb40e88a7d031a484c56e891115da1054525858502b6001c0c38399010606942c980fb022d020e5258add0b0a5bfa039c5db2746132c9f681d11222484c0388007030e02940398ba7164e2e2c5cc80930fc24cbc59d407380e2484c48893ed03a2176c9d184cb000e061c052815b010601cc1cc841c8107001c0c38e0f192a380c04987f502f101c60168a6500e24fb4488921303a230cc6108091169a020a038c007030e00b40028a6518560e6c010405f822e30f45d1805f00e22bd202fc0a3254638cc0038187073e175c02f97c7174501c60038187073e029420e80711a1d028e00380a2817f001c0c3854900d602e605c80bf04ca099c7e58fd30a6e3daa05fc0bf04e2251205ec007030e35e49dc8902817757ec05d40b9ac920cfc134906123ae14dc8f540b1928e0c1400a407b800e061c0118327016201ea05ac06b02be058433940b180460c9c003818707c602c46bc80d481630f8c01183270162026c04a81490286146c2af40b180460c9c00380b1290a1d14af88023064e1d143e283e3000e050c7ca80b8816302c400380bd018a01240038d7106e20dd41b9836f00460c9c00280b5019708cc0ad8d30816b05640088007030e229c71d87790efa1ddc342867f0eb6152406585df00d608ec094815505f202d205ec3e300460c9c05e40b180460c9c003818707c602c206ac0072cc651cc3728242819f41ac131904c818f2404ac940b18162240a05bc6a3019502c696d8c82804f00b400d8019003600b45dd802d000e061c01383a3182a0e540004027839a1454193802d000e061c1e1963f2a2e30fc4ac8bf7180e035406c83b5016e54b46d98b488037017c01381cd0a2a0c9c0168007030e06041d18011032e0f0c65e950f2c7e545c06380d502f603e406c806b019e2484a968b892c6e4ef41cf85d702c21d7c443801b06565d1c3a9838a804f017c016800703020e8c1ea802d164a056c0038187073e25dc193802707c631440f48107016201ac9ea875f107502c64bf97390ec202c2083c32702ce34344bf816302a602c43b0876b0f1e1d6a058ceb901a1009e016832718de32b4003818718fa314401381e905f2064440c910a80bf00b402f80b11959017e02f81cd005a0274003818703021ee41d183c30aa258fc0ad81170e0e389c0a283b50db641b4b8b811314162abc878405f839a00b400381871c6606041d185512c7e1c1c67d8d9905fa0f0c08989a907c24512009c01300bd00ce009803281a3004c06841058026067a081c013025d04060098af081f3004c5c840f38026) (q (ReplayFast.packedGroup 6 0x142f880491b9a017491a8d57091a0654060872b00410076307860d000e0014042890f03ce262c02a831f16be00ec00e8611247616b42d7818080ab00140f3890f0056001c2f8802100aa1c5c3908198810b00ac016800727da3732032c3710229016602c901f201e3bac358901a80b3019404283452142016478440859df6425435890c481074324810834521d5020606b816c80fb03343348d4680f309841258f6080e716e40b44065a1ce0d1486340598d62439201cc9031af204b201bc3e30a56243c04a807301860f7489380d9032e00dc09c9215016100de295890f012a030c039902d242a045a019c00512ae0062017c75f00d5005e008877b0ef2005cbf0806702ce031c03485410a1e15b402640178ef20f84003933107c6001400b8f9300721ef200bc3e3000e004400b80a31022019c083811e802f0f543ba949d0ef20f84003933107c6005c4538033006e1f6c02c8901005d01663bc83e1000e4cc41f183d50bde03ac05e89c7000201e41c180fb014a05dc3a54033800e24840a180db000201a428980590e8900be00380370fb602f448d80a5013603d4a388000802f0f543ba949d0ef20f84003933107c61dec0088081010600cc017801700ca022c03e402fa4e2001cafd80bb298a1d2c4e380010aee145401794db00f9020e003800b2bf602ec3a580010a2a13ec01b87db027e246a040c77907c2001c99883e3007101f63ed803680f30bb437486ef0022192475c88cf0ea601e402283d500ce5dec1c54079836e001c18f89cc80ef20442de4075a4264d2c27c937d280d008e01182c480e305e42e04069800e0004998807a80c3145403d4053a14a014a02bc00500062bda01bc003152500ae0158057006e001c7c98082806f00ac3b6858f000e00dcace80a6806f4a8c7c98037000a02b40304057806e00ac2c7808900ae02b403c4057894e05041ed94d280871a8c34b852a806f010c01b9493066e4a8c015800526224ffc14592731b06183c29582df030d010e02185ad07ce48ea021c3db262100dea4980110d1203bc1ed876d0056524c34486830022039c0778105006e163c909850b000a14ac0c1844c806f0b7c91980f101364a12015cd57000a255cb528007254600040da808d1b9a11341ef97768053000c5334015800629347c9801500524f74524802b146500a60038a35254628ec51f8057109a4a4c51997271479005652680038006001c3d18a3312860e7c2f880050f7200846ab80011b9a4cfcb5a8a428007001c3d18029002a00046e680430dbe01f4055815b197600ac01b83c300e21ad47e48f6b0f563f441f1800719760f0c0cb950f038e06ac4958be5014a3e6c0018f8f04225712021c007002a373400080290f4617c4002804303a24ae4530816702be1ee41cd802120c23d94071807504de051484040439b9a293c0c885bf14e9005601487a3002a4fb46ab81d101c9005600387a30dbe01f41f18069005202ac00387a30dbe01f465d81970786071c0648cbf02b60e6402180110bca1da40b980810f560ed400a831f01c20214ae281e9013e1a1c2c2841500ee4f943f588731116166c25a408182e61da401480ab000e1e8c36f807d1976065c1e181c7197a05ec2b38cbf0f060e6402180110bca02bc18f95c503d2027c3438087010201dc308868512fe3c44ba6877e815f056c0088007015e1aa40c580ed14c2037c2ee83e1023605345a440af8022001c0578a6102ce0d641f09331019e40c2057c00701be17741f0811b01ee053428940ab8f7629ea014c0070f4606b40b880ab015e4fb436f839902b601a41db81b1005102be05580070f46000405786df0bae0e64a4683b700d102be00292b914c2059c0af839b0ebe418458b810081571e8c05587b9022d02ae0d681d5000e355c0008dcd0153163c002800707ce02fa04fc5910d1614343bf868101d21d740858a610a5215fc0af8351106620e444587f108264c340c240858f762baa040c4231286001cae28087263a01dc0f483d51e2101a63dd8ac2806b37342894023804643ec1358068805f02ac05782550496394a011c2c504b201a2000c03507ce00d4000802307c600bc0034071938230a40548a62802b2954559802b002901a61628fa104a63e2a02fc3e707c63a9a000c0010d3a01a401a80050046001c02f86490c9658cc1f3806b0ebe3c72000c03507c60004034c69d01010006034869d0046001c02f80010c921e6c78e406987ce00d202ac2cd250500d602a869d000e017c32586490c82193431580710e1a00d4011806919760dc41b7804107c22db423b8129053e24040428261210a422404f80ff018a0c5441788b30cf64944213908d0e66421a062d0890072085c0b790790232052204fc00704c2082c83c8601042e55f45e240859f063dbc1a18f7680d3015434e800700be1934011806900aa001c0388153063e0314094801d013e02142d68180810b021402a80070d3a04da042c055000e01c4042869d00be008c003831f0252192c324864d00d600740068007000205ac0cd408580aa1a74003805f00e2008c07e864d00d2001a02ac0072416001c02a80072416008c0234081831e001a031c063194d0156011805480c7020412c82531f21008e0038071000e018c01e8dcd026204ec0998023024652dc0428f4b1e1a0002031c007024a) (ReplayFast.packedGroup 5 0xc80683e31eba0984809400387aa255c0058001000a032c00197390169000e03383750016482c0008383138e1de4001874b02ee143428a802280071de400589c707aa019c1ba920b12ae0f8c0008383000a029404887331d1a052424283cf196e000c018400b802600840054019800a028400c400b8016019a009c3d500ce002c9988067012a03ec00883e30ef2009400b8093025a059c48080f91cde004a012c06706e6025407d9311000a39bc01580251b9900ae03383731cde025407d9311000a01ec012c0250196320a012c09501f607a401281111a9e182a012c74d022e0c1c88691110e46443a011c0871c710086998806c803b0f8c020400b86e2008400393f726f604341f1931d028a5054087860d053e002c105801c80430f841b78ac5000e00141f18021022e55c43de402187c60dc41ba940b00421a1405b874900c202f40204021800e0dc43a680610072010200ec0590105003e324804e801b0014015802d001a4fb400780071b9a0004037400f800e007498e400d801e001c006812b000a355c01b80010091003e003800d0256074400e802b005a00142f8802126fa00dc007800102aa013c90985630916018c75383cf0e2e0f7c4808477004a008c07a88cb0f560bd40bf839f00b60ad40698d90801f00342c385d9000e04ac002802b005a0f9c0074037801a00ac0168007023e01dc6e6400f80ba549c487400d803a001c98e83e7003a001c002800d0002355c029800d0002163c047400d801a074400e802b005a001c00285e902ca0174487800b001e373403a92130eca18643b5858f2ea1003600e802b005a001c00880050076243c6e685db274600ac2f88007005a00144878dcd1aae008490985db00ba003c006852b02ca07442f485f9025e015430b80430d4a17040ce837d047600dc34688fa80ab001c015802d000a243c6e692131aae0174007800b02ca07442f480f302fa19943bf403b803a001c00280011aae00ec24980539d4e013e34e9278803b001400e86510c9a001c9bd812b005600b42c7818300d6063408780b901520f6c9f685ff25fa044c029401d805617a400e8649000219042ed804f00aa163c9b593a30a66023c0ab848100e2017a02ac01d27da0002027c01d00021924202800502ce0cea01dc0010bb64e8a00ec611005600b40038005003a1914321963302ce00ec08f833280770154002802b005a001c9f6804e803b183c0158007005a02146e68d570c1a00ec03a8701003a17c4010811f1022001404483e70131022638b87211a5641dc1a3912e810b007402ac005009100ee00e80050caa00ec024c3e7121d00ee015802d000e))) (q (ReplayFast.packedGroup 4 0x40c2007c3e1000e0f8c025800503260f8400383e30016000c0ad800e80232dc403c891280170f8c0038013008a002c23b87b28017002c00080130936126400b83d507c2205c4088167029e000400380030022019c4bf858b127e0e2c08180cd00fa1d84068814a802f0f8400380031236054440840138006011a005c00300fd00260058009007e000c008800707aa004c051881702ce5dec033838b018e16c4026401380060142005c009007e000c00383e307c2058c08f891a8013000c00383e307c2246c00583d507c2019c009800300e6001c3bc87750ef6004401e8017026a02cc00c8649093222dc0ba97890c321e3c040838b0b66002200cc04b00062c643a68018802f55ec0a3401387c2001c001800100d200d2005c003000e0f8c1f0801300165ce401740138002359a007cd732019002e1f18003000e0f845044003800e0f8400583830002000c04a96190912126c24c806501f615840078013002e1512009c00b0002000c244849b0706025407d8065001e271c2e094b702ce0f8c0ae400f8002122424d8561093252dc96681670039000e00181670016000c06a83e302b2002c00085dd0a5a000c00783830d3a12140908017127d003e1ba806680070f54005800512ae04749058003001e045c04b8307133d000e005920b07c6) (q (ReplayFast.packedGroup 2 0xf8400383e30016002402580050002003c0198d310ce607a465b8029124212641e7806b02be4032007c00107c2001c005804b00060e34007801302b6004424c83cf00d6037437e802700ad004e007800107aa001c1f1800b0012012c00280150466027449081e909320f3c03580dd02c2006c5d28b6f076e) (ReplayFast.packedGroup 1 0x3400f80010006482c0034003800e0f8c1f080030f0207bc000c3e30006001c1f08d6707aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38040 : (runProg 6 (evenMask 217) (s38040,get4 s38040 0) p38040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h78 h92 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7143,(R u1 Z3 1)⟩,⟨Z960,Z4552,Z960,Z960⟩,⟨Z1770,(R (R Z5130 u78 78) u91 91),Z1770,Z1770⟩,⟨(R Z2485 u128 128),Z5796,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z189 u76 76),Z3708,(R Z7298 u16 16),(R Z189 u76 76)⟩,⟨Z1131,(R Z4784 u84 84),Z1131,Z1131⟩,⟨Z1972,(R Z5257 u91 91),Z1972,Z1972⟩,⟨Z2660,Z6332,Z2660,Z2660⟩⟩,⟨⟨Z354,Z4006,Z7419,Z354⟩,⟨Z1208,(R (R Z4907 u76 76) u78 78),Z1208,Z1208⟩,⟨Z2081,(R Z5396 u84 84),Z2081,Z2081⟩,⟨Z2834,(R Z6772 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z587 u16 16),(R Z4256 u84 84),Z7600,(R Z587 u16 16)⟩,⟨Z1513,(R Z5011 u76 76),Z1513,Z1513⟩,⟨(R u43 Z2247 43),Z5558,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,(R Z6929 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R Z7184 u16 16),(R u65 Z30 65)⟩,⟨Z1008,Z4676,Z1008,Z1008⟩,⟨Z1833,(R Z5161 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z5838,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7318 u16 16),(R u65 Z239 65)⟩,⟨Z1149,Z4807,Z1149,Z1149⟩,⟨Z1992,Z5294,Z1992,Z1992⟩,⟨(R u113 Z2719 113),Z6570,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,(R Z4078 u76 76),Z7457,Z382⟩,⟨(R u96 Z1241 96),(R Z4929 u76 76),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2098,Z5426,Z2098,Z2098⟩,⟨(R u64 Z2851 64),Z6801,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4326,Z7655,(R Z692 u16 16)⟩,⟨(R u96 Z1547 96),(R Z5046 u76 76),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2310 45),(R Z5658 u91 91),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 Z3183 62),Z6963,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7216,(R u65 Z64 65)⟩,⟨Z1090,(R Z4742 u76 76),Z1090,Z1090⟩,⟨Z1876,(R Z5189 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2549 113),Z5996,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3817,(R Z7344 u16 16),Z296⟩,⟨Z1166,(R Z4843 u91 91),Z1166,Z1166⟩,⟨Z2043,(R Z5323 u84 84),Z2043,Z2043⟩,⟨Z2776,Z6718,Z2776,Z2776⟩⟩,⟨⟨Z399,(R Z4132 u78 78),Z7506,Z399⟩,⟨(R u26 Z1315 26),(R (R Z4954 u76 76) u91 91),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2201,Z5474,Z2201,Z2201⟩,⟨Z2885,Z6852,Z2885,Z2885⟩⟩,⟨⟨Z767,Z4392,Z7703,Z767⟩,⟨(R u96 Z1600 96),(R (R Z5073 u78 78) u84 84),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u109 Z2328 109),(R Z5692 u91 91),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R (R Z3289 u32 32) u60 60) 64),Z7005,(R u64 (R (R Z3289 u32 32) u60 60) 64),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7261,(R u65 Z118 65)⟩,⟨Z1107,(R Z4762 u78 78),Z1107,Z1107⟩,⟨(R u109 Z1918 109),Z5215,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z6200,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3878,(R Z7379 u16 16),Z332⟩,⟨Z1190,Z4876,Z1190,Z1190⟩,⟨Z2060,(R Z5364 u84 84),Z2060,Z2060⟩,⟨Z2811,Z6740,Z2811,Z2811⟩⟩,⟨⟨(R u26 Z478 26),(R Z4186 u78 78),Z7552,(R u26 Z478 26)⟩,⟨Z1467,(R Z4975 u76 76),Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z5502,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2975 124),Z6904,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4496 u91 91),Z7784,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z5095 u78 78),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5731,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3392,(R Z7065 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7158,(R u1 Z18 1)⟩,⟨(R Z985 u84 84),Z4604,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1778,(R (R Z5134 u78 78) u91 91),Z1778,Z1778⟩,⟨(R u49 Z2497 49),Z5803,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3715,(R Z7302 u16 16),(R (R Z193 u76 76) u84 84)⟩,⟨Z1137,(R Z4791 u84 84),Z1137,Z1137⟩,⟨Z1979,Z5262,Z1979,Z1979⟩,⟨(R u124 Z2668 124),Z6366,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,Z4032,Z7425,Z360⟩,⟨Z1217,(R (R Z4913 u76 76) u78 78),Z1217,Z1217⟩,⟨Z2085,(R Z5403 u84 84),Z2085,Z2085⟩,⟨Z2838,(R Z6777 u16 16),Z2838,Z2838⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4272 u84 84),Z7608,(R (R Z591 u16 16) u28 28)⟩,⟨Z1517,(R Z5024 u76 76),Z1517,Z1517⟩,⟨(R u107 Z2270 107),Z5566,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3143 109),Z6937,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z7189,Z35⟩,⟨Z1064,Z4694,Z1064,Z1064⟩,⟨Z1850,(R Z5167 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z5846,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3764,(R Z7324 u16 16),Z263⟩,⟨Z1153,Z4815,Z1153,Z1153⟩,⟨Z2006,Z5302,Z2006,Z2006⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨Z386,(R Z4096 u76 76),Z7474,Z386⟩,⟨(R Z1250 u84 84),(R Z4936 u76 76),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5446 u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2855 64),Z6812,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z696,Z4339,Z7663,Z696⟩,⟨Z1584,(R (R Z5057 u78 78) u84 84),Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R Z5673 u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3216 64),Z6968,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7227,(R u65 Z68 65)⟩,⟨Z1095,(R Z4746 u76 76),Z1095,Z1095⟩,⟨Z1881,(R Z5197 u84 84),Z1881,Z1881⟩,⟨(R u113 Z2553 113),Z6012,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3823,(R Z7349 u16 16),Z300⟩,⟨Z1176,Z4850,Z1176,Z1176⟩,⟨Z2048,(R Z5331 u84 84),Z2048,Z2048⟩,⟨(R Z2784 u126 126),Z6725,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z403,(R (R Z4144 u78 78) u91 91),Z7513,Z403⟩,⟨(R u26 Z1325 26),(R Z4959 u76 76),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2205,Z5482,Z2205,Z2205⟩,⟨(R Z2890 u128 128),Z6857,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z775,Z4408,Z7770,Z775⟩,⟨(R u96 Z1607 96),(R (R Z5079 u78 78) u84 84),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5698 u91 91),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3325,Z7012,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7267,(R u65 Z128 65)⟩,⟨Z1111,(R Z4768 u84 84),Z1111,Z1111⟩,⟨Z1939,Z5221,Z1939,Z1939⟩,⟨(R u113 Z2613 113),(R Z6258 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z336,Z3883,(R Z7392 u16 16),Z336⟩,⟨Z1194,Z4882,Z1194,Z1194⟩,⟨Z2064,(R Z5368 u84 84),Z2064,Z2064⟩,⟨Z2817,Z6746,Z2817,Z2817⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4208 u91 91),Z7570,(R (R Z509 u76 76) u90 90)⟩,⟨Z1489,(R (R Z4994 u76 76) u91 91),Z1489,Z1489⟩,⟨(R u107 Z2233 107),(R Z5527 u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z6911,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4512 u91 91),Z7791,(R u26 Z894 26)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z5101 u78 78),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5737,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3399,Z7098,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7175 u16 16),(R u65 Z22 65)⟩,⟨Z992,Z4626,Z992,Z992⟩,⟨Z1782,(R Z5141 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z5817,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R Z7307 u16 16),(R u65 Z221 65)⟩,⟨Z1141,(R Z4795 u84 84),Z1141,Z1141⟩,⟨Z1984,Z5277,Z1984,Z1984⟩,⟨(R u49 Z2682 49),Z6458,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R Z4054 u76 76),Z7430,Z369⟩,⟨Z1224,(R (R Z4917 u76 76) u78 78),Z1224,Z1224⟩,⟨Z2089,(R Z5411 u84 84),Z2089,Z2089⟩,⟨(R u64 Z2842 64),Z6785,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4296 u84 84),Z7628,(R u45 Z634 45)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5030 u76 76),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5572,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3151 109),Z6943,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,Z7194,(R u1 Z39 1)⟩,⟨Z1070,Z4720,Z1070,Z1070⟩,⟨Z1858,(R Z5173 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z5859,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3794,(R Z7332 u16 16),Z276⟩,⟨Z1158,Z4820,Z1158,Z1158⟩,⟨Z2020,(R Z5313 u84 84),Z2020,Z2020⟩,⟨Z2750,Z6588,Z2750,Z2750⟩⟩,⟨⟨Z390,(R Z4106 u76 76),Z7489,Z390⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z4941 u76 76) u84 84),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5450 u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6823,Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),Z4356,Z7678,(R Z747 u16 16)⟩,⟨Z1588,(R Z5062 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z5679 u91 91),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3258 u128 128),Z6975,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3606,Z7234,Z87⟩,⟨Z1099,(R (R Z4752 u78 78) u84 84),Z1099,Z1099⟩,⟨Z1885,(R Z5203 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2557 113),Z6052,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z3861,(R Z7364 u16 16),Z309⟩,⟨Z1180,Z4855,Z1180,Z1180⟩,⟨Z2052,(R Z5336 u84 84),Z2052,Z2052⟩,⟨Z2795,Z6729,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),(R Z4160 u78 78),Z7533,(R u65 Z437 65)⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z4965 u76 76),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2213 43),Z5488,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),Z6871,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u96 Z813 96),(R Z4478 u91 91),Z7774,(R u96 Z813 96)⟩,⟨Z1614,(R (R Z5083 u78 78) u84 84),Z1614,Z1614⟩,⟨(R u45 Z2336 45),Z5718,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,Z7031,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,Z3679,Z7274,Z158⟩,⟨Z1115,Z4773,Z1115,Z1115⟩,⟨Z1959,Z5231,Z1959,Z1959⟩,⟨Z2626,(R Z6281 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z346,(R Z3976 u76 76),Z7403,Z346⟩,⟨Z1198,Z4889,Z1198,Z1198⟩,⟨Z2068,(R Z5383 u84 84),Z2068,Z2068⟩,⟨Z2821,Z6758,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z519 43),Z4224,Z7574,(R u43 Z519 43)⟩,⟨Z1497,(R (R Z4998 u76 76) u91 91),Z1497,Z1497⟩,⟨(R u107 Z2238 107),Z5534,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),(R Z6918 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4528,Z7827,(R (R Z931 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5107 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z5743,Z2435,Z2435⟩,⟨Z3437,Z7114,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7180 u16 16),(R u65 Z26 65)⟩,⟨Z999,Z4652,Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z5147 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),Z5824,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3739,(R Z7312 u16 16),(R u65 Z231 65)⟩,⟨Z1145,Z4802,Z1145,Z1145⟩,⟨Z1988,Z5286,Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z6478,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4066 u76 76),Z7453,(R Z378 u16 16)⟩,⟨(R u96 Z1229 96),(R Z4923 u76 76),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2093,Z5422,Z2093,Z2093⟩,⟨Z2846,Z6794,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),Z4314,Z7641,(R u109 Z663 109)⟩,⟨(R u26 Z1536 26),(R Z5038 u76 76),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 Z2301 45),Z5580,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6954,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,Z7204,(R u1 Z44 1)⟩,⟨Z1077,(R Z4736 u76 76),Z1077,Z1077⟩,⟨Z1866,(R Z5179 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z5972,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3810,(R Z7338 u16 16),Z289⟩,⟨Z1162,(R Z4838 u91 91),Z1162,Z1162⟩,⟨Z2029,(R Z5319 u84 84),Z2029,Z2029⟩,⟨Z2763,Z6596,Z2763,Z2763⟩⟩,⟨⟨Z394,(R Z4122 u78 78),Z7499,Z394⟩,⟨(R Z1306 u91 91),(R (R Z4947 u76 76) u84 84),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2176,Z5459,Z2176,Z2176⟩,⟨Z2876,Z6848,Z2876,Z2876⟩⟩,⟨⟨Z752,(R Z4376 u91 91),Z7697,Z752⟩,⟨Z1592,(R Z5067 u78 78),Z1592,Z1592⟩,⟨(R u109 Z2324 109),(R Z5686 u91 91),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7001,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7246,(R u1 Z100 1)⟩,⟨Z1103,(R Z4757 u78 78),Z1103,Z1103⟩,⟨Z1889,(R Z5210 u91 91),Z1889,Z1889⟩,⟨(R u49 Z2576 49),Z6136,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3874,(R Z7368 u16 16),Z328⟩,⟨Z1186,Z4870,Z1186,Z1186⟩,⟨Z2056,(R (R Z5357 u84 84) u91 91),Z2056,Z2056⟩,⟨Z2804,Z6735,Z2804,Z2804⟩⟩,⟨⟨Z459,(R Z4170 u78 78),Z7537,Z459⟩,⟨(R Z1382 u28 28),(R Z4971 u76 76),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2223 43),Z5494,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z6888,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4488 u91 91),Z7779,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1654 96),(R (R Z5090 u78 78) u91 91),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u109 Z2356 109),Z5724,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,Z7050,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z164,Z3684,(R Z7293 u16 16),Z164⟩,⟨Z1126,Z4778,Z1126,Z1126⟩,⟨Z1966,(R Z5250 u91 91),Z1966,Z1966⟩,⟨Z2651,Z6304,Z2651,Z2651⟩⟩,⟨⟨Z350,(R Z3988 u84 84),Z7414,Z350⟩,⟨Z1202,Z4900,Z1202,Z1202⟩,⟨Z2077,(R Z5389 u84 84),Z2077,Z2077⟩,⟨Z2828,(R Z6767 u16 16),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z551 107),Z4236,Z7584,(R u107 Z551 107)⟩,⟨Z1506,(R Z5005 u76 76),Z1506,Z1506⟩,⟨Z2242,Z5538,Z2242,Z2242⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z6923 u16 16),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z941,Z4536,Z941,Z941⟩,⟨Z1755,(R Z5111 u78 78),Z1755,Z1755⟩,⟨Z2479,Z5790,Z2479,Z2479⟩,⟨Z3454,Z7139,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7147,(R u1 Z4 1)⟩,⟨Z981,Z4592,Z981,Z981⟩,⟨Z1771,(R (R Z5131 u78 78) u91 91),Z1771,Z1771⟩,⟨(R Z2486 u128 128),Z5798,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3710,(R Z7299 u16 16),(R Z190 u84 84)⟩,⟨Z1132,(R Z4785 u84 84),Z1132,Z1132⟩,⟨Z1973,Z5259,Z1973,Z1973⟩,⟨(R u124 Z2662 124),Z6334,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z356,Z4008,Z7420,Z356⟩,⟨Z1211,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1211,Z1211⟩,⟨Z2082,(R Z5397 u84 84),Z2082,Z2082⟩,⟨Z2835,(R Z6773 u16 16),Z2835,Z2835⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4260 u84 84),Z7601,(R (R Z588 u16 16) u28 28)⟩,⟨Z1514,(R Z5021 u76 76),Z1514,Z1514⟩,⟨(R u43 Z2249 43),Z5561,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6930 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R Z7185 u16 16),(R u65 Z31 65)⟩,⟨Z1042,Z4677,Z1042,Z1042⟩,⟨Z1837,(R Z5164 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z5839,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3760,(R Z7320 u16 16),Z247⟩,⟨Z1150,Z4808,Z1150,Z1150⟩,⟨Z1993,Z5297,Z1993,Z1993⟩,⟨(R u113 Z2720 113),Z6574,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z383,(R Z4080 u76 76),Z7458,Z383⟩,⟨(R u96 Z1242 96),(R Z4931 u76 76),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2099,Z5427,Z2099,Z2099⟩,⟨Z2852,Z6806,Z2852,Z2852⟩⟩,⟨⟨(R Z693 u16 16),Z4328,Z7656,(R Z693 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),(R Z5047 u76 76),(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨(R u45 Z2311 45),(R Z5659 u91 91),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,Z6964,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7218,(R u65 Z65 65)⟩,⟨Z1091,(R Z4743 u76 76),Z1091,Z1091⟩,⟨Z1877,(R Z5193 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z6006,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3818,(R Z7345 u16 16),(R Z297 u78 78)⟩,⟨Z1167,(R Z4844 u91 91),Z1167,Z1167⟩,⟨Z2044,(R Z5326 u84 84),Z2044,Z2044⟩,⟨(R Z2781 u126 126),Z6719,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z400,(R Z4134 u78 78),Z7507,Z400⟩,⟨(R u26 Z1316 26),(R Z4955 u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2202,Z5476,Z2202,Z2202⟩,⟨(R Z2887 u128 128),Z6853,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z772,Z4400,Z7707,Z772⟩,⟨(R u96 Z1601 96),(R (R Z5074 u78 78) u84 84),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R Z5693 u91 91),Z2329,Z2329⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,Z7262,(R u65 Z125 65)⟩,⟨Z1108,(R Z4763 u78 78),Z1108,Z1108⟩,⟨(R u109 Z1924 109),Z5216,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R Z6236 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3879,(R Z7380 u16 16),Z333⟩,⟨Z1191,Z4877,Z1191,Z1191⟩,⟨Z2061,(R Z5365 u84 84),Z2061,Z2061⟩,⟨Z2812,Z6742,Z2812,Z2812⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4188 u78 78),Z7554,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1468,(R Z4978 u76 76),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5505,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2986 124),Z6905,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4498 u91 91),Z7787,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z5096 u78 78),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5732,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3393,Z7073,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7164,(R u65 Z19 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4608,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1779,(R (R Z5137 u78 78) u91 91),Z1779,Z1779⟩,⟨(R u49 Z2505 49),Z5806,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z7303 u16 16),(R u1 Z195 1)⟩,⟨Z1138,(R Z4792 u84 84),Z1138,Z1138⟩,⟨Z1981,Z5263,Z1981,Z1981⟩,⟨(R u124 Z2671 124),Z6368,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z363,Z4036,Z7426,Z363⟩,⟨Z1220,(R (R Z4914 u76 76) u78 78),Z1220,Z1220⟩,⟨Z2086,(R Z5404 u84 84),Z2086,Z2086⟩,⟨Z2839,Z6779,Z2839,Z2839⟩⟩,⟨⟨Z618,(R Z4278 u84 84),Z7614,Z618⟩,⟨Z1518,(R Z5025 u76 76),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5567,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3145 109),Z6938,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7190,(R u1 Z36 1)⟩,⟨Z1065,Z4696,Z1065,Z1065⟩,⟨Z1852,(R Z5168 u78 78),Z1852,Z1852⟩,⟨Z2522,Z5849,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3765,(R Z7328 u16 16),Z267⟩,⟨Z1154,Z4817,Z1154,Z1154⟩,⟨Z2015,Z5303,Z2015,Z2015⟩,⟨(R u62 Z2743 62),Z6585,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z387,(R Z4100 u76 76),Z7475,Z387⟩,⟨Z1254,(R (R Z4937 u76 76) u84 84),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5447 u91 91),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z2857 64),Z6820,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4340,Z7664,(R Z697 u16 16)⟩,⟨Z1585,(R Z5058 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2315 109),(R Z5674 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3220 64),Z6969,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7229,(R u65 Z69 65)⟩,⟨Z1096,(R Z4747 u76 76),Z1096,Z1096⟩,⟨Z1882,(R Z5199 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R Z6037 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z304,Z3825,(R Z7351 u16 16),Z304⟩,⟨Z1177,Z4852,Z1177,Z1177⟩,⟨Z2049,(R Z5333 u84 84),Z2049,Z2049⟩,⟨(R Z2785 u126 126),Z6726,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z404,(R Z4146 u78 78),Z7514,Z404⟩,⟨(R u26 Z1326 26),(R Z4960 u76 76),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2206,Z5483,Z2206,Z2206⟩,⟨(R Z2891 u128 128),Z6863,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z776,Z4418,Z7771,Z776⟩,⟨(R u96 Z1608 96),(R (R Z5080 u78 78) u84 84),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u45 Z2333 45),(R Z5701 u91 91),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,Z7018,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,Z7268,(R u65 Z130 65)⟩,⟨Z1112,Z4769,Z1112,Z1112⟩,⟨Z1943,Z5224,Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z6260 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3884,(R Z7393 u16 16),Z340⟩,⟨Z1195,Z4884,Z1195,Z1195⟩,⟨Z2065,(R Z5369 u84 84),Z2065,Z2065⟩,⟨Z2818,(R Z6748 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4210,Z7571,(R (R Z510 u78 78) u90 90)⟩,⟨Z1490,(R (R Z4995 u76 76) u91 91),Z1490,Z1490⟩,⟨(R u107 Z2234 107),(R Z5528 u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6913,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z906,Z4520,Z7792,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5103 u78 78) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5738,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,Z7109,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7176 u16 16),(R u65 Z23 65)⟩,⟨Z993,Z4628,Z993,Z993⟩,⟨Z1784,(R Z5142 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2509 113),Z5819,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7308 u16 16),(R u65 Z225 65)⟩,⟨Z1142,(R Z4798 u84 84),Z1142,Z1142⟩,⟨Z1985,Z5279,Z1985,Z1985⟩,⟨(R u49 Z2688 49),Z6460,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,(R Z4056 u76 76),Z7432,Z372⟩,⟨(R Z1225 u32 32),(R (R Z4920 u76 76) u78 78),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2090,(R Z5414 u84 84),Z2090,Z2090⟩,⟨Z2843,Z6787,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),(R Z4300 u84 84),Z7634,(R u109 Z657 109)⟩,⟨Z1527,(R Z5032 u76 76),Z1527,Z1527⟩,⟨(R u45 Z2298 45),Z5573,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3153 u126 126),Z6944,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7198,(R u1 Z41 1)⟩,⟨Z1071,(R (R Z4733 u76 76) u78 78),Z1071,Z1071⟩,⟨Z1859,(R Z5174 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2526 49),Z5865,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z3795,(R Z7334 u16 16),Z277⟩,⟨Z1159,Z4821,Z1159,Z1159⟩,⟨Z2021,(R (R Z5315 u84 84) u91 91),Z2021,Z2021⟩,⟨(R u62 Z2751 62),Z6590,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z391,(R Z4108 u76 76),Z7490,Z391⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z4944 u76 76) u84 84),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5453 u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z6824,Z2869,Z2869⟩⟩,⟨⟨(R Z748 u16 16),Z4366,Z7679,(R Z748 u16 16)⟩,⟨Z1589,(R Z5064 u78 78),Z1589,Z1589⟩,⟨(R u109 Z2321 109),(R Z5681 u91 91),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),Z6977,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3610,Z7236,Z88⟩,⟨Z1100,(R Z4753 u78 78),Z1100,Z1100⟩,⟨Z1886,(R Z5204 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2558 113),Z6056,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z3866,(R Z7365 u16 16),Z310⟩,⟨Z1181,Z4858,Z1181,Z1181⟩,⟨Z2053,(R Z5339 u84 84),Z2053,Z2053⟩,⟨Z2796,(R Z6732 u16 16),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u78 78),Z7534,(R u65 Z440 65)⟩,⟨Z1371,(R (R Z4967 u76 76) u91 91),Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z5489,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),Z6872,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u96 Z823 96),(R Z4482 u91 91),Z7776,(R u96 Z823 96)⟩,⟨(R Z1624 u91 91),(R (R Z5084 u78 78) u84 84),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5719,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3357,Z7032,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3680,Z7276,Z159⟩,⟨Z1122,Z4775,Z1122,Z1122⟩,⟨Z1962,Z5234,Z1962,Z1962⟩,⟨Z2628,Z6296,Z2628,Z2628⟩⟩,⟨⟨Z347,(R Z3980 u78 78),Z7405,Z347⟩,⟨Z1199,Z4893,Z1199,Z1199⟩,⟨Z2069,(R Z5384 u84 84),Z2069,Z2069⟩,⟨Z2822,Z6760,Z2822,Z2822⟩⟩,⟨⟨(R u43 Z522 43),Z4230,Z7576,(R u43 Z522 43)⟩,⟨Z1500,(R (R Z5001 u76 76) u91 91),Z1500,Z1500⟩,⟨(R u107 Z2239 107),Z5535,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),(R Z6919 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z932 u84 84),Z4530,Z7837,(R Z932 u84 84)⟩,⟨Z1731,(R Z5108 u78 78),Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z5746,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,Z7119,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7181 u16 16),(R u65 Z27 65)⟩,⟨Z1001,Z4656,Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R Z5157 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z5827,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z7315 u16 16),(R u65 Z232 65)⟩,⟨Z1146,Z4804,Z1146,Z1146⟩,⟨Z1989,Z5288,Z1989,Z1989⟩,⟨(R u113 Z2713 113),Z6480,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4068 u76 76),Z7454,(R Z379 u16 16)⟩,⟨Z1230,(R (R Z4925 u76 76) u91 91),Z1230,Z1230⟩,⟨Z2094,Z5423,Z2094,Z2094⟩,⟨Z2847,Z6797,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),Z4316,Z7652,(R u109 Z664 109)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5041 u76 76),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u45 Z2306 45),Z5583,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6955,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,Z7206,(R u1 Z45 1)⟩,⟨Z1083,(R Z4737 u76 76),Z1083,Z1083⟩,⟨Z1869,(R Z5182 u78 78),Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z5976,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3811,(R Z7339 u16 16),Z292⟩,⟨Z1163,(R Z4840 u91 91),Z1163,Z1163⟩,⟨Z2032,(R Z5320 u84 84),Z2032,Z2032⟩,⟨Z2764,(R Z6715 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z395,(R Z4124 u78 78),Z7501,Z395⟩,⟨(R u26 Z1312 26),(R (R Z4948 u76 76) u84 84),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2177,Z5460,Z2177,Z2177⟩,⟨Z2878,Z6849,Z2878,Z2878⟩⟩,⟨⟨Z755,Z4378,Z7700,Z755⟩,⟨(R Z1594 u32 32),(R Z5068 u78 78),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 Z2325 109),(R Z5687 u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7002,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7257,(R u65 Z115 65)⟩,⟨Z1104,(R Z4759 u78 78),Z1104,Z1104⟩,⟨Z1890,Z5211,Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R Z6172 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3875,(R Z7371 u16 16),Z329⟩,⟨Z1187,Z4871,Z1187,Z1187⟩,⟨Z2057,(R (R Z5358 u84 84) u91 91),Z2057,Z2057⟩,⟨Z2807,Z6736,Z2807,Z2807⟩⟩,⟨⟨(R u26 Z471 26),(R Z4172 u78 78),Z7541,(R u26 Z471 26)⟩,⟨(R Z1383 u28 28),(R Z4972 u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2224 43),Z5495,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,Z6892,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4490 u91 91),Z7780,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R Z5091 u78 78),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 Z2357 109),Z5726,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z7054 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z165,Z3688,(R Z7294 u16 16),Z165⟩,⟨Z1127,Z4779,Z1127,Z1127⟩,⟨Z1967,(R Z5252 u91 91),Z1967,Z1967⟩,⟨(R Z2653 u60 60),Z6314,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z351,Z3996,Z7415,Z351⟩,⟨Z1204,(R (R Z4904 u76 76) u78 78),Z1204,Z1204⟩,⟨Z2078,(R Z5391 u84 84),Z2078,Z2078⟩,⟨Z2830,(R Z6768 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z556 107),Z4240,Z7597,(R u107 Z556 107)⟩,⟨Z1507,(R Z5006 u76 76),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z5541,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z6924 u16 16),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z957,Z4538,Z957,Z957⟩,⟨Z1756,(R Z5114 u78 78),Z1756,Z1756⟩,⟨(R Z2482 u128 128),Z5791,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3455,Z7140,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z7152,(R u1 Z8 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4596,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1774,(R (R Z5132 u78 78) u91 91),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z5801,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3712,(R Z7300 u16 16),(R (R Z191 u76 76) u84 84)⟩,⟨Z1133,(R Z4788 u84 84),Z1133,Z1133⟩,⟨Z1975,Z5260,Z1975,Z1975⟩,⟨(R u124 Z2665 124),Z6336,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z357,Z4016,Z7421,Z357⟩,⟨Z1213,(R (R Z4910 u76 76) u78 78),Z1213,Z1213⟩,⟨Z2083,(R Z5398 u84 84),Z2083,Z2083⟩,⟨Z2836,(R Z6774 u16 16),Z2836,Z2836⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4266 u84 84) u91 91),Z7602,(R Z589 u28 28)⟩,⟨Z1515,(R Z5022 u76 76),Z1515,Z1515⟩,⟨(R u43 Z2251 43),Z5562,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6933,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7186 u16 16),(R u65 Z32 65)⟩,⟨Z1044,Z4680,Z1044,Z1044⟩,⟨Z1841,(R Z5165 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2519 113),Z5842,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3761,(R Z7321 u16 16),Z261⟩,⟨Z1151,Z4812,Z1151,Z1151⟩,⟨Z1995,Z5298,Z1995,Z1995⟩,⟨(R u113 Z2725 113),Z6576,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z384,(R Z4088 u76 76),Z7459,Z384⟩,⟨Z1243,(R Z4932 u76 76),Z1243,Z1243⟩,⟨Z2100,Z5430,Z2100,Z2100⟩,⟨Z2853,Z6809,Z2853,Z2853⟩⟩,⟨⟨(R Z694 u16 16),Z4337,Z7657,(R Z694 u16 16)⟩,⟨Z1572,(R Z5050 u76 76),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z5662 u91 91),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3213 64),Z6966,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,Z7223,(R u65 Z66 65)⟩,⟨Z1093,(R Z4744 u76 76),Z1093,Z1093⟩,⟨Z1879,(R Z5194 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2551 113),Z6008,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3820,(R Z7346 u16 16),(R Z298 u78 78)⟩,⟨Z1168,(R Z4845 u91 91),Z1168,Z1168⟩,⟨Z2046,(R (R Z5328 u84 84) u91 91),Z2046,Z2046⟩,⟨(R Z2782 u126 126),Z6722,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z401,(R Z4136 u78 78),Z7509,Z401⟩,⟨(R u26 Z1317 26),(R Z4957 u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2203,Z5477,Z2203,Z2203⟩,⟨(R Z2888 u128 128),Z6854,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z773,Z4402,Z7708,Z773⟩,⟨(R u96 Z1602 96),(R (R (R Z5076 u78 78) u84 84) u91 91),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u45 Z2330 45),(R Z5694 u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7007,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,Z7263,(R u65 Z126 65)⟩,⟨Z1109,(R Z4764 u78 78),Z1109,Z1109⟩,⟨(R u109 Z1930 109),Z5217,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R Z6248 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z3880,(R Z7381 u16 16),Z334⟩,⟨Z1192,Z4878,Z1192,Z1192⟩,⟨Z2062,(R Z5366 u84 84),Z2062,Z2062⟩,⟨Z2815,Z6743,Z2815,Z2815⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4198,Z7567,(R (R Z507 u76 76) u78 78)⟩,⟨Z1471,(R (R Z4991 u76 76) u91 91),Z1471,Z1471⟩,⟨(R u107 Z2229 107),(R Z5521 u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6908,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4500 u91 91),Z7788,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1665 96),(R Z5097 u78 78),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5733,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3394,Z7086,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7173 u16 16),(R u65 Z20 65)⟩,⟨(R Z988 u91 91),Z4620,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1780,(R Z5139 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2506 113),Z5807,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R Z7304 u16 16),(R u1 Z200 1)⟩,⟨Z1139,(R Z4793 u84 84),Z1139,Z1139⟩,⟨Z1982,Z5264,Z1982,Z1982⟩,⟨(R Z2677 u84 84),Z6384,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z365,Z4048,Z7428,Z365⟩,⟨(R Z1222 u32 32),(R (R Z4915 u76 76) u78 78),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2087,(R Z5407 u84 84),Z2087,Z2087⟩,⟨Z2840,Z6781,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z622 45),(R Z4280 u84 84),Z7619,(R u45 Z622 45)⟩,⟨Z1519,(R Z5028 u76 76),Z1519,Z1519⟩,⟨(R u107 Z2273 107),Z5568,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3147 109),Z6941,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z7191,(R u1 Z37 1)⟩,⟨Z1067,Z4708,Z1067,Z1067⟩,⟨Z1853,(R Z5171 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z5853,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3774,(R Z7329 u16 16),Z270⟩,⟨Z1155,Z4818,Z1155,Z1155⟩,⟨Z2017,Z5306,Z2017,Z2017⟩,⟨(R u62 Z2748 62),Z6586,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z388,(R Z4102 u76 76),Z7479,Z388⟩,⟨(R u26 Z1255 26),(R (R Z4938 u76 76) u84 84),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5448 u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2858 64),Z6821,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z724,Z4350,Z7669,Z724⟩,⟨Z1586,(R Z5059 u78 78),Z1586,Z1586⟩,⟨(R u109 Z2316 109),(R Z5675 u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z6973,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7230,(R u65 Z70 65)⟩,⟨Z1097,(R Z4750 u76 76),Z1097,Z1097⟩,⟨Z1883,(R Z5201 u84 84),Z1883,Z1883⟩,⟨(R u113 Z2555 113),(R Z6040 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z307,Z3830,(R Z7362 u16 16),Z307⟩,⟨Z1178,Z4853,Z1178,Z1178⟩,⟨Z2050,(R Z5334 u84 84),Z2050,Z2050⟩,⟨(R Z2786 u126 126),Z6727,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z405,(R Z4148 u78 78),Z7531,Z405⟩,⟨(R u26 Z1327 26),(R Z4961 u76 76),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2210 43),Z5484,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2892 u128 128),Z6869,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u96 Z811 96),Z4420,Z7772,(R u96 Z811 96)⟩,⟨Z1612,(R (R Z5081 u78 78) u84 84),Z1612,Z1612⟩,⟨(R u45 Z2334 45),(R Z5704 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z7023,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7269,Z141⟩,⟨Z1113,Z4770,Z1113,Z1113⟩,⟨Z1955,Z5229,Z1955,Z1955⟩,⟨(R u113 Z2616 113),(R Z6261 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3885,Z7399,Z343⟩,⟨Z1196,Z4885,Z1196,Z1196⟩,⟨Z2066,(R Z5372 u84 84),Z2066,Z2066⟩,⟨Z2819,Z6752,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4212,Z7572,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1491,(R (R Z4996 u76 76) u91 91),Z1491,Z1491⟩,⟨(R u107 Z2235 107),(R Z5531 u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6914,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z928,Z4524,Z7812,Z928⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5104 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5739,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,Z7110,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7177 u16 16),(R u65 Z24 65)⟩,⟨Z995,Z4636,Z995,Z995⟩,⟨(R u43 Z1789 43),(R Z5143 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),Z5822,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7309 u16 16),(R u65 Z226 65)⟩,⟨Z1143,Z4799,Z1143,Z1143⟩,⟨Z1986,Z5281,Z1986,Z1986⟩,⟨(R u49 Z2694 49),Z6466,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4058 u76 76) u84 84),Z7435,(R Z375 u16 16)⟩,⟨(R Z1226 u32 32),(R (R Z4921 u76 76) u84 84),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2091,(R Z5419 u91 91),Z2091,Z2091⟩,⟨Z2844,Z6788,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),(R Z4310 u84 84),Z7635,(R u109 Z659 109)⟩,⟨(R u62 Z1528 62),(R Z5035 u76 76),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2299 45),Z5576,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6947,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z7200,(R u1 Z42 1)⟩,⟨Z1072,(R Z4734 u76 76),Z1072,Z1072⟩,⟨Z1862,(R Z5177 u78 78),Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z5953,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3799,(R Z7335 u16 16),Z285⟩,⟨Z1160,Z4822,Z1160,Z1160⟩,⟨Z2022,(R Z5316 u84 84),Z2022,Z2022⟩,⟨(R u62 Z2754 62),Z6592,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z392,(R Z4118 u76 76),Z7492,Z392⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z4945 u76 76) u84 84),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2155,Z5457,Z2155,Z2155⟩,⟨Z2870,Z6830,Z2870,Z2870⟩⟩,⟨⟨(R Z749 u16 16),Z4368,Z7682,(R Z749 u16 16)⟩,⟨Z1590,(R Z5065 u78 78),Z1590,Z1590⟩,⟨(R u109 Z2322 109),(R Z5682 u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),Z6978,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z7239,(R u1 Z89 1)⟩,⟨Z1101,(R Z4754 u78 78),Z1101,Z1101⟩,⟨Z1887,(R Z5207 u84 84),Z1887,Z1887⟩,⟨Z2574,Z6066,Z2574,Z2574⟩⟩,⟨⟨Z320,Z3868,(R Z7366 u16 16),Z320⟩,⟨Z1184,Z4868,Z1184,Z1184⟩,⟨Z2054,(R (R Z5352 u84 84) u91 91),Z2054,Z2054⟩,⟨Z2797,Z6733,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z446 65),(R Z4166 u78 78),Z7535,(R u65 Z446 65)⟩,⟨Z1378,(R Z4968 u76 76),Z1378,Z1378⟩,⟨(R u43 Z2216 43),Z5490,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R Z6885 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4484 u91 91),Z7777,(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R Z5087 u78 78) u84 84),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u45 Z2338 45),Z5720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z7037 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3682,Z7283,Z160⟩,⟨Z1124,Z4776,Z1124,Z1124⟩,⟨Z1964,(R Z5247 u91 91),Z1964,Z1964⟩,⟨Z2647,Z6300,Z2647,Z2647⟩⟩,⟨⟨Z348,Z3984,Z7406,Z348⟩,⟨Z1200,Z4894,Z1200,Z1200⟩,⟨Z2072,(R Z5385 u84 84),Z2072,Z2072⟩,⟨Z2823,Z6761,Z2823,Z2823⟩⟩,⟨⟨(R u43 Z528 43),Z4232,Z7579,(R u43 Z528 43)⟩,⟨Z1501,(R Z5003 u76 76),Z1501,Z1501⟩,⟨(R u107 Z2240 107),Z5536,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z6920 u16 16),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4532,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1742,(R Z5109 u78 78),Z1742,Z1742⟩,⟨Z2472,Z5749,Z2472,Z2472⟩,⟨Z3451,Z7137,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R Z7182 u16 16),(R u65 Z28 65)⟩,⟨Z1002,Z4672,Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z5158 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z5828,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R Z7316 u16 16),(R u65 Z233 65)⟩,⟨Z1147,Z4805,Z1147,Z1147⟩,⟨Z1990,Z5291,Z1990,Z1990⟩,⟨(R u113 Z2714 113),Z6486,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,(R (R Z4074 u76 76) u91 91),Z7455,Z380⟩,⟨(R u96 Z1235 96),(R Z4926 u76 76),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2095,Z5424,Z2095,Z2095⟩,⟨(R u64 Z2848 64),Z6798,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4322 u91 91),Z7653,(R Z665 u78 78)⟩,⟨(R u62 (R u26 Z1538 26) 62),(R Z5042 u76 76),(R u62 (R u26 Z1538 26) 62),(R u62 (R u26 Z1538 26) 62)⟩,⟨(R u45 Z2308 45),(R Z5655 u91 91),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6959,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7211,(R u65 Z62 65)⟩,⟨Z1088,(R (R Z4739 u76 76) u91 91),Z1088,Z1088⟩,⟨Z1873,(R Z5183 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2531 49),Z5984,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3813,(R Z7340 u16 16),(R Z294 u78 78)⟩,⟨Z1164,(R Z4841 u91 91),Z1164,Z1164⟩,⟨Z2038,(R Z5321 u84 84),Z2038,Z2038⟩,⟨Z2772,Z6716,Z2772,Z2772⟩⟩,⟨⟨Z397,(R (R Z4126 u78 78) u84 84),Z7503,Z397⟩,⟨(R u26 Z1313 26),(R (R Z4951 u76 76) u84 84),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2178,Z5463,Z2178,Z2178⟩,⟨Z2879,Z6850,Z2879,Z2879⟩⟩,⟨⟨Z758,Z4380,Z7701,Z758⟩,⟨(R Z1596 u32 32),(R Z5069 u78 78),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2326 109),(R Z5688 u91 91),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3272 64),Z7003,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,Z7258,(R u65 Z116 65)⟩,⟨Z1105,(R Z4760 u78 78),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z5213,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2586 49),Z6186,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z330,Z3876,(R Z7374 u16 16),Z330⟩,⟨Z1188,Z4872,Z1188,Z1188⟩,⟨Z2058,(R (R Z5359 u84 84) u91 91),Z2058,Z2058⟩,⟨Z2809,Z6737,Z2809,Z2809⟩⟩,⟨⟨Z472,(R Z4174 u78 78),Z7543,Z472⟩,⟨(R Z1385 u28 28),(R Z4973 u76 76),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2225 43),Z5498,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R Z6901 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4492 u91 91),Z7782,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R Z5093 u78 78),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u109 Z2360 109),Z5727,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3378,(R Z7056 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z180,Z3691,(R Z7295 u16 16),Z180⟩,⟨Z1128,Z4780,Z1128,Z1128⟩,⟨Z1968,(R Z5253 u91 91),Z1968,Z1968⟩,⟨(R Z2654 u60 60),Z6316,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z352,(R Z4002 u91 91),Z7417,Z352⟩,⟨Z1205,(R (R (R Z4905 u76 76) u78 78) u84 84),Z1205,Z1205⟩,⟨Z2079,(R Z5392 u84 84),Z2079,Z2079⟩,⟨Z2831,(R Z6770 u16 16),Z2831,Z2831⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4252,Z7598,(R (R Z559 u76 76) u91 91)⟩,⟨Z1509,(R Z5007 u76 76),Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z5553,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z6925 u16 16),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z958,Z4540,Z958,Z958⟩,⟨Z1768,(R (R Z5127 u78 78) u91 91),Z1768,Z1768⟩,⟨Z2483,Z5792,Z2483,Z2483⟩,⟨Z3456,Z7141,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,Z7155,(R u1 Z9 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4600,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1775,(R (R Z5133 u78 78) u91 91),Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z5802,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3713,(R Z7301 u16 16),(R (R Z192 u76 76) u84 84)⟩,⟨Z1134,(R Z4790 u84 84),Z1134,Z1134⟩,⟨Z1976,Z5261,Z1976,Z1976⟩,⟨Z2666,Z6356,Z2666,Z2666⟩⟩,⟨⟨Z359,Z4020,Z7423,Z359⟩,⟨Z1214,(R (R Z4912 u76 76) u78 78),Z1214,Z1214⟩,⟨Z2084,(R Z5399 u84 84),Z2084,Z2084⟩,⟨Z2837,(R Z6775 u16 16),Z2837,Z2837⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4270 u84 84),Z7603,(R (R Z590 u16 16) u28 28)⟩,⟨Z1516,(R Z5023 u76 76),Z1516,Z1516⟩,⟨(R u107 Z2269 107),Z5565,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),Z6934,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7188,(R u65 Z34 65)⟩,⟨Z1063,Z4692,Z1063,Z1063⟩,⟨Z1849,(R Z5166 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z5843,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z262,Z3763,(R Z7323 u16 16),Z262⟩,⟨Z1152,(R Z4814 u91 91),Z1152,Z1152⟩,⟨Z1996,Z5299,Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z6582,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,(R Z4092 u76 76),Z7464,Z385⟩,⟨(R u96 Z1247 96),(R Z4933 u76 76),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2101,(R Z5443 u91 91),Z2101,Z2101⟩,⟨(R u64 Z2854 64),Z6810,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4338,Z7658,(R Z695 u16 16)⟩,⟨Z1583,(R Z5053 u76 76),Z1583,Z1583⟩,⟨(R u109 Z2313 109),(R Z5672 u91 91),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3215 64),Z6967,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7225,(R u65 Z67 65)⟩,⟨Z1094,(R Z4745 u76 76),Z1094,Z1094⟩,⟨Z1880,(R (R Z5196 u84 84) u91 91),Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z6010,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3821,(R Z7348 u16 16),(R Z299 u78 78)⟩,⟨Z1175,(R Z4848 u91 91),Z1175,Z1175⟩,⟨Z2047,(R Z5329 u84 84),Z2047,Z2047⟩,⟨Z2783,Z6723,Z2783,Z2783⟩⟩,⟨⟨Z402,(R (R Z4142 u78 78) u91 91),Z7510,Z402⟩,⟨(R u26 Z1324 26),(R Z4958 u76 76),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2204,Z5480,Z2204,Z2204⟩,⟨Z2889,Z6856,Z2889,Z2889⟩⟩,⟨⟨Z774,Z4404,Z7769,Z774⟩,⟨(R u96 Z1606 96),(R (R Z5077 u78 78) u84 84),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u45 Z2331 45),(R Z5697 u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,Z7010,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z7265,(R u65 Z127 65)⟩,⟨Z1110,(R Z4767 u78 78),Z1110,Z1110⟩,⟨(R u109 Z1931 109),Z5218,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R Z6252 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3881,(R Z7390 u16 16),Z335⟩,⟨Z1193,Z4879,Z1193,Z1193⟩,⟨Z2063,(R Z5367 u84 84),Z2063,Z2063⟩,⟨Z2816,Z6745,Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4206 u91 91),Z7569,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1477,(R (R Z4993 u76 76) u91 91),Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R Z5526 u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,Z6909,Z2999,Z2999⟩⟩,⟨⟨Z883,(R Z4510 u91 91),Z7789,Z883⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z5098 u78 78),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5734,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3395,Z7090,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7174 u16 16),(R u65 Z21 65)⟩,⟨Z990,Z4624,Z990,Z990⟩,⟨Z1781,(R Z5140 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2507 113),Z5813,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z7305 u16 16),(R u1 Z206 1)⟩,⟨Z1140,(R Z4794 u84 84),Z1140,Z1140⟩,⟨Z1983,Z5267,Z1983,Z1983⟩,⟨Z2681,Z6404,Z2681,Z2681⟩⟩,⟨⟨Z366,(R (R Z4052 u76 76) u78 78),Z7429,Z366⟩,⟨(R Z1223 u32 32),(R (R Z4916 u76 76) u78 78),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2088,(R Z5408 u84 84),Z2088,Z2088⟩,⟨Z2841,Z6784,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z628 45),(R Z4294 u84 84),Z7623,(R u45 Z628 45)⟩,⟨(R u26 Z1525 26),(R Z5029 u76 76),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5571,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3150 109),Z6942,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z7193,(R u1 Z38 1)⟩,⟨Z1068,Z4718,Z1068,Z1068⟩,⟨Z1856,(R Z5172 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z272,Z3793,(R Z7330 u16 16),Z272⟩,⟨Z1157,Z4819,Z1157,Z1157⟩,⟨Z2018,Z5309,Z2018,Z2018⟩,⟨(R u62 Z2749 62),Z6587,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z389,(R Z4104 u76 76),Z7483,Z389⟩,⟨Z1299,(R (R (R Z4940 u76 76) u84 84) u91 91),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5449 u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2860 64),Z6822,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4352,Z7673,(R Z746 u16 16)⟩,⟨Z1587,(R (R Z5061 u78 78) u91 91),Z1587,Z1587⟩,⟨(R u109 Z2317 109),(R Z5676 u91 91),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3252,Z6974,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7233,(R u65 Z71 65)⟩,⟨Z1098,(R Z4751 u78 78),Z1098,Z1098⟩,⟨Z1884,(R Z5202 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z6044,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3854,(R Z7363 u16 16),Z308⟩,⟨Z1179,Z4854,Z1179,Z1179⟩,⟨Z2051,(R Z5335 u84 84),Z2051,Z2051⟩,⟨Z2787,Z6728,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u78 78),Z7532,(R u65 Z434 65)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z4962 u76 76),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2212 43),Z5487,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),Z6870,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z812,(R Z4470 u91 91),Z7773,Z812⟩,⟨Z1613,(R (R Z5082 u78 78) u84 84),Z1613,Z1613⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5717,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,Z7027,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z146,Z3675,Z7270,Z146⟩,⟨Z1114,(R Z4772 u91 91),Z1114,Z1114⟩,⟨Z1956,Z5230,Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z6280 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z345,Z3889,Z7402,Z345⟩,⟨Z1197,Z4888,Z1197,Z1197⟩,⟨Z2067,(R Z5382 u84 84),Z2067,Z2067⟩,⟨Z2820,Z6755,Z2820,Z2820⟩⟩,⟨⟨Z512,Z4220,Z7573,Z512⟩,⟨Z1494,(R (R Z4997 u76 76) u91 91),Z1494,Z1494⟩,⟨(R u107 Z2236 107),Z5533,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6917 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4526,Z7819,(R (R Z930 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5106 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5742,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7179 u16 16),(R u65 Z25 65)⟩,⟨Z996,Z4648,Z996,Z996⟩,⟨(R u107 Z1815 107),(R Z5144 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),Z5823,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R Z7311 u16 16),(R u65 Z227 65)⟩,⟨Z1144,(R Z4801 u91 91),Z1144,Z1144⟩,⟨Z1987,Z5284,Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z6476,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4060 u76 76) u84 84),Z7442,(R Z377 u16 16)⟩,⟨(R Z1227 u32 32),(R Z4922 u76 76),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2092,Z5420,Z2092,Z2092⟩,⟨(R u64 Z2845 64),Z6793,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4312 u84 84),Z7638,(R u109 Z660 109)⟩,⟨(R u62 Z1529 62),(R Z5036 u76 76),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u45 Z2300 45),Z5577,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 Z3167 62),Z6950,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,Z7203,(R u1 Z43 1)⟩,⟨Z1076,(R (R Z4735 u76 76) u84 84),Z1076,Z1076⟩,⟨Z1863,(R Z5178 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z5970,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3800,(R Z7337 u16 16),Z286⟩,⟨Z1161,Z4825,Z1161,Z1161⟩,⟨Z2028,(R Z5318 u84 84),Z2028,Z2028⟩,⟨Z2757,Z6594,Z2757,Z2757⟩⟩,⟨⟨Z393,(R Z4120 u76 76),Z7493,Z393⟩,⟨(R Z1305 u90 90),(R (R Z4946 u76 76) u84 84),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2175,Z5458,Z2175,Z2175⟩,⟨Z2872,Z6833,Z2872,Z2872⟩⟩,⟨⟨Z750,(R Z4374 u91 91),Z7683,Z750⟩,⟨Z1591,(R Z5066 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z5683 u91 91),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3262 u128 128),Z6980,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7240,(R u1 Z91 1)⟩,⟨Z1102,(R (R Z4756 u78 78) u91 91),Z1102,Z1102⟩,⟨Z1888,Z5208,Z1888,Z1888⟩,⟨Z2575,Z6068,Z2575,Z2575⟩⟩,⟨⟨Z323,Z3873,(R Z7367 u16 16),Z323⟩,⟨Z1185,Z4869,Z1185,Z1185⟩,⟨Z2055,(R (R Z5354 u84 84) u91 91),Z2055,Z2055⟩,⟨Z2801,Z6734,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),(R Z4168 u78 78),Z7536,(R u65 Z449 65)⟩,⟨(R Z1381 u28 28),(R Z4970 u76 76),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2218 43),Z5493,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),Z6886,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4486 u91 91),Z7778,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1653 96),(R Z5088 u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5721,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3372,Z7044,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3683,Z7287,Z161⟩,⟨Z1125,Z4777,Z1125,Z1125⟩,⟨Z1965,(R Z5249 u91 91),Z1965,Z1965⟩,⟨(R Z2650 u60 60),Z6302,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z349,(R Z3986 u84 84),Z7411,Z349⟩,⟨Z1201,Z4897,Z1201,Z1201⟩,⟨Z2076,(R Z5386 u84 84),Z2076,Z2076⟩,⟨Z2827,(R Z6764 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z531 43),Z4234,Z7580,(R u43 Z531 43)⟩,⟨Z1503,(R Z5004 u76 76),Z1503,Z1503⟩,⟨(R u107 Z2241 107),Z5537,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z6921 u16 16),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4534,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,(R Z5110 u78 78),Z1754,Z1754⟩,⟨Z2476,Z5789,Z2476,Z2476⟩,⟨Z3452,Z7138,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7183 u16 16),(R u65 Z29 65)⟩,⟨Z1005,Z4674,Z1005,Z1005⟩,⟨(R u107 Z1830 107),(R Z5159 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2516 113),Z5834,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R Z7317 u16 16),(R u65 Z237 65)⟩,⟨Z1148,Z4806,Z1148,Z1148⟩,⟨Z1991,Z5292,Z1991,Z1991⟩,⟨(R u113 Z2718 113),Z6502,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z381,(R (R Z4076 u76 76) u91 91),Z7456,Z381⟩,⟨(R u96 Z1236 96),(R Z4928 u76 76),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2097,Z5425,Z2097,Z2097⟩,⟨(R u64 Z2849 64),Z6800,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z688,(R Z4324 u91 91),Z7654,Z688⟩,⟨(R u62 Z1539 62),(R Z5043 u76 76),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u45 Z2309 45),(R Z5657 u91 91),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 Z3176 62),Z6962,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,Z7215,(R u65 Z63 65)⟩,⟨Z1089,(R Z4740 u76 76),Z1089,Z1089⟩,⟨Z1875,(R Z5186 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2532 49),Z5993,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3816,(R Z7341 u16 16),(R Z295 u78 78)⟩,⟨Z1165,(R Z4842 u91 91),Z1165,Z1165⟩,⟨Z2041,(R Z5322 u84 84),Z2041,Z2041⟩,⟨Z2773,Z6717,Z2773,Z2773⟩⟩,⟨⟨Z398,(R (R Z4128 u78 78) u84 84),Z7504,Z398⟩,⟨(R u26 Z1314 26),(R Z4952 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2180,Z5473,Z2180,Z2180⟩,⟨Z2882,Z6851,Z2882,Z2882⟩⟩,⟨⟨Z764,Z4388,Z7702,Z764⟩,⟨(R Z1597 u32 32),(R Z5072 u78 78),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u109 Z2327 109),(R Z5689 u91 91),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7004,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7260,(R u65 Z117 65)⟩,⟨Z1106,(R Z4761 u78 78),Z1106,Z1106⟩,⟨(R u45 Z1904 45),Z5214,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2588 49),Z6198,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3877,(R Z7375 u16 16),Z331⟩,⟨Z1189,Z4875,Z1189,Z1189⟩,⟨Z2059,(R (R Z5362 u84 84) u91 91),Z2059,Z2059⟩,⟨Z2810,Z6739,Z2810,Z2810⟩⟩,⟨⟨(R u26 Z475 26),(R Z4176 u78 78),Z7544,(R u26 Z475 26)⟩,⟨Z1466,(R Z4974 u76 76),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z5499,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z6902,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4494 u91 91),Z7783,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1659 96),(R Z5094 u78 78),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5728,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3388,(R Z7059 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3707,(R Z7296 u16 16),(R (R Z188 u76 76) u84 84)⟩,⟨Z1130,Z4783,Z1130,Z1130⟩,⟨Z1969,(R Z5254 u91 91),Z1969,Z1969⟩,⟨(R u124 Z2659 124),Z6330,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z353,(R Z4004 u91 91),Z7418,Z353⟩,⟨Z1207,(R (R Z4906 u76 76) u78 78),Z1207,Z1207⟩,⟨Z2080,(R Z5393 u84 84),Z2080,Z2080⟩,⟨Z2833,(R Z6771 u16 16),Z2833,Z2833⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4254 u84 84),Z7599,(R (R Z586 u16 16) u28 28)⟩,⟨Z1510,(R Z5008 u76 76),Z1510,Z1510⟩,⟨(R u43 Z2246 43),Z5555,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6928 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z959,Z4550,Z959,Z959⟩,⟨Z1769,(R (R Z5129 u78 78) u91 91),Z1769,Z1769⟩,⟨(R Z2484 u128 128),Z5795,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3458,Z7142,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38040 ok38040)
