import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s21862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460916) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 109963645616186) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 91263492030502) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946225)) (node (node (lf 79791760605869320014209030) (lf 1008885487811084304) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96218744414351) (lf 950357389318963242) (lf 96218744414351) (lf 96218744414351)) (lf 1728663) (lf 115457101795695841518534718)) (node (node (lf 44533509398543) (lf 327708) (lf 44533509398543) (lf 44533509398543)) (node (lf 33539064504349) (lf 765686707470549000) (lf 33539064504349) (lf 33539064504349)) (lf 843877) (lf 3211569)) (node (node (lf 837756402512576650) (lf 1144024264971190312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107668906121) (lf 666610814337318926) (lf 128107668906121) (lf 128107668906121)) (lf 16175145161) (lf 3342701))) (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 9372026963314640552008) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 1062942977795948586) (lf 132505178595533) (lf 132505178595533)) (lf 7583965233)) (node (node (lf 10403045515) (lf 113259361976336) (lf 10403045515) (lf 10403045515)) (node (lf 62125695639569) (lf 14965784636) (lf 62125695639569) (lf 62125695639569)) (lf 1843417) (lf 3293449)) (node (node (lf 14026940557) (lf 13690830876) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719070832541742) (lf 936823494652968968) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 1990851) (lf 3277117)) (node (node (lf 1302673) (lf 7822257251347178405932) (lf 1302673) (lf 1302673)) (node (lf 42336231399437) (lf 6567779561946705330196) (lf 42336231399437) (lf 42336231399437)) (lf 62129722466349) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1144046259834699888) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 139653010145376) (lf 59926403915789) (lf 59926403915789)) (node (lf 8265082710607389065360) (lf 134148203708464) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9224480056519836713138)) (node (node (lf 112711552835717) (lf 139646432772120) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089973376418857106) (lf 8781280757807751200776) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2056415) (lf 3473689)) (node (node (lf 46732801155093) (lf 1144001175226744862) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289221) (lf 738667308863750156) (lf 117111747289221) (lf 117111747289221)) (lf 15638241445) (lf 3440975)) (node (node (lf 88255274378863047984037892) (lf 109962840309806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 936830091722719252) (lf 130306155323533) (lf 130306155323533)) (lf 1067481769849749676) (lf 107214866432024))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994343) (lf 116008409333780) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117540287063797563540) (lf 936856480001851452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2007273)) (node (node (lf 96216999387271) (lf 13690830872) (lf 96216999387271) (lf 96216999387271)) (node (lf 11437512784544503578662) (lf 8707529810309797806088) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305037) (lf 3227941)) (node (node (lf 10671546503) (lf 11543085096) (lf 10671546503) (lf 10671546503)) (node (lf 40136939708425) (lf 1071933684510490636) (lf 40136939708425) (lf 40136939708425)) (lf 15638257831) (lf 3408225)) (node (node (lf 1035923583015338118) (lf 1008919572671742004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929432590) (lf 936838887815643172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735759) (lf 1335324)))) (node (node (node (node (lf 155655) (lf 139651063988276) (lf 155655) (lf 155655)) (node (lf 102815948431499) (lf 123157785346106) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843418185) (lf 91263626346534) (lf 62127843418185) (lf 62127843418185)) (lf 7584211025)) (node (node (lf 900799099506311300) (lf 102264245534736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96218677297294) (lf 950367284923760682) (lf 96218677297294) (lf 96218677297294)) (lf 2023575) (lf 140204511707358)) (node (node (lf 44533509398537) (lf 1080959575597105180) (lf 44533509398537) (lf 44533509398537)) (node (lf 1423171021246464044) (lf 74770951831560) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 843843) (lf 3227955)) (node (node (lf 10478164998020038606868) (lf 14227767336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8560262138234951729288) (lf 8560036925811680657422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742763) (lf 3285391))) (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 116561923440716) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858284177) (lf 1044928579018129450) (lf 114912858284177) (lf 114912858284177)) (lf 132507057856721)) (node (node (lf 15944059559941) (lf 131951059927056) (lf 15944059559941) (lf 15944059559941)) (node (lf 11216124826914795126800) (lf 127558314950716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 761883) (lf 3293453)) (node (node (lf 1543675923) (lf 1080987063388209180) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 8781587002582412951560) (lf 1614019) (lf 1614019)) (lf 7315726437) (lf 3547567)) (node (node (lf 303139) (lf 109962706092076) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 6567788569145960087572) (lf 51132458639373) (lf 51132458639373)) (lf 13429734148749316948012) (lf 107212047712272))) (node (node (node (lf 11074117765) (lf 1008885487810838544) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 122604673794056) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609772716176) (lf 1071984262045827120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13724904574675183108148)) (node (node (lf 918828891648401546) (lf 11543085080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325524299827) (lf 639585917098639368) (lf 64325524299827) (lf 64325524299827)) (lf 2056395) (lf 3391773)) (node (node (lf 10000416900) (lf 10603626526) (lf 10000416900) (lf 10000416900)) (node (lf 8412670170696942895236) (lf 9002749775282748817420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547845) (lf 3375445)) (node (node (lf 125355869642914) (lf 8855392014166615818286) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306960629901) (lf 747687701318516772) (lf 130306960629901) (lf 130306960629901)) (lf 69826438324303) (lf 131954482479128))) (node (node (node (lf 11208417415) (lf 918813493921382416) (lf 11208417415) (lf 11208417415)) (node (lf 61027123601455) (lf 116009482977316) (lf 61027123601455) (lf 61027123601455)) (node (lf 974937) (lf 1044949469739221052) (lf 974937) (lf 974937)) (lf 2056315)) (node (node (lf 113811198828687) (lf 15033171992) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 738665108900970504) (lf 1531963) (lf 1531963)) (lf 778319) (lf 3162407)) (node (node (lf 1261056275853262868) (lf 102258474123304) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 57729259970569) (lf 882782497342455820) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3539297)) (node (node (lf 22542605918217) (lf 1080987063388209204) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 801730897652367396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773485231) (lf 107212987351070)))) (node (node (node (node (lf 1138821) (lf 900827140340645946) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 8855355999663247949896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418129) (lf 1062940778772791334) (lf 62127843418129) (lf 62127843418129)) (lf 62129722695761)) (node (node (lf 1006739467) (lf 8265042144118633463824) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365801) (lf 1071972721200316458) (lf 26941189365801) (lf 26941189365801)) (lf 5973385241) (lf 3162371)) (node (node (lf 10035389090457605734408) (lf 112155286732828) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 69823216705591) (lf 7674647250169005228040) (lf 69823216705591) (lf 69823216705591)) (lf 1925349) (lf 3408183)) (node (node (lf 10551960965571011592206) (lf 1144046255204073512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7181295691) (lf 801718803024461838) (lf 7181295691) (lf 7181295691)) (lf 15906726091) (lf 3277173))) (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 116562057658446) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556937) (lf 97860696031280) (lf 123709085556937) (lf 123709085556937)) (lf 132507124957392)) (node (node (lf 42334217805837) (lf 229400) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 129757338239036) (lf 32439284441139) (lf 32439284441139)) (lf 1007643) (lf 3457297)) (node (node (lf 12013707411) (lf 17046683676) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 7674485122781442850828) (lf 46734412161093) (lf 46734412161093)) (lf 7315693637) (lf 3342661)) (node (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 81367887380500) (lf 114912724082829) (lf 114912724082829)) (lf 132507057873069) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 900799095143366672) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1004417075240370184) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 1044932977064640562) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 43431850270731) (lf 426008) (lf 43431850270731) (lf 43431850270731)) (node (lf 33538661720085) (lf 7231763262812585050120) (lf 33538661720085) (lf 33538661720085)) (lf 1810525) (lf 3359007)) (node (node (lf 116558232961156) (lf 109961766567966) (lf 116558232961156) (lf 116558232961156)) (node (lf 13893181639) (lf 8707628891700623392780) (lf 13893181639) (lf 13893181639)) (lf 1892455) (lf 3424599)) (node (node (lf 1368103) (lf 139649654702126) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 765702099828031524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110621361578709332567638062) (lf 13086556188))) (node (node (node (lf 40133315338247) (lf 94567664025616) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049810471) (lf 122606552858660) (lf 61026049810471) (lf 61026049810471)) (node (lf 581655) (lf 1071984262045827132) (lf 581655) (lf 581655)) (lf 17114816699)) (node (node (lf 7600842271574581174410) (lf 86864103194652) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 94905178124558541550665754) (lf 8707601867903835865096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1827023) (lf 3326247)) (node (node (lf 1269787) (lf 442408) (lf 1269787) (lf 1269787)) (node (lf 128106595147973) (lf 1071933684510588940) (lf 128106595147973) (lf 128106595147973)) (lf 13282160193960348811304) (lf 3228009)) (node (node (lf 57727112241161) (lf 12482723894) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 936838887815741476) (lf 1712209) (lf 1712209)) (lf 9372026984762366017742) (lf 131954482479144)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 116561655005256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 93462515286058) (lf 62128917192721) (lf 62128917192721)) (lf 62129722499121)) (node (node (lf 2885902347) (lf 7600977371862391160848) (lf 2885902347) (lf 2885902347)) (node (lf 62125695688721) (lf 14965784624) (lf 62125695688721) (lf 62125695688721)) (lf 15101272277) (lf 3318163)) (node (node (lf 9731956873) (lf 12482723868) (lf 9731956873) (lf 9731956873)) (node (lf 34638307647519) (lf 1044909887320457224) (lf 34638307647519) (lf 34638307647519)) (lf 1990887) (lf 3506491)) (node (node (lf 86441664369572064459407374) (lf 1008900880973856812) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15772278987) (lf 1044913185855340558) (lf 15772278987) (lf 15772278987)) (lf 16040943787) (lf 3187075))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 59927477755949) (lf 123159530176596) (lf 59927477755949) (lf 59927477755949)) (node (lf 132505178579089) (lf 114354578489392) (lf 132505178579089) (lf 132505178579089)) (lf 7852679219)) (node (node (lf 112709673787531) (lf 10603446296) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213598867) (lf 630578717843881992) (lf 133603213598867) (lf 133603213598867)) (lf 1810635) (lf 3293461)) (node (node (lf 15944596496403) (lf 900806791724859422) (lf 15944596496403) (lf 15944596496403)) (node (lf 117111747322053) (lf 8707529812508821061644) (lf 117111747322053) (lf 117111747322053)) (lf 6778560549) (lf 3375437)) (node (node (lf 29140078370853) (lf 954858784151732270) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 801722101693562900) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845) (lf 13086556184))) (node (node (node (lf 2617368583) (lf 1143993478645252112) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 116007872462860) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762089264516544363790356) (lf 127550328651836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783987)) (node (node (lf 43433863553039) (lf 1008916274136809496) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950764670996) (lf 666607514862911496) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 6241820749) (lf 3490079)) (node (node (lf 3691192343) (lf 116558836432926) (lf 3691192343) (lf 3691192343)) (node (lf 15503777927) (lf 882782497342357516) (lf 15503777927) (lf 15503777927)) (lf 7449927719) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 12482723892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806735) (lf 8560054952304818077732) (lf 61028331806735) (lf 61028331806735)) (lf 132507192090799) (lf 109964249595932))) (node (node (node (lf 40134926082057) (lf 9371729694952907980816) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 116009617293350) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777863) (lf 8781713142954398154832) (lf 1777863) (lf 1777863)) (lf 2089087)) (node (node (lf 26939175854093) (lf 3489988636) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451504287914) (lf 747672309095251976) (lf 137451504287914) (lf 137451504287914)) (lf 12986944728738600517712) (lf 3244331)) (node (node (lf 10671579283) (lf 918844280247222312) (lf 10671579283) (lf 10671579283)) (node (lf 128107668906181) (lf 8707800028486463782924) (lf 128107668906181) (lf 128107668906181)) (lf 15638257865) (lf 3195245)) (node (node (lf 57727649128457) (lf 14227767350) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523155985) (lf 1098968476816998436) (lf 44535523155985) (lf 44535523155985)) (lf 1974385) (lf 11544059948))))) (node (node (node (node (node (lf 90117) (lf 123158389325876) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 112162668904506) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412305) (lf 91263626248230) (lf 53331750412305) (lf 53331750412305)) (lf 7584211049)) (node (node (lf 79791760605869320014209028) (lf 9664118800) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384971431) (lf 116009885728810) (lf 131403384971431) (lf 131403384971431)) (lf 1826967) (lf 140204578889967)) (node (node (lf 26939175837705) (lf 139646432772124) (lf 26939175837705) (lf 26939175837705)) (node (lf 33539064438813) (lf 765686707604766728) (lf 33539064438813) (lf 33539064438813)) (lf 876645) (lf 3244337)) (node (node (lf 33537050976269) (lf 1080976068271767592) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262142083443769540) (lf 8781316789903305113614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992019110461640) (lf 3162479))) (node (node (node (lf 1335435) (lf 1144024269602144328) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 139651399532616) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858316945) (lf 93462649602090) (lf 114912858316945) (lf 114912858316945)) (lf 132507192107241)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 116011630624828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1777865) (lf 3326217)) (node (node (lf 14026940553) (lf 1080977167783411740) (lf 14026940553) (lf 14026940553)) (node (lf 11732696719070832476190) (lf 7674728314962298044424) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1597603) (lf 3162431)) (node (node (lf 1843359) (lf 8264979109117012951084) (lf 1843359) (lf 1843359)) (node (lf 59928820162629) (lf 738671706776043540) (lf 59928820162629) (lf 59928820162629)) (lf 13429734148749317144652) (lf 3506559))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 139654083887216) (lf 59927477723149) (lf 59927477723149)) (node (lf 8855378520966094717072) (lf 129749620342832) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 837764092583575576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089973376418857106) (lf 5460875831733246869512) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1728715) (lf 3490073)) (node (node (lf 46732801187861) (lf 94568603549726) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 8560027917512914272268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443613413) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 112161863598126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 1044916484390223892) (lf 130306960629957) (lf 130306960629957)) (lf 1080994217999302828) (lf 109964249595928))) (node (node (node (lf 10134610055) (lf 9371657637358869921808) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 122605479100436) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406036) (lf 1044942872669356092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007257)) (node (node (lf 113810124972175) (lf 1080977167783411736) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544503578646) (lf 8781316786604770230280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832804045) (lf 3260709)) (node (node (lf 86871553228934) (lf 95661135872040) (lf 86871553228934) (lf 86871553228934)) (node (lf 57729796874309) (lf 1098955282677366796) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015) (lf 3440993)) (node (node (lf 126455045701766) (lf 13825065012) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405666967695) (lf 1044925280483147812) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735727) (lf 1597468)))) (node (node (node (node (lf 155659) (lf 123158389325878) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388905489) (lf 882796790993616934) (lf 44535388905489) (lf 44535388905489)) (lf 7584210993)) (node (node (lf 109960357789828) (lf 7527172381168909221904) (lf 109960357789828) (lf 109960357789828)) (node (lf 130853629149350) (lf 950373881993625642) (lf 130853629149350) (lf 130853629149350)) (lf 9076798002143725928598) (lf 140204243271902)) (node (node (lf 10035389073414974177288) (lf 11677319196) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1423171020843745308) (lf 936823494652854280) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 942187) (lf 3277107)) (node (node (lf 10478164998020038606860) (lf 1080987063388209192) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8560262142083443769480) (lf 765690006005432334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960491) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 13825761358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 123158993305676) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 1062942977796046890) (lf 132506252353743) (lf 132506252353743)) (lf 132507124990184)) (node (node (lf 24740957921293) (lf 9372026932528314974224) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795094032) (lf 129749620514876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 680011) (lf 3293455)) (node (node (lf 1812111379) (lf 15033171996) (lf 1812111379) (lf 1812111379)) (node (lf 1630403) (lf 9002947931467330224136) (lf 1630403) (lf 1630403)) (lf 7852597349) (lf 3195205)) (node (node (lf 319523) (lf 112161729380396) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 747678906030800916) (lf 59928551661581) (lf 59928551661581)) (lf 13429720636300764741676) (lf 107212047810576))) (node (node (node (lf 13221601413) (lf 1080943082922508304) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 936823494854443016) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 1071986461069115440) (lf 696403) (lf 696403)) (lf 16443662549)) (node (node (lf 918828891447050372) (lf 95661001654296) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 6567680476157833232392) (lf 29140480991253) (lf 29140480991253)) (lf 1663131) (lf 3440925)) (node (node (lf 116558232961156) (lf 10603642910) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670172895966150788) (lf 747674507984289804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547813) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 116559910174766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 747687702123823140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438094895) (lf 1335320))) (node (node (node (lf 13356032135) (lf 954842291477217296) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 122606552743972) (lf 61026184060943) (lf 61026184060943)) (node (lf 729111) (lf 1062963868517138492) (lf 729111) (lf 729111)) (lf 8523833403)) (node (node (lf 6420178585566483398790) (lf 16107044888) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638710399027) (lf 738665109706276872) (lf 34638710399027) (lf 34638710399027)) (lf 1040479) (lf 3211559)) (node (node (lf 10330573011789929414664) (lf 112155286732840) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729796874249) (lf 936825693676208140) (lf 57729796874249) (lf 57729796874249)) (lf 62129453998121) (lf 3195235)) (node (node (lf 57727112241189) (lf 15033172020) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 9002812838871671652388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 954870335869190202) (lf 1204357) (lf 1204357)) (node (lf 8633913991695816810658) (lf 112163608428616) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192777) (lf 1071947978161750054) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695729)) (node (node (lf 2885787659) (lf 8855337954478412857360) (lf 2885787659) (lf 2885787659)) (node (lf 26941189365777) (lf 1098994318964588586) (lf 26941189365777) (lf 26941189365777)) (lf 6510288969) (lf 3227907)) (node (node (lf 79724190736521) (lf 426012) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638576082975) (lf 74770951929864) (lf 34638576082975) (lf 34638576082975)) (lf 1990885) (lf 3424567)) (node (node (lf 10551960982613777399830) (lf 17046683688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893214411) (lf 78069486813198) (lf 13893214411) (lf 13893214411)) (lf 15906726059) (lf 3309941))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 123159127523406) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579145) (lf 1062947375842476080) (lf 132505178579145) (lf 132505178579145)) (lf 132506990739664)) (node (node (lf 80999653353768227677749252) (lf 86864103194648) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92484965266054652776169490) (lf 134154579509308) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 104576584825608356753915930) (lf 3522833)) (node (node (lf 12013723795) (lf 783713199668396062) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 6051198665889813790732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693605) (lf 3424585)) (node (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 81368021598228) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823949) (lf 13087408144))) (node (node (node (lf 1105927) (lf 918813493921284112) (lf 1105927) (lf 1105927)) (node (lf 129753983303820) (lf 1004392886252634124) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728659) (lf 1098976173398392882) (lf 1728659) (lf 1728659)) (lf 2023667)) (node (node (lf 43431850270727) (lf 442392) (lf 43431850270727) (lf 43431850270727)) (node (lf 64325524299813) (lf 7674485120582419595272) (lf 64325524299813) (lf 64325524299813)) (lf 6510321749) (lf 3408159)) (node (node (lf 14228299908) (lf 112160789856286) (lf 14228299908) (lf 14228299908)) (node (lf 15503794375) (lf 801717702841729036) (lf 15503794375) (lf 15503794375)) (lf 7449944167) (lf 3473751)) (node (node (lf 30239724216359) (lf 116553870131252) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898083468) (lf 765702100633337892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110621361578709332299202606) (lf 10939187228))) (node (node (node (lf 22541666230281) (lf 783705503623921680) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743823) (lf 1062965521542905892) (lf 34637770743823) (lf 34637770743823)) (node (lf 974871) (lf 1099005860212703292) (lf 974871) (lf 974871)) (lf 16846315707)) (node (node (lf 7600842271574581174406) (lf 86865042718748) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 102816351084699) (lf 6272640657369000624136) (lf 102816351084699) (lf 102816351084699)) (lf 2089183) (lf 3457321)) (node (node (lf 2080612379) (lf 139646432886824) (lf 2080612379) (lf 2080612379)) (node (lf 128106595147913) (lf 1098955282677465100) (lf 128106595147913) (lf 128106595147913)) (lf 13282160193960214593576) (lf 3309929)) (node (node (lf 26940786647049) (lf 13422362678) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523156041) (lf 1044925280483246116) (lf 44535523156041) (lf 44535523156041)) (lf 9372026984762366017710) (lf 1335336)))) (node (node (node (node (lf 1204359) (lf 954873085252239432) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9371900862525073948744) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 93462649503786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584161873)) (node (node (lf 9597722763) (lf 8855355968876922372112) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 129756532932656) (lf 26941055115281) (lf 26941055115281)) (lf 14564368585) (lf 3350935)) (node (node (lf 14026940559) (lf 1080973869248479260) (lf 14026940559) (lf 14026940559)) (node (lf 69823216672815) (lf 1062924286098374664) (lf 69823216672815) (lf 69823216672815)) (lf 1892547) (lf 3178813)) (node (node (lf 10671579279) (lf 11543150636) (lf 10671579279) (lf 10671579279)) (node (lf 13893197963) (lf 1062927584633257998) (lf 13893197963) (lf 13893197963)) (lf 16846250155) (lf 3219847))) (node (node (node (lf 4630683653) (lf 1144037463741677664) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 131955623329876) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353737) (lf 127550328635440) (lf 132506252353737) (lf 132506252353737)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 116553870016536) (lf 95117487743109) (lf 95117487743109)) (node (lf 102266595197074) (lf 630578718649188360) (lf 102266595197074) (lf 102266595197074)) (lf 2056413) (lf 3375385)) (node (node (lf 15944596496389) (lf 954849988058611742) (lf 15944596496389) (lf 15944596496389)) (node (lf 125907840344261) (lf 6272631652368769122316) (lf 125907840344261) (lf 125907840344261)) (lf 15906709733) (lf 3391821)) (node (node (lf 55528894308389) (lf 11677368366) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724033677) (lf 9002812830075578630164) (lf 114912724033677) (lf 114912724033677)) (lf 1080994218402152652) (lf 107214061027352))) (node (node (node (lf 9597689991) (lf 6420178585559972954128) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994347) (lf 122604942229516) (lf 34637904994347) (lf 34637904994347)) (node (lf 102762974726248130400632852) (lf 129749620342844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 43433863667727) (lf 1080973869248479256) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 666607515668217864) (lf 34638307680295) (lf 34638307680295)) (lf 6241820701) (lf 3522847)) (node (node (lf 3691175955) (lf 123155906297886) (lf 3691175955) (lf 3691175955)) (node (lf 8486430125394151096454) (lf 936825693676109836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040927463) (lf 3539291)) (node (node (lf 127005338427527) (lf 13422362676) (lf 127005338427527) (lf 127005338427527)) (node (lf 100949364644900102929465414) (lf 8707628904894762926116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735783) (lf 116559171977244))) (node (node (node (lf 79790579942186610048679940) (lf 1008885487811067920) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61027123585063) (lf 122606687060006) (lf 61027123585063) (lf 61027123585063)) (lf 2023641) (lf 8523833455)) (node (node (lf 44531361898509) (lf 109955994943516) (lf 44531361898509) (lf 44531361898509)) (node (lf 137451504287898) (lf 7674593206973476683784) (lf 137451504287898) (lf 137451504287898)) (lf 15101305041) (lf 3260715)) (node (node (lf 12550660251) (lf 954873077803057192) (lf 12550660251) (lf 12550660251)) (node (lf 128106595131529) (lf 9003074034455920082956) (lf 128106595131529) (lf 128106595131529)) (lf 16175145189) (lf 3244397)) (node (node (lf 10920940892388331929608) (lf 15033172022) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 53331750412361) (lf 1062939679261179940) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946281) (lf 13087637548))))) (node (node (node (node (node (lf 155653) (lf 1335348) (lf 155653) (lf 155653)) (node (lf 96218878664843) (lf 113262180548666) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434513) (lf 1044926379994775590) (lf 62127843434513) (lf 62127843434513)) (lf 62129856913489)) (node (node (lf 79174032212100) (lf 1143993478645465104) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 122606955495466) (lf 131403384971407) (lf 131403384971407)) (lf 2023623) (lf 1148555360443678942)) (node (node (lf 44531361882121) (lf 11543085084) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661785629) (lf 7674611221371986198536) (lf 33538661785629) (lf 33538661785629)) (lf 942181) (lf 3326257)) (node (node (lf 10478020865789331144716) (lf 13690830888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7969930299079227113608) (lf 738668408241160206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925227) (lf 3211631))) (node (node (node (lf 1597579) (lf 954875284275494988) (lf 1597579) (lf 1597579)) (node (lf 33538124898341) (lf 8855365009061525962828) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573321) (lf 882798990016872490) (lf 123709085573321) (lf 123709085573321)) (lf 132507192107217)) (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795126824) (lf 122608700391484) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 761939) (lf 3195149)) (node (node (lf 936828446616682632) (lf 13825064988) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11732696719070564040734) (lf 8560226073697495678984) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 8929278100447367282850) (lf 3277119)) (node (node (lf 1843345) (lf 8855274919476792344620) (lf 1843345) (lf 1843345)) (node (lf 44535388872717) (lf 9002749779680795328532) (lf 44535388872717) (lf 44535388872717)) (lf 13429734148749317144620) (lf 3244417))) (node (node (node (lf 13221568645) (lf 79166716444688) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 950352988990685192) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906966672) (lf 1062957271447273520) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 64329148440629)) (node (node (lf 918813498284261508) (lf 954857684640038936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834789) (lf 6051171642093026263048) (lf 33538661834789) (lf 33538661834789)) (lf 2056403) (lf 3522841)) (node (node (lf 83418980840616371454885892) (lf 7822203200455068467230) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7822338331541218279556) (lf 8707601870102859120652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676933) (lf 3539279)) (node (node (lf 88255274414894044026257412) (lf 7822347324439237607470) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121509793800333) (lf 1062930883168141332) (lf 121509793800333) (lf 121509793800333)) (lf 1957999) (lf 116561319460888))) (node (node (node (lf 11208351879) (lf 79168327188496) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 950352990869733412) (lf 61026184060967) (lf 61026184060967)) (node (lf 9002984002601856041108) (lf 1062957271447273532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1908953)) (node (node (lf 113811198713999) (lf 13825064984) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437512780695877238806) (lf 6125057697579801018376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123160135106764) (lf 3309861)) (node (node (lf 1261021641035644936) (lf 11677319208) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535120437257) (lf 8707664920497642422284) (lf 44535120437257) (lf 44535120437257)) (lf 16577781927) (lf 3490145)) (node (node (lf 1035923583015338118) (lf 14227767348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 1062939679261065252) (lf 131405532684431) (lf 131405532684431)) (lf 132507191861423) (lf 139651063988252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 139650460008506) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 936839987327369254) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849)) (node (node (lf 109960827576454) (lf 7600959357463881646096) (lf 109960827576454) (lf 109960827576454)) (node (lf 130853629149326) (lf 1044951123436044330) (lf 130853629149326) (lf 130853629149326)) (lf 6510288981) (lf 8523751521)) (node (node (lf 10035389090457605750796) (lf 1144009971319816220) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638576148527) (lf 1044909887320358920) (lf 34638576148527) (lf 34638576148527)) (lf 106994141370981130044981282) (lf 3391797)) (node (node (lf 10478164998020038557708) (lf 15033172008) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8560262142083443753096) (lf 78069352497166) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235) (lf 3482023))) (node (node (node (lf 1089541) (lf 13826023502) (lf 1089541) (lf 1089541)) (node (lf 59927477723179) (lf 131955086458956) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573265) (lf 1071950177185005610) (lf 123709085573265) (lf 123709085573265)) (lf 1085498367919587536)) (node (node (lf 42333143965709) (lf 139647641436176) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914660876304) (lf 129756532932668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 679963) (lf 3375377)) (node (node (lf 3422724115) (lf 16107044892) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 639588116121894924) (lf 1663171) (lf 1663171)) (lf 7047258181) (lf 3227973)) (node (node (lf 352291) (lf 113261241024556) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947084) (lf 6567806583544469602324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13429734148748914294828) (lf 107212047826960))) (node (node (node (lf 11074183301) (lf 9663873040) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 950373879711924232) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745107) (lf 1099008059235991600) (lf 1745107) (lf 1745107)) (lf 16443547861)) (node (node (lf 918828891648401540) (lf 11677319192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987412517) (lf 639585917903945736) (lf 64324987412517) (lf 64324987412517)) (lf 2056347) (lf 3473693)) (node (node (lf 14228299922) (lf 102265185058846) (lf 14228299922) (lf 14228299922)) (node (lf 1630279) (lf 765688905688498188) (lf 1630279) (lf 1630279)) (lf 15369543845) (lf 3424597)) (node (node (lf 125355399856260) (lf 123156980039726) (lf 125355399856260) (lf 125355399856260)) (node (lf 8117504253868195217548) (lf 747687702258040868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 110621361578709332567834670) (lf 1597464))) (node (node (node (lf 1122313) (lf 9664004112) (lf 1122313) (lf 1122313)) (node (lf 34637770743847) (lf 116009483075620) (lf 34637770743847) (lf 34637770743847)) (node (lf 680007) (lf 1071971067906097212) (lf 680007) (lf 680007)) (lf 17114816755)) (node (node (lf 7600770206283894702214) (lf 1144046255204073496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638710399019) (lf 7674584199774221926408) (lf 34638710399019) (lf 34638710399019)) (lf 778271) (lf 3227943)) (node (node (lf 1261056275853262856) (lf 113254932578344) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135754527527676485877768) (lf 1044912086343712780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282160193960349040680) (lf 3178857)) (node (node (lf 26940786663433) (lf 16107044916) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 90164114718756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773452463) (lf 13087522846)))) (node (node (node (node (lf 1335429) (lf 1080971125435793466) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 8855365006862502707272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 1098969576328626214) (lf 53331750363153) (lf 53331750363153)) (lf 7584194641)) (node (node (lf 5033271307) (lf 109960827043856) (lf 5033271307) (lf 5033271307)) (node (lf 26941189333009) (lf 14160461872) (lf 26941189333009) (lf 26941189333009)) (lf 6510288921) (lf 3252619)) (node (node (lf 9731956877) (lf 442396) (lf 9731956877) (lf 9731956877)) (node (lf 69823216705583) (lf 882780298319200264) (lf 69823216705583) (lf 69823216705583)) (lf 1876163) (lf 3506487)) (node (node (lf 10551960982613777399822) (lf 95669054717996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772262603) (lf 882783596854083598) (lf 15772262603) (lf 15772262603)) (lf 16846282987) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1080987068958376032) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 131955220676686) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724066449) (lf 4161241136) (lf 114912724066449) (lf 114912724066449)) (lf 1990771)) (node (node (lf 81000834017446539126980612) (lf 900806791724777496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319406406334308386) (lf 134155384815676) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1827037) (lf 3227925)) (node (node (lf 12013756563) (lf 86864908582942) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 666609713886167052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564549) (lf 3457353)) (node (node (lf 1466531) (lf 131952938975276) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1062930883168043028) (lf 112713566560397) (lf 112713566560397)) (lf 132507057823917) (lf 1144021517400522768))) (node (node (node (lf 1006706695) (lf 1080943082922541072) (lf 1006706695) (lf 1006706695)) (node (lf 129753983254668) (lf 950352989259120652) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 107756703432764) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 25840603766799) (lf 12482723864) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299797) (lf 8559928836122088685576) (lf 64325524299797) (lf 64325524299797)) (lf 6510321741) (lf 3440927)) (node (node (lf 1237015) (lf 113260301500446) (lf 1237015) (lf 1237015)) (node (lf 15503843527) (lf 76969840869388) (lf 15503843527) (lf 15503843527)) (lf 7047274535) (lf 3490135)) (node (node (lf 88858040197222780681601030) (lf 442420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 765702100767555620) (lf 1695823) (lf 1695823)) (lf 140203907735787) (lf 13086670876))) (node (node (node (lf 40133852274697) (lf 8855220860888101011472) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123585067) (lf 1062972118612672548) (lf 61027123585067) (lf 61027123585067)) (node (lf 103367511432038938879508502) (lf 1071986461069115452) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846250171)) (node (node (lf 1187857) (lf 1080950779503951900) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 747672308155727880) (lf 138001260109995) (lf 138001260109995)) (lf 1826975) (lf 3162411)) (node (node (lf 3959660571) (lf 900822184887795752) (lf 3959660571) (lf 3959660571)) (node (lf 128107132035269) (lf 936825693676224524) (lf 128107132035269) (lf 128107132035269)) (lf 16175145191) (lf 3342697)) (node (node (lf 57727649128485) (lf 13690830902) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412365) (lf 1062939679261163556) (lf 53331750412365) (lf 53331750412365)) (lf 8855513644349823500462) (lf 837764099630121004)))) (node (node (node (node (lf 1335431) (lf 1008916280780783688) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 123158724870216) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858317001) (lf 936842186350526506) (lf 114912858317001) (lf 114912858317001)) (lf 7584161841)) (node (node (lf 10403029131) (lf 112159850332176) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 129757338239024) (lf 62125695672361) (lf 62125695672361)) (lf 1777877) (lf 3547567)) (node (node (lf 9731940489) (lf 13422362652) (lf 9731940489) (lf 9731940489)) (node (lf 69823216672799) (lf 1071931485487333384) (lf 69823216672799) (lf 69823216672799)) (lf 1990891) (lf 3195197)) (node (node (lf 10671546511) (lf 1008900880973873196) (lf 10671546511) (lf 10671546511)) (node (lf 8634004080183119200394) (lf 1071934784022216718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15772246187) (lf 3416479))) (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 139652204838996) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085524113) (lf 129749620326448) (lf 123709085524113) (lf 123709085524113)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 131948911853592) (lf 112709673787525) (lf 112709673787525)) (node (lf 133053390676130) (lf 630578718783406088) (lf 133053390676130) (lf 133053390676130)) (lf 1810587) (lf 3408153)) (node (node (lf 29139004497941) (lf 1080950779504033822) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377215173) (lf 738667307924226060) (lf 125908377215173) (lf 125908377215173)) (lf 16443580645) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 11677384750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960662733) (lf 81368021696532) (lf 130306960662733) (lf 130306960662733)) (lf 1080994218402152620) (lf 13086654488))) (node (node (node (lf 10134560903) (lf 711647909585862672) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 950352989393338382) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 130849266188348) (lf 134704470204565) (lf 134704470204565)) (lf 2023669)) (node (node (lf 81605370723237347941498886) (lf 13422362648) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65425170161703) (lf 7674512142180183867400) (lf 65425170161703) (lf 65425170161703)) (lf 6241755165) (lf 3178789)) (node (node (lf 3691241495) (lf 131951999451166) (lf 3691241495) (lf 3691241495)) (node (lf 1646665) (lf 1044912086343614476) (lf 1646665) (lf 1646665)) (lf 16577798375) (lf 3318163)) (node (node (lf 95668720124038) (lf 1008918473160097844) (lf 95668720124038) (lf 95668720124038)) (node (lf 100948774286038799349235726) (lf 90163980402724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192058063) (lf 116561319460892))) (node (node (node (lf 79791760605864921497911300) (lf 9664102416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 116009885630506) (lf 61026049777679) (lf 61026049777679)) (lf 1777815) (lf 8523800639)) (node (node (lf 26939175854089) (lf 113254932480028) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451504222362) (lf 8560036922513145774088) (lf 137451504222362) (lf 137451504222362)) (lf 15101272273) (lf 3309867)) (node (node (lf 12550627475) (lf 1080973869248479272) (lf 12550627475) (lf 12550627475)) (node (lf 119311039013001) (lf 666610813397794830) (lf 119311039013001) (lf 119311039013001)) (lf 132506789388489) (lf 3260781)) (node (node (lf 90067113590792198824411146) (lf 16107044918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434569) (lf 8707908128071660404772) (lf 62127843434569) (lf 62127843434569)) (lf 7584211053) (lf 1008913530592428078))))) (node (node (node (node (node (lf 90119) (lf 1597492) (lf 90119) (lf 90119)) (node (lf 129204361732267) (lf 116560715481146) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395977) (lf 801731997298212902) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913457)) (node (node (lf 900799099506311300) (lf 8264979093723850162192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384938639) (lf 116009885745194) (lf 131403384938639) (lf 131403384938639)) (lf 1630359) (lf 140204511772894)) (node (node (lf 44533509398541) (lf 95661001654300) (lf 44533509398541) (lf 44533509398541)) (node (lf 11658617006051033448476) (lf 74770817613832) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 876647) (lf 3162419)) (node (node (lf 10478164980977407000588) (lf 13825065000) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560226109437932765320) (lf 747675607495917582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939) (lf 3244399))) (node (node (node (lf 1335443) (lf 13691543628) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 113263388508236) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 936842186350624810) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074449)) (node (node (lf 1155085) (lf 9371954874934276915216) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 127557509644348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1007709) (lf 3244301)) (node (node (lf 1204243) (lf 14227767324) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 8707800026287440527368) (lf 565315) (lf 565315)) (lf 1876069) (lf 3350935)) (node (node (lf 15033680016) (lf 102266124582956) (lf 15033680016) (lf 15033680016)) (node (lf 59928820162573) (lf 747678905225494548) (lf 59928820162573) (lf 59928820162573)) (lf 110016382146554406048989228) (lf 107212047613968))) (node (node (node (lf 10000375941) (lf 954842291477086224) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 74772361216008) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906933904) (lf 1062977062656868400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1675403390463279188)) (node (node (lf 7527046280383705464964) (lf 1008900880973791256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661834773) (lf 6124958618387998687240) (lf 33538661834773) (lf 33538661834773)) (lf 1728667) (lf 3375389)) (node (node (lf 83418980840616371656237060) (lf 95668115193886) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8412634141899923931268) (lf 8781388846397831544844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676901) (lf 3244369)) (node (node (lf 94569074278532) (lf 113261375242286) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 1098959680723976212) (lf 130305886822541) (lf 130305886822541)) (lf 69826572574799) (lf 123158389325848))) (node (node (node (lf 13355835527) (lf 900799095143464976) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994319) (lf 1004396186398179364) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002017000365523092) (lf 1071964470836232252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135256306680024)) (node (node (lf 113811198697607) (lf 14227767320) (lf 113811198697607) (lf 113811198697607)) (node (lf 11437512784544503480342) (lf 6272631650169745866760) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 794719) (lf 3326245)) (node (node (lf 10330573011789929414664) (lf 1144009971319816232) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 48933166948361) (lf 76969975185420) (lf 48933166948361) (lf 48933166948361)) (lf 15503777959) (lf 3514795)) (node (node (lf 26940786663461) (lf 1144030862041055284) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 1098968476816900132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485263) (lf 89620801306654)))) (node (node (node (node (lf 1106053) (lf 1597494) (lf 1106053) (lf 1106053)) (node (lf 129205167022219) (lf 7600977402648716738632) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750395921) (lf 1044926379994873894) (lf 53331750395921) (lf 53331750395921)) (lf 7584194665)) (node (node (lf 109960827576452) (lf 7822320286348798918672) (lf 109960827576452) (lf 109960827576452)) (node (lf 130853629116558) (lf 1062965521945559082) (lf 130853629116558) (lf 130853629116558)) (lf 5973385289) (lf 25770836080)) (node (node (lf 10035389090457605750792) (lf 102258474123292) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638576148511) (lf 1062924286098276360) (lf 34638576148511) (lf 34638576148511)) (lf 1892581) (lf 3359031)) (node (node (lf 1302559) (lf 16107044904) (lf 1302559) (lf 1302559)) (node (lf 5302231115) (lf 936826793187737614) (lf 5302231115) (lf 5302231115)) (lf 16846266603) (lf 3228021))) (node (node (node (lf 872488965) (lf 1080980471888609364) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 139651667968076) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595473) (lf 97860561813552) (lf 132505178595473) (lf 132505178595473)) (lf 132507124990160)) (node (node (lf 42334217707533) (lf 2684583960) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 129749620613180) (lf 1466419) (lf 1466419)) (lf 614427) (lf 3440913)) (node (node (lf 10403094675) (lf 1144046255204073500) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 639588116927201292) (lf 1613893) (lf 1613893)) (lf 7047258149) (lf 3293509)) (node (node (lf 1351843) (lf 8265096202707324796972) (lf 1351843) (lf 1351843)) (node (lf 130306155323595) (lf 801722100888240148) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873101) (lf 878304191582781456))) (node (node (node (lf 13221666949) (lf 79167521783824) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 936823495659749384) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728707) (lf 97860696113202) (lf 1728707) (lf 1728707)) (lf 134706416615636)) (node (node (lf 1171471) (lf 131948911951896) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 639585918038163464) (lf 64324987412501) (lf 64324987412501)) (lf 9224371956932425629850) (lf 3490077)) (node (node (lf 116558232961156) (lf 8855337962174994251806) (lf 116558232961156) (lf 116558232961156)) (node (lf 5302198343) (lf 765688906493804556) (lf 5302198343) (lf 5302198343)) (lf 9003074085041038983332) (lf 3359063)) (node (node (lf 1026915284114751620) (lf 131953073193006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 8560036937906308562980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 110620845065368920025317422) (lf 139651063988248))) (node (node (node (lf 13745036271623) (lf 1143993478645350416) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 122606552842276) (lf 25841409253391) (lf 25841409253391)) (node (lf 679959) (lf 1062977062656868412) (lf 679959) (lf 679959)) (lf 17114816747)) (node (node (lf 7600842263877932630150) (lf 17046683672) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 8560027915313891016712) (lf 33539064487979) (lf 33539064487979)) (lf 1843423) (lf 3260711)) (node (node (lf 1261056275853246472) (lf 426024) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 99135754527527676485861384) (lf 1062926485121630220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108807456308923179341512744) (lf 3211625)) (node (node (lf 57727649128487) (lf 17046683700) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092016033906830) (lf 882795691481989156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203773255855) (lf 109964249595944)))) (node (node (node (node (lf 1597573) (lf 12483584058) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 113263120072776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 1098969576328642598) (lf 62127843385361) (lf 62127843385361)) (lf 7584194609)) (node (node (lf 2885804043) (lf 9371846788543219826704) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688745) (lf 14965768240) (lf 62125695688745) (lf 62125695688745)) (lf 5973286937) (lf 3293443)) (node (node (lf 114908697059469) (lf 1080966172666970140) (lf 114908697059469) (lf 114908697059469)) (node (lf 69823216705567) (lf 936823494652952584) (lf 69823216705567) (lf 69823216705567)) (lf 1925351) (lf 3391803)) (node (node (lf 10551960982613777367054) (lf 837764092583641132) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13758980235) (lf 936826793187835918) (lf 13758980235) (lf 13758980235)) (lf 16040943819) (lf 3449251))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 139651802185806) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353741) (lf 107756703416368) (lf 132506252353741) (lf 132506252353741)) (lf 8255348851)) (node (node (lf 81000834017453136196747268) (lf 1080950779503951896) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 92487031319405306755432466) (lf 5239505895649074839560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1810643) (lf 3277077)) (node (node (lf 1220629) (lf 86865042800670) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 666609714691473420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564517) (lf 3539273)) (node (node (lf 1351717) (lf 139649520484396) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 801722101559345172) (lf 130305886871693) (lf 130305886871693)) (lf 132507057627309) (lf 13086457880))) (node (node (node (lf 2617319431) (lf 9663905808) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 122604942131212) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 114354578505788) (lf 64327135043605) (lf 64327135043605)) (lf 2023655)) (node (node (lf 43432789811215) (lf 954873077803057176) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 9002650693891923230728) (lf 64324987297813) (lf 64324987297813)) (lf 6510321693) (lf 3473695)) (node (node (lf 2080579607) (lf 8855392005370522796062) (lf 2080579607) (lf 2080579607)) (node (lf 13893165191) (lf 76969975087116) (lf 13893165191) (lf 13893165191)) (lf 7986864231) (lf 3359067)) (node (node (lf 88859811120685952419553314) (lf 1008908577555300404) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535523106831) (lf 7674611236765148987428) (lf 44535523106831) (lf 44535523106831)) (lf 132507192090831) (lf 107214866432028))) (node (node (node (lf 40134926016521) (lf 95667175669776) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 950352991003951142) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777875) (lf 1099008059235991612) (lf 1777875) (lf 1777875)) (lf 1144052310303654074)) (node (node (lf 9346855575561) (lf 10603446300) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816283967642) (lf 747672308961034248) (lf 102816283967642) (lf 102816283967642)) (lf 1843297) (lf 3195179)) (node (node (lf 3959676955) (lf 12482723880) (lf 3959676955) (lf 3959676955)) (node (lf 114912455598217) (lf 8707745985290935238668) (lf 114912455598217) (lf 114912455598217)) (lf 132506789404873) (lf 3178861)) (node (node (lf 57727112224777) (lf 13825065014) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 1071946878650122276) (lf 62127843434573) (lf 62127843434573)) (lf 9372022478413690945710) (lf 878304193461829676)))) (node (node (node (node (lf 1597575) (lf 1080973874818842696) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 131954818023496) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573325) (lf 1044928579018031146) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665)) (node (node (lf 11476770955) (lf 8855364976076177129488) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 14160478268) (lf 62125695672337) (lf 62125695672337)) (lf 15101272265) (lf 3227913)) (node (node (lf 114908697043081) (lf 1080976068271767580) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823216607263) (lf 1098953083654209544) (lf 69823216607263) (lf 69823216607263)) (lf 1925315) (lf 3244349)) (node (node (lf 999886538786652302) (lf 11543167020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1679437) (lf 738671705970737172) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3383707))) (node (node (node (lf 9463472261) (lf 16107724912) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 131956428636256) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178546321) (lf 130849266171952) (lf 132505178546321) (lf 132505178546321)) (lf 16846315699)) (node (node (lf 112711552868493) (lf 327704) (lf 112711552868493) (lf 112711552868493)) (node (lf 133052920774802) (lf 7674476113383164837896) (lf 133052920774802) (lf 133052920774802)) (lf 1827019) (lf 3424537)) (node (node (lf 46731190542357) (lf 10603528222) (lf 46731190542357) (lf 46731190542357)) (node (lf 125908377247941) (lf 738667308729532428) (lf 125908377247941) (lf 125908377247941)) (lf 15638241477) (lf 3359055)) (node (node (lf 88255274414894044227608610) (lf 102266258800686) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 121510062301325) (lf 882786895388966932) (lf 121510062301325) (lf 121510062301325)) (lf 1080994218401956012) (lf 13086670872))) (node (node (node (lf 11208302727) (lf 8855148803294062952464) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060971) (lf 950352989795991572) (lf 61026184060971) (lf 61026184060971)) (node (lf 9003002018649834406084) (lf 134148203724860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023657)) (node (node (lf 113809185431691) (lf 1144024264971190296) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437260579116744491030) (lf 8559955857719852957704) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15101305045) (lf 3195173)) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (node (lf 44535120453701) (lf 1062926485121531916) (lf 44535120453701) (lf 44535120453701)) (lf 15638257863) (lf 3375457)) (node (node (lf 126455515504802) (lf 13690830900) (lf 126455515504802) (lf 126455515504802)) (node (lf 100949364644900102929465358) (lf 90164114620452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192058031) (lf 123158389325852))) (node (node (node (lf 79791760605869319544422404) (lf 1143993478645448720) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 122606955397162) (lf 61027123585039) (lf 61027123585039)) (lf 1728711) (lf 8523735103)) (node (node (lf 44531361898505) (lf 131948911853596) (lf 44531361898505) (lf 44531361898505)) (node (lf 33539064504365) (lf 765686706665242632) (lf 33539064504365) (lf 33539064504365)) (lf 1013431976714764496) (lf 3178801)) (node (node (lf 12550627467) (lf 13422362664) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035209) (lf 666610814203101198) (lf 128107132035209) (lf 128107132035209)) (lf 15638241481) (lf 3309933)) (node (node (lf 90068884532267570048622626) (lf 17046683702) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523123217) (lf 765703200144965670) (lf 44535523123217) (lf 44535523123217)) (lf 62129856946257) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p21862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14dc0d4825d043a025c0fe86f90f2a1b840df82d702922b72095c0b7036a04ac0a282c18a32077a0a2c1b50586006c0ee412b961602dc0a281b5149a29441608409003601ac034806505862b4c31e8b17091604ac36e87990dea1174582866506950b0658580b7058205140da85170ac6158438f8b29164a181c1838b1688bb025c0f24409816e06d40f1434b964a2c2c05b814502522bb41418b290c0e2c5c118830782560bb636f8ca305490b060da8021057507960948aed05da25a20a2c1b504ae051400c802103ca1464161414584ae06d40a281e5003601941618ad30a3a097465d414584ae145c2b182191652097c58240b796162bec05b8261164102de58580b70f321b7458b812b82522bb40d4823102562cac0a28b270a6606fc0e08409005a00f40988a4f164505160da863b02522bb40d48145037a31fc20441458a8604a4576802d007a00e401a8b2315ba2afc194845d058104ae0d4853705a606fa093c5870b4902de58581b502522bb405b82bb057e18ec59586c502522bb429b82e903522c5c1698ca9037d02de37a8b0b036a04a457681a90042004c0148127026a04c456e8039016e0c1c15e85130a3a18d431f863b165614dc16b81c30dc21b8c3ca87890ef61adc3c8871f197e085c58b812915da0b5c29b812b164e33442d5412b82522bb416b8039149a29441248abf0306051422a8457164604ac1a54cbf82522bb40d486f5160a330c0ff471f82522bb410d821d042e2c12183c12915da0c1c362c231162d0c1e174812915da2b7401c81a903fe2c1458b8409037a1b7c370879b0f2a1c0438f82a505460c1c07a8183157e030c12486c4816f04a4576813115ba00e43748afb161606a4281850703b2001c02c8ad3016e0ba458b84090462070c654c6e10f2a1c7c1844969835208740fe40b78a0616140948aed02622b7401c8021161606d40d482bd0a2618ec59582d703861b7c370879b0f2a1c043538ca9164e25a405b8cc4995316142c48ca91977086458240b782522bb401c82170492086c55f8b17030602dc152839f0bf216ea654c5890b0e2c141428b28949f11740a84a4b8c46160a44cc06b03c51dc63ca87708eb705fc0be802a8d8b185c59346b59652181c15246958df232dc44c46918d220032324c28100ca32a231bc26905490f0e2a385bc8767166c26743a98f2a1dea1d0ccaf05550c2e19482c1878e0d2a0a3c3270a6a115c19b412b87860ecc2674129961606bc65f8b1705822cac669802d00922afc0288b23009a2b740c18cbb149e292c18584570a6a0c9c38f86950d6a1cb43c78145028e0cd419b8649025204ac24b83a9074218dc259875b0d3b05b434e86c48f2713241e846998c92051434c879299ab06bc2a381cc99a319241cf8cd099a706bc0e685410a8e2c943198b271616184c65d89ec99a3115422b834b1645333e033848a999b0ca41a54ccb8ab6160a664c5a5054a328c3bc42c185822c5a663c06503c11a963528ca38f361c02488c1dd03be006428b821885830b0438d82450a96091c0d781cd157e2c9c65d8051009a2c8c1e78add0756060c488471b8a960bbe0d781c88583152c0d781c90a9606bc160825300920732160cb050a9606bc58b871b05d20bbc58882c10026073238dc24b157e2c5c58281ad0a9632ec0d781cd001e013456e871b160a2c2c0d782571946097c0f08563165133165828cc3962e0bb61768b208f0316b434dc69b0f0133063cc86e8997f086c0e481c70a8e0124593823b157d32f60d780510a9a073265dccbb165606bc58b82c905aa2c4456e804d039a144c63f4cbb835e152c0e68013009a2b740d78b17058e2c4465cc63b057d32de34a86ec996b16240ff4cb38b1e16442674cb1854a32be37487990dfd073e0d7854b0c76073c00982be995b1bac655c79b0ded32a60f0851704291c6e0c1809304560c1c0fe83d30e352c2619480510a9a0d1a35cc32900a215341a446998d321ae21e9c7990de90f3e1e984b9079d0e5e1cb83d08d531d743544b038f2a1cb2160c63b05812be60d780510a9a072a512c77b14231e543704a0f8b3a029410b45c38dea1e643bb45bf8b7e14442e14899835a016413781d8911b1ab4445c79f0da103ce23a86d50f2e1d42078c0f1003203ca204caed162e0b4456e43f787ee2264445840907e6227a1fbca0f1116224c1fb888c941f283c50883f91429283e2088405141d226620b840b07fe2892445c89911360ff44454af380ae15540ec425b84b62bcc57f82611605096e5848af904b62bd2584c26d04b22c22653c4ef09fa1a1426483e6994b11c40b547358f1a1cd2651cafb161609645824aef83de079c5774ca189de107c1c983e8993f13c464943798506327a1b8c37906e2122a64fc5990be932762cd8214871b19d43398524870f0e3423c83868b2f0ca422e8549069516562cb8595099d15ce3ce874a8ae315cc280857099371e5c3654c9989ae061c27c8c978d921e743b04c9589e20d441c9841d07d1324e1a883ec992319c43444c8f89de10c427084fe991b0e4c1e54c8b960e2bdc1308b129913166410c4c878da21e7c35d47a38db21d9c3d142f982ea0c0417842f785f2133417b4c858b1216920bcc15f02f2067a641c2b105c5181630285ff18dd32060ae819298ff04c415f4c7d8352070263dc0470189) (ReplayFast.packedGroup 6 0x6cc10a43eb89e20faa1f3c4f107cd0fb627883ec87df13c41f7468589e61a12344c4f30d112bb60948aec80d701ac58842c3836a0b0a15fc1b5057d0aee0da82ba857b06d415e4c7f836a31fa345c4f30d15226632c8898941f06cc5074c8f893e323a0bcc4f502f1067e27a819e9a1f064425783dc9a1b006c0a74d0b82b207fe24a84e702da29440ff4d0987260f42683c5810ccd341601f80849a07048c0464d0189e20d442454cff8caa023a1b9c37309151cb62d383a987521cb23a5c74b0f3a1af40b24b2189de2c8267ec71d02c933ee1c984e1083e0f2a67cc4ed02ae064a0e4c1af03911cce3cb873299ef125c0b64c938bca324a67accd1027a33ce3658a4f02c90be6335831105f1324e27a80e9192511662258458831702b40c54cf180ee0442677c34f06d933b637686ac998b13746624ceb82860622674c6d50e260b9a34bc00d0eba1a5a673c53b0a4933960ab816899c701cc0b64c8189da0c746404ce189da0c6464047298e6a1b02359c7290d651cfe52786ae8ddb1e7c39f446b807e030a0b7c1b30dd905960b7846b02c9335e18d8cd699bf199c44c850a88bf113422f4cdd815a0fe408641e5889a079260bc6570aea199a5e6cc07182e0b345e64cdb8916199c2c0835a964f12445934cd98636074c14a8c0299af074c1734cd3884e327a64dc70b02d11afe26e80ad0d7e326c0c34cd182ea0c0409e8188998b02b40c34cc38726133a65fc4db027e055c3644cbb897612f417d4cb987c603c2653c2e305e21c4638887178f3a1c5a387c79f0e1d17a62f48ca28e9f1e7c3a784749947196432d8524965713bc21d849f09fd1d0e3c68742965301d40b64b27827e05a217cc2b105f12c9622884ce9643138421b84fe961701d40b341c98a820722582c493082a13e257dc0e519291b8e22686e28db71ca436d4add8daa0b8c389c7970e252b4e0b48a518ec6293e3cb86be949b195c32985248f1f1e543c746f582b20c3c52646d18dea1b42526c49509ce05dc3848192949719bc336852492d3011c0a4802101952266228866d0c811e1e13b8c3e88c7113427184628efb1134231445f8672117a3b2c53b0b791d36226845e8e431d9c3b2471d83121c2e18486bc856f05cc0ab82b703251c266438168811f13cc2f1868a811b0234007808e8a1715ec28547078ab614ec52545ed8bd217b42924567827e112c2b346fb8a7a193a37bc5d50bb6149237ac79f0ebd1b26248844b0d911bb62c982148dd3160431946d986a20e2a364c45b02d21b163a5879d0d791b0e33886b58caa1a1e27986868b2b1d2c3ce86d28acf116c3a687970d960622285c65509e615d4292866f0baa1a12282c44d0c9a1654292445d8ece1b62184c79d0d910ade0c482b58da21e7c36341ff892a13e20e0c03d03810796271833908c1075e2b38565091506fe2cc85f2837b14ac2b641bb8362159c44c400582522bb458586c50009002e02380ca800b075c585825700d62c440948aed03520ad40df8afb000a2c940fa81bd0dba1b7c3cc879b0dea1c1c38081e5056e002c4b481ba83cb0ad4585812915da001459281f5037a1b7c3cd87010dba1e6437a81bf15f6075c12b81a90a1607fc0ddcb0505061ad2002c2b50612075c3618add037601ac588812915da06a40f282b7000a14120f2c06b162218e422e41bb961606ec15a8309037a0a8458b81bf15f603d412b812915da06a438587890efa1bec3748503038a00b4001803503ca2afc582809f01860a0c1248b290b0e2c9a374c2b5037e2bec0dd80f503ae2c2c12b812915da06a40ff8b0505022b4c07c8abf008e027c06180c504920e7c59385330b4d1b0e15a830902522bb40d480390a0b071429b845d8cc22caa184c2b5162e075c65442db8ece1b0a159c09f018506fe585812915da079c0358b1116420b6c0eb8257035206f436e87990dd21c1c0ea8009056506ee0eb8b0b1642095c0358b1102522bb40d4830915a606ec57d828705022ca4582858b03fe1bdc3cd87010c160aa20ddc2db03ce0a8c3818795037606fa184c1d7056a2c5c22e87010f361c74184445d961604a457682570546079c57d82a9162e0ad40eb860b16520a0c1848b050e42293422e42b580d62c440948aed058a2c5a0ebcb2100d62c441758b168377141428081a90dda1c240eb81bb05691b8610d85bc8b2f1bb433f87950f0e17320dfc1a90dc21bb40e0800103a906f60948aed035206f40df802d007a00e401a85330a6e2c8c56e8abf164e2cac1e38596819b328c36f40c9819200440664a4d8f121bea3c8c58b04ee025c100472f88f211ec653471f8ab617ca37cc09704de0802371c4df08c51ade19383ab066d16ae0da8cb888131d74397434b8a7616ea183ccc10db90b06289851d0b8107f61db83c9099d05160238148825719fc2e640b7864e115c19a406b961604a457680b703ce2bec0da81f5164a15840f1806900d6006c5268a51057e18f4332848a816f2c2c0da80b702560ba40fe8b05028a078c0948aed0a32158c2b08b29164a14bc1a5414585d2003c00d806505822b4c31d8145165507f658580b703fa095c0948aed05062ca458b82310c160c1a0fec1b503fa0b040ee434b836a04a457681a9043a097c2c581ff0df21e5437081c1007231fc56e42c1836a006c15f41fd836a0b020a2c12915da)) (q (ReplayFast.packedGroup 6 0x8741198231169d089e112822716a92cee59d8bdd167a08ac5e84b3b9b4e2cec11b8bd29b53087411a8231185508a611282291879369e110821f167d34360078d0c9b4b01342a581ca9b47055c3848cf89b43013c6664d8180ea07fa39ec0750e79157e2af855d0915134e269845a9aef151c12581ca93cf05640b449d393ce0c744e94d75866211626b7c2fb19220bda655c24902dd2bbe10182fc93630564388c2b10622194417c871105c523166558700815302a44d8479f9b020e0a347c13d02d102a646480a903460694482879f136a1a3c6d089428d1f250c347899f1aea2bba347c99f02ae2bbc35d888b10e226dc6b7868e8f4b1b3c38c415380e605920a6c15300260532054c9050f3e02a446488c5136a267c4d984eb0ca2056409f84db164e112c35d86bd149e1d3c2b98763069a116427c832f07e20d7c4d48783894616041c140a98152232237ac33b0b660f2a347cd7f132902a64d989050f3e23144da813f09b61bd43fc87fb0d1e26dc43887a50d86195458189a7011e1a2c3438175132a17142ed85e1149626b4293840301b235f43c1875f0ec202b405486ed0ae60f8422c834f06651bd60d08943027e26dc4cf86c30dea269a3cfc79f1361347e00880868f3f241468f879e8b2b064c2ca845a9a3f23240d181a51aee124409f84db10e2250c4cf817302ae19446ae86d30daa0c24527818702ce02b468f89ab191e26a26bbc94310e226dc24886c31aed36864cf8d9f95de321c6ae4d9d8092030a324c0a30c91366e07483ee9b2f0a64087479f936223246cb88c5120a26cc4cf894302b2068443884190f3e35f26ccc599050608521e1c5930785365e4d88905118a23246cb86c3136e1a344d94d9782ae04fc4cf8d7502d1365621585e50c61364e39a83e09b2312e427f4d8f884218ba6c6c09f0429362e1718d898e1e1aea6c3c5e508420faa6c2c05f1a09360e37b86849b0301146664d7f8bc632226b6c31f1ad935f626984f89af717841f34d7991161d7c3ba4d77933e055c4b0807302da35d635d888b1a7e269a6b9c5ef0d1535c62ad8a4a9adf0c646b6c0d5032d1b260ab814102d21b2435d84a9111632026b5c58d0a4935a603981fe9acf19c417d4d65850e17d269ec0d71a7a0f7a6b1c20d05f934de06b810a935f035c0c848c782ee34da462c8c7118a12544d748c7892212344634d6180e6134c20c81fe9a1701cc68545eb8e621b9a2f3c5eb0bce14926afc545068d35760b98c809ab705cc0c94d5986b6122a6a0cd410321355e66e86010759347e22584ed02ba32043698d1f0da9355604d80c29aa70d441f34d5182e606226a7c5e10d0935361c784b29a97012c1a24d4989960f426a3c04b0a920d226a2c34f1931350e1a4854507a132362108c8c8da31b4427c454d8a9a33326a0c47107b934fe18781771a2534f625781909a770c240c34a5194a22c1269cc48507dd34de18b8cf8994b012c1a347898c7e31fa39ec15701ae059c1b7ca4f0f110db61b7836d08ae329219ec49b0c9a0cf43a646cd875a1cf43664d35827e0592699c05b010d34c600d81489a5f19c434347358e861b5a2ebc047018511d623a873506d90e661cc85d707cd34b60bd819e9a5700840a447898daa1d043c44d2986a20fa2693c34f07b9349625084fe9a47012c0654d2182ae05cc0c8415f82be00aa68fc5730ea20d8422c4d1d8a920d1a68dc39307cd346663e80cd0559345e25783dc9a2b284463e4d0f893e13fa66bc53f068d32d626f849909fd32661c783da960b135c6884af389c213fa577c159164d244626d8d110f3f1d8c3ceca4f164d1e6e29f83428f330d441c1479780c2122a3cac33f0e991e362a185450cce12141c1478b809a1192282c64b0a091e262748d0e856f13b415b456789b6159a3c1c4e719311de63288cd68eeb139c58241c18a7207023b5c1b3122119260d986488df306ac37c46b78a621ada3b3c1ed15dd1d760f88af2835b06b465a419589da06520eac1ab03a907660d581d8840306b41004333864e0cca19ac32706690cde1938336838b06a40e243dd89d20f7222dc44b08b506662768198832313b40c8419789da065a340c4eb0d010f8627483e087b713a41ed43df89d20f7a0e1c1a903851a4e3b386928d9f1d9c367400d8f2a003234fc7950d3d14363cd850c8e571e6c39546df8f361b7a3acc79b0ef11cf63c6873c8d631e3435846f38f1a1bca3a8c7970ea11d4e3ce87528e771e7439d470d8f3a1c32259c79f09651c9e393878a8eaf1c9c3ba47318e4e1cc2355c75d0d551a863ae86a08e4b1e2439246918f321a423aac7990f051c8e3cc87228a1b1dac28644b38eae12ca3a9c759096511d63a984748ea31d4423a46938eaa11d2006c6930019344e0ae819389da064a688c49509f3139c27c4cc78c7604cc15f445f8936138c22f4c93884e324a0a3c03b028d1e460d68790993b06c466343798ac60de2648c1b3193932262798c90962306cc64441cd835e07321a1c32906850d2619483488c83114432041cb835e072a0e3c1af038d078e0d881e2842306cc10844ff89de13fa0f0c1b103c1077e0d881de83bb06c40ee4467889a119a230c44d08c111962268464873b0cb41ce434586520d121a3c329068d0fa627883e886b70cac1ad421983660862109c1b30425085e0d98216842b) (q (ReplayFast.packedGroup 6 0x148428f832d15f922ee02d80ea908f22ec03b88468a9b01442a64e81809a07326fcc04d1bf139fe0ee81df00d2075a371c4990dc6347453f4e7d8b26085a73dc06d0ecd335e1ba8cd69cf304c417d4e7781aa0a640864e758b2616ea739c5170b751cfe39f810a9ce3016c0424e6f8a2614742dd4e6d8b26084a063c09f018d39ae65e83869cd3143c0e64e678a960732732c5e501ca0faa731c20305153986051828e9cbf15f42e04e5d93e601d444145b18b6214926d0c5451b41037e1a880de9cb70fac1f7835108913966007801101d51cd624f84250db10f761c780d703221cd41ee4e5397ca08a46104ccd8656113c2454c5f96c6115c59a4bbd986e310422b8bb08fd32ef462a845718bd1f6e1c583850a7e33323eac05b007e02223e9c7db0fba00aa041c7d50fa600aa040c0810002020a3f3c7e70fd200aa6bac7eb0fda00aa694c4291a51136626c8d749c2b07bc70a418b89ba062a347c1590d1d1e3629d878c845308741144d5189ae35426fac5631be937c62708df09793027c5e44e178086071a0e0c1a903811ade01b86b694ff126453f465b8cb6196452586f70d110f6e1fd834f07b5365e03a8d96979f10e41e64b0d8932137c3a645f3865a147c195851b085a17cc1f44afd8cee133a2f9c0e50be60f9a572c0170a2a072a3b3cae5161a1d9c5e781f315f9165626d8594980b0cb41958d7a961b2b945868be303d230123c1c32906561e0a54eca9d15631a345584e11893a1182558c5251562210a64bc30102ea0622558cab103421ecc40387cd0fc61b0c20c84d710322ad65828c9719a12ac636187ed1032201c3e687e302ae326a550c141027a1f722cac14302e6165254ec8390a490e6e5d78ba103ce2ea206fc0df07360fa2542ce110b76163c3424a7f89be11822b3c4910acd29ae05185991c2d299e5358a7f150a08c45334a7f843e394a535ca9714d6089453f4a99840a2a5a53acab114ea08c411f8a9c94eb29ac11c8a748617012c2a2830a94e329c45508231153117662ef85d90a492a965318ab508ae2a92655c09f19551d760d5875c9caf017c0424e559b8615b2729c21d14dd2ac65588a97046a29ba728c09f0421296e2a080490395295e2b081de94a7394452b8a5b0462294a728ce5114d608dc5374e51846608f454b4e4f82ee33e2719c6a10dc9386622b89269493088470c420787b2227a102ca4903e629ba0edc207040a076c71981e29c9b158c0f14e4b9c220a32724c37f0111076e28d81db0055391e2b081e29c8b1584721c05f03c539062c482009c7f158c0ef4e3d80ca077271dc5870b4d38e65378a9703ce29ea4b9c05f03c1250602f81dc926f24dc4a0831912e524de18f831b126d1e8e3d186809c6f03d40d34e35860e09f2719c01f0a4938c602b8e289c5f162c10046078c0e38b62a9856e84fb016413e8e289c57156c27884f30b1a188c2f84e298ab20762713c4f109e616642ad85f69c4b028c5884d7d891a35f2239c7570de10b862b18c9c85bf0b8423982de9c4706840424e218946022a70fc0a30502085270ec03118f9386e51285a69c33024c70c4d658b1a158c31283e31ac900d601a8c7c9c33162c12f82a7118a080270ac0591c29385e14282148d4b0a9c35280b49c2b155413182a7195e0762709c5010a0e169a6f1c03f0226378a708c58d0b75383e02e8e028bbb17741aa83e69c1b138c1c984210b660cfc1e54e0b86f614fc02283489a6f0fe469b4e098a76150c33340a1825e02840154e0796aa2f741208c3c9c0b084c10c809f04a93636022853f06f60d1a5e4c2450092032a57ac2471bcd2b9657a81f503de07e45724af5979207dc0f58af497932f245744c1f97ce08f45b14bd997b230a45f9821d18752f6660f821f04622f6260fcbe3044a307a5aec5991b192d0e5a18bf316da08cc61d4b439c0a2d741188b429c0b08f411b8be29c0701040454e01863236b26ffc0110042052a6fec1eb03de2f72621c025002e032a60dcc1b17be089461a4bfb988637f45fd823917d937f6118823518b5310e5ef8c43047e30d26fdc0431bf3151c0e54df78d661da26fac28303bd37ce05681109be3107c27f4def8092071a6f6c59904252f260f88bc89bd7056464dc495193537a626b813d19f9379e2a382ee831b011c0a84185830a12a40c64de58096378e04d80c49bc3027c0624ddf8c660f8c3154ddd809a01442304ddb884a278a3a1c6d70e861b5427680d7069e1d4425583dc9a771b4c05684dd1a7518f615e863f0c7a1a1a6ecc17b034d013e3be874d0262013c0a44dd7897612f417e4dd58406093a6e9c3ed07d6121c265819e83cb126c0f24dd189360e2a6e7c2150b32164c3174dcd808e012c230478985fa1e2417b4dcb99461a2a6bbc0491aed372604d80ee9b8f292c2f4c6870bd21a226c0c4151b01371628982bc9b871d5c3734dc185920b8a2f5c5eb066536fe24684d70da6222c18485730ebe061c22c83a509f136f646982b111a936ee2b7807d1b731a843b94d15855a14cc68a8702993704f426b8c9b19a136de1f184449b6b00fc0624db384060bda6d8c4c90d1136be31f82be82bf05840af4dad827e12440b987089b5705640ab88f288eb13a41a784749b4f05cc67c4b3b88ba1c52384c15d0e12344a39ec34f0e79089e59d8da7044e306411e8b4c9b4f) (ReplayFast.packedGroup 6 0x15c2652c3bb19ad02de29f8ca4807700ec05b4f3584362be2799c05d01093cc60438f2f8032030a2d1c3a90b453cb610d871a9e571554239489b913602c442a4f298cce354e32982be8d3302c444e463984360322096c457007604b431c82cf0d311d2624f84251b22354a26cc74909b13c9e03a83ff02153c960af848a8abb0574328831d0ab93516262868899bf195466f4459827e11623a4c7490dda3512791c17b099d116e26d845a9b6304f4679ccf3030934e66d88d389a6f02b46a086ad1a6d344e26f84991a253c8600c80c4830f136c09f818699e30a6c678419581aa0c7c0ca455f8abe160a78fcd410d8d3c7611d8b1a9e37192c32685ec9e33143c2ad8f178c9e199a3cec79d0d953c561c98c9506a20f3408983849e27128c1c54de587763792788c54b1d013c2e346898c9dcb14b477247438ab2162c1388f0a88e70764239856c8c230274062455d8e8606621a4c55d0abe0dc424e83488c0b18443028c690bf631aa308cc6d18e2184463a42299e2236a41148c189e232f745fa822317a53c3e24881730286368a735c43f0b0239ac3b34ceb89b633aa71ac2650b9d347e18e82b698f3146432748d78942195433346f98b66149234ac6950df1223e32a868a90d70a042b08c9c908f211c435807900e6223a423c84711ad314e29f834897d70e8c1b2833297d3115c4f2451d8a3a16f220dc5ff07b2106a5e3c47d17750f3e2db83ce977706ec0f1806909152ede0b98744974b38d40e14ba18c16188430b8c7885a7006468f42d197420b445db82d3058a2eea5d0cba1174a2fe41678be8974b0b1c16a8bea97432e845d182c917492ede1688bb7059a2f1a168c2d705a20b2c6294f0d803200440424e338c0238ea1c0c38101191bf629b82d70072070a355c0331c6601f206ec0970f22037435586fc9e17076400382009e1313340cf4d0f887a343a594c49716513c1e26a840f1a213c161588ca69e0717943174f0180b637226a0c6ed111605cc6a04eff86a60e222a4c5491949112625184a108913bf600d802101dd3bee00880a31db938ce71981c09df313745154ef782f634bc644848914d6067a77accd504a6071a779c0431dd315040e64e61814608420a8c453089a05424bdc5390dbe1cac77481c2847b08f44bd42138426398410b4ef18b36085a777c01903c1381e708864e9a9b010c0e64b4583ea00d259ec05904c60762120c05f011508f6120823d046208cc5b7423d84822d7c11e8e06848308fc120823516a925ee5a2897b167a090c703497b847225ea5a2cbe5168a08dc5fa46a5812208ec1d586a48f33194417342b7827a0ada20ec41d0f3133b627484d51a9933761c783f901b20f7c6768cdc825f04bc0a44eed889a11443274d97882e365a6abc5e51c191cee1c783f901ae1374056817303221b6c36986d70e761ac46ab4eeb8026003c15f851903c53ba60a083349dcf1474161402f805e14a41d58ee586d20cca2cec59d042915fe09f8da28af315fc2bc8a4a9a7b1bb44458d3c8f2b193424e87948f1b128c3c644d3891a134a26cc48f09b11f5608987d499b7305c66d41db8362076a1b6c49706d91d0e1ff87428d9312443644ee383ca193a69ccd390d1518ee31d864e8db7035c36d83de9dc3287c3468a2285f70bec31d86669dbf16cc3194d5982c6356276ec25319aa09324bdc23b167d21ae435807512f53b6e02681ca971f2cc40818b8e9db3114c22882be9daf27bc34689ec9dab23ac769c68d11dd3b4651a868d146d345e24e8462832f1bb444580d7032e06542388d169d9f055c0cb40df8852037a2bbc57d0aed3a4e0248e928aef15dc2924e0d81ca108c2eec39307d513c62e28630884311342788393084217747064cc389e2330a1a0c34108c13b3627883930842177464685b30b5e2c926c3c3931b0d036e06d88a09d971cac3b74d3d81ae34f423883e09d9303546cb4e8d872610746a94e0d9c1a3a32763c42107261774278835107322c942d9833b19192c96292838d164935061c780d71a8135ee2178d7a9d8b04843194ec38aee0e1a44cc8990ded116e09f845a9d830054013814888cf1df4233849b1611196e32d86869d7f00c429981c29d7b04c475dc04d02a13ae639386f09a3b118468e877c9d6f01340e347858eb21e1275ac173027a368a759c1ed1c613ac60da81b305ed3abe2db82549d5b0a34755c06503c533a62a285430e991d160ae831919c2074c674472982d61ca467746db8e8a1b6c0c8470b8e1633921afc35f0e9d0ce621a833907993aa602d802a9d4f055c0ae88d29d4b080c1264ca186ae3282198c8a3112a0cc444e4d439a860f32751c3bb1a953a86020814a9d3f271c06b88769d0b3a140ca4e9d80ca03aa397cdcd01891a1639785e1085612e425d83e7090a1a126a2c3f31a893a6e19f8b0c9d33055c0c84e97887e18ca366c0ad0d9a062a74ac2031bad3a4e12280c6868715141a14e91893e344a743cb091d0e0d1a747c2fd073b16741ce4e8d871a133a745cc6107562daa744c0ed05113a1e2a2824e8f3f12646e686e28e6b10941a8849f0f3e1cd2742c88d02191cbe2f0842b0e5e13fa276c4ed071e035c1fc83dd032211b43a986d29a27109427f470982ae1c2468982c715b932661c786ed096611b464c4e838092399a0ebc1d703c539ce2878e7295fb)))) (q (q (ReplayFast.packedGroup 6 0x1fb43e6882102e6055c24a8b05069e1d7c44586ed19f219fc33e84ab07b51b3624a813d19c912ae255874e8cc7147c29085230a36145455843ff86520cb42718bce879f309c60e823117ad0e6e26e86cc859b1e9c3dc414f887202fc1e7408794fe36945864083905a020c1ff8403073603d457e8017004a007c3da8087029e1f0c3dc80770f5a03bc3dd80d9052a2b220a7c2e915fa020c1cd83ff0f6a1ef432a84f3199a127407a8017003e021c41684030652148401480250a2a1e9c3d680ef0cc60b0c3ff81cd029e03645628ac315a22b2c56b82cd08ae20023dec155010603d400b801f0f6a021c41683ff08060e6c32a84f315fa0ba4290844f0052146c5e382c316761f1c3e187b90f7e1ef403b82b10f5a26a43dd47c79ad236043f747b58736195427984a3199a020c07a87b515fa1ede28f85210a46146c28a8a9d107d0ffe1cd8655010603d457e851f0a42148c195851b0a2a1a1c1ff84a3098220d43dac4a30652005c19585811e660e221ffcafd010603d41cd882d10161f1c00b8025003e021c40e83ff00ea1eb407787fd01b20c3456747ad99fe26aa3d5c28701dd1e9e03a8820873720b457e808307361e9c3e388030fbe26c440547a7905a2bf40418403100e1f345e68ab50fc50e6e3e7883b08061f9426b87aa81072bf441687a7179a020c3e787b510761f941cd87ab956a20221cdc3fb0802208c4d688408107201c57e839b010620e21cdc02905d21484161801702921eb428f8523004a146c28a801f0f7e1f143db82b102862a743e48cff043207843dd8baf175a09645d440838052005c0a487ad15421eac01482e90a420b0c00b80250a36145400f80830562078c3e881cd07351eb632a8329093a118425d86868f5720b457e8bcd156a100451247a78f4e320c3d680170052009400f81a10fcd1e9e3e68c83180e1e9c4d887aa980f06846034c838f9a2bf441c831702ee2bf428f85210a46146c28a849519f2222c5e68a9d0ebe289427c46d18da2356a603c0170052009400f8d74979b20e459dc4d70fc52bf657e80170052009400f81a31ae92bf64168afd17992c2e26e84ec95fb1f340d284ef15fa063c25084ef16752bf60128029031e0ba40c08177089e2c2c57e84d10f6613b60ab84ec979b063c174882909c21284277844f005200940c08afd1677195435a4b21834a1eca41aca9d10692c2e3358842944b20fc4dbc82d07f60fc43c18820936b10ec3c1474b8652005c014849d09c61d2a40fc9af191e207a4d9c3f519b926be2508b20935b10fc3c149ab888e00124d3c329002e00a40a48a7e8e3b05cc38e8ce48ba705cc69d8d5a89831314260848a8ba3161c29985a5144a3872283c5d10a0e174a4d2c4d71569268e09080c88b6316d42d849a199661d9231dc54b0c75267e4e6868d13a1267673386669337050456d49998b6e18ba4cbcdc50399265657581ed179525860748d868e73056464146db87f234da1d6c739075919ee1838e1c88db0d3c2e380d71b2626ba1eec4dd02e613ac1c783f907ba26bc36d846d0da619ec3a9494382e63c7c6624905892e2c2a461c0ad19e50dbe06b83ff069e055c1b78b288333055c06a88c303311fde0b980d50fed1b8e00a8ec10dc5064e0b98d51056a064a464c1590ef1230e4468d9690e30c5c15b47fb944a07023fcc0331dc91fde14c80ad1d091fd62be8ede8e97052423046b5803e00a40b18ccc8a1719544478d710d0d134e03c8cf682d705ac26989b31192267c7a4899a82d705ac32a8d2f134d134e250816b0caa134c44786870cda02a43fd87f91e3617b4333853f1619134e0b584d3132a258436181a3133e23244cd8943134e074c18c850a8c7b30045c6826f1831134e3a5816b0c7a134c4ca463d89e638fc6a28e7e8a170ac47278b3b05bd134e35a816b12c21b0c31e84d31332267448289a289a71b0c31e86550d0e19b426684bb111e13cc43887f70fea269446189970bb6142c37b8cdf0a0a152c32189a11cf6134a438c6c30c7a21c24d4c1d3180d21c64cf890513351ad60b584f312c21b0c4ca899b0d6a131433682bd10e2198c73f899f134e24160e98f4490e305ac44787f902d61b0c35a866d057a19bc4cd89950caa258471f874b0cce156c54e8541133e269c0e9830d17991d2e24e80a88d6b1ad40b544d382821d2c269416b9e8e21c44b089b713522414464899f133601e424b8159027a05ac35d888b120a35740d1894290e33d1c6478f510152344c0d281a3136a26b44d589051192267c7a188709ea32cac26f80a88aff05cc248857e9e8f267c46489b7136612547a3894313360c747a8817312093d466d1813d12093ce618e865102b219ac1588f389e8f26cc7a389b71192267c4b081591ea63d4438a4f538ef226527a8c2db120a266c7a7c4950d1d3d3624a8f4b82b2338a7a3c9b712c21a347a34f499bd624127a3c1a1133e232443889b502b21254039816d149e24143b184d7160a1dd47a3442189c610827a3c9a90806324c4d64d6d82b21de459d8d6c9e8b0ac4603c30d180d2ede3288bb69e87056439d89429e83103c6854f3f80e633f2643cc87118d33d626b8cf49e7b0fc43184f3982ee3ce279dc1731b45329e2348ca689b3050426c4cdd89aa13e22e5c5cb19b93ce63848ca69e6f14ec31185bc99af01541b4807d1b72) (q (ReplayFast.packedGroup 6 0x1c40408a8d00f6189c1ae803b07c6046c223407b948a01c40408a8d06ba00c40f985370dba330454887e714ee15843f683430c022a3a038ca45006207cc29b86e50d421f740db87d114ba01c452a8251020601f402b8a771aca2a44305834280e329140f980310a6e1b9435087d114ba00ec08b8071151a01ec05983430c4e36da1a1ca450fee2a42059c5f91b6e1f5a03dc7dd043601ea038c1f3006214dc37286a10fa2297437387570dba3304297860715221eac53b80570aaa1d7403e82990add00ee52287df00762a3403880818fba06dc3e9834304a101c6522803b151a14bc53e87df006207cc29b86e70eae1b9435087d114ba01c40408a550206046c43340818c3a15bc2aa855314ee1eac548407194fa29140f980310a6e1b9435087d114ba00ec3ef847f08ee10f421883890f7200c453e81f30a6e1b9435086a90fba086c0db844d14aa09440818da100fa02044518a5f000e04fc059403b94fa1f7c3ee81b700e2110c54884c3087a10ec126803103e614dc36e8cc108862a443f38a770dca1a843e88a5d00ca06c43ef844f08a6026c01580470075130e53e803103e614dc36e8cc10fce29dc2b087dd036e1fb4127444383e600c429b86e50d421f4452e87df0c4e0b8453b805700fa03d40818a550f9a00ee01d8a5e80f70e7c1dd85a3151100ee01881f30a6e1b94204807b06ea2a2401d83f78cc22a4a03dc1f3006214dc37286a10fa22974221897d0c2e2a3a038ca7d0fbe0d7403d805500ae01c452e8a770fde0b84548407b86ba29f43ef803103e614dc373869b0dca1a8436e8cc10fba086c03d80f5020603f403a8a5514ba130c544853908862a3c30b87f71522156c1f187ab14ee189c1fb839f1c26169c0ec858504ae17d23fbc03103e614dc36f87010fba086c3fb4443806207cc29b86df0e021f7410d86290782110c1f18a910c161fde31b8a8680f729f43ef803103e614dc37286a100f61fbc548855b0c4e1fb453e87df0fba06dc5478251089a185c09087cd1146215409f8a5e8fe31f7410d87ab14ba2a1c13382a28fdf00c40f985370dbe1c0436e8cc10fba086c3f38a770ac21fb45478601054e095c1358c9d14b91fb629d86290b051f9e1328eb28fbf12dc23b84fe868711341ae836915120ee41a145378fba086c63e85370a5e2a4c3ef8a8c8fcb156c3ec47d3889a1f4a3efc451089a1bea3eeca7d150608c40b547d988a2113c29d8d6a8faf182c54847d386ba0da41b58a891d462a2a3e8c05501fa01f2261c44d0096314c652835d1516042404043458986113425b8d4306891f3e01f844f08a6026c75443f788860fdc54547cd889a114c0c6441b81fe0e8c20d422f843e2dba115c22b045e2d341168b54845f090c1178c1884572d7c610822b18791f265848f110e991d1e2058a188b1710443fb40eb814603aa100c1c109f23192049c58b04e2024c7188cad0401106e3df836516061d1c20d47c798be2d623e2c7c51892183c62547c58bfa180c623429f82f6359a06dce9f01aa036a0a5c29f02950cd61b483348f57026c08b83e300ca1eaa13bc489178d037613b80dc8f8700e44bd47c181363bea2d1c03d0b4504b629a812c89ab13547a04459892211623dfc53117d51ef61198b448e7b14e439e40978446025a1e1c24707851eee2c68f368f73045c6f2445b8922116a01dc5350075090602182408f6b135c77c45f38be6020a1cec0431ccd0296052839c8b3b02942ce479589c61e523d7cc0501051ea60418cda8e53125c39444e989d232623d3c0bf1d5d1e8e24a8ce48673138c19c479f89be1e7a39ec03d066d0ad615a818a8da310cc37446b789ae1b42309c03f1aa917ae11e825502d5171e01f809f023e030a1d4c52d07561adc30983a90b59168e29c85eb03811576025830b078e37446af42e1850e0b8227cc53318f9025e12e80971c810d062718340894f14cc70e446d8a62168c19b43dd850a38920bbc9fd03a6263a09cc30105620c3c0bb815d056e3cec2538ca6801b04e400643db966e2cd41188b32829702ac0864083810613e43f640838296020c36188428297020c1ed814a859b0b343d443db8a4200a415f8cba82970f6c250882d034a13fc4d383f102961f7445187c502e6055c1ee89af191e20bc236881a87bb1f741ee882482971f8c1ed8b2102e6005c1ed8029134e052c25084ff07e2007c27c8025034a03b4416855d1052350405686c7030e1f322aec82d01ae05cc33c83db0a3e146c4d78c8f0be2171c3e1848f0aba1efa2e3c0d7092204fc39e8b830b8e207a366c31d0ca21e8c6ae44f983460f6e41c83db09f1198e3b18a4f0d9913e627c88290f9a20b43d9840309aa34443b18a4f101e201c7a787e28107020c40c44f987b61ecc3e68663105a1d2c3d3880f092a100c27b8bcd09f21d8c527875f09d2005c0148025003e05643d787d30fb2112c1a786c30e9e19443f247af892a279c09f88328cc71254416840309ee1ebc5e684f90ec6293c33189fd02b2338c3f847ad89ee069a3d3c4f70106147c29085230a3614543d383db01061ebc40887ad0fad1ebe21987828f5b1ebc3e084d70eea1d8c52780750e9634d440943db81060f6c40c47a7953a205233ec56b19dd12ae2718e1087b71b0c29085230a2a13dc28f851b153a068441f882d09d226b43f18843136e) (ReplayFast.packedGroup 6 0x2292071c1990cda19c426684c90cd212ec26b80e30296020c086816902aa11bc0ab819f0fd625544a686f719a205d44d286c719da0fc41fd89530dea25420b4c19901c604342fc8c9b0296020c3388a0507be0fc41fd83f507c104360a58495027a19c40b48c9b140a282c200810c82d319c4266815502ae067c4ae894d09da26920a5c4cd029605540ac8157033e252a0a5cc9b02d217842f78671099a132450589bf0296067c4a680d5111234a450084130cc62c120b4c671099a132464d814b033e25340b981910daa293c7a789f08297125409e848707d20fc408640e38ce2038c0aa81690296326c40b416982aa19c464d88188297033c0b483e30bc2055426b866d0ce2179c20689a5029635a44bb440d82aa11f4338840d1936222420c8a0a881b033c33884bb0b72104c2068c9b1402280c19d8f1482d305543368671010605a41ef84ed08e212bc50288a1105612ca257c15507be13b41f8808307f60fd464d83e088e316e445443e18cda19c440b8a0b1402280c3fa86f687bf125409e810d95a62c12071c0cf0b8a19c408680e30c022c144d2875f140a222444586ed07c20f7c23884af032206844a646018106043433684c909760fc427686010f62228445486f707f60fd444a86f51139180627683f10106033c33686710b72180440b8a050dee0fec1fa8a010fea280a300c0cf09da16e41f880830cda37ac4fb880d07f60fd437b89f30fea27d2259c6f709ae3344363817507e2139c33481a1193611bc0ab84b312aa0e3c1fd89530fea25422dcc4d70ce2282c66881750d8e222c0d08e9912b913b63388401140a37ac4fb40e3821a1a0c33885e107ca13040a584ed1bd6326c0ab85b901c6252a2dcc8a90826128c44a44ed9416104c2518a008297033c58289a50ebe222444580e31a422532086c0cf0d0619b433884bb02d217bc2f083e307ca13042768b05134a1da440c8817137e282c35985e70532052c086816b014e02b42dc8a0289db105420c84a3143d05a62e2866d099212ec041816907e21054201840f083228d450b882b144e131637a86f682d3125409e8671160a26943af8763140a1bb452783e108e205a20ccc9130332252427684c48b7316e468444c5911e21f44ea84cd11a2068c4f584d7099213140cf84870c021866685896e8c030fc420183e913c513160d189eb09ae1a0c262819d11a227540ac8d8112de276c68584a308061802276c199034225220ccc9130ce2276426484ed13b606644688157092e275418781a513d61adc20983fb13da278c6bd85e1090a1a2a0ccc8d102ae21f427689db122606644f584d71b01066627689db11a221f40cc858b86de278a0ccc8d110fa13b44ed867113b2244c0ba868513da162c4ef8df108f635cc4dd83130331162e34289ed10fa244c33889d90b1626ec306c6551ae5162e189858a89db19c44ec891302ea19a425d860d191e127c68789df09fe21f446884dd09da376a306c67113b2183418789d48c1b244c4f58805100e19c44ec88d11c9e055c24a8f3b0afe1b5444586b7026e2794527875f07e2079424d816d13be01b44d985790db2278a300cd0113c515be26b877488e7086c2d3432980b215541318472805300a400b832902923842285c77d0e9a235c194853f1d82142a2b5c8d5141625dc5008a05027a055c03c856b0e51153665e854b1c0d14de126822702d51426127822902d5130e6478a0288ef2c1c0f88c3a88a7302461a81e703de07b45f68c591de62c4a178c7a505e1113e1408e60888f259c18e8932888709ac153443d8c5623fa21ac24702d510c630085870756169a1c5c1b308a2113c1c543f794da07d4553438b8b26339a1c4c05903563304348850916790d0e2b182831dde3662175c1e714d90b0e39385cc83d7097c71741b780860212040c1191ce101ee21a81248077131426382fd1506114422982c315022a1c17581b700f6291401d8a65009229f47748a8d010207e43e98974836f114c01d8a65089a3aec52a8a8308a2114c1618a81150e0bac52f8183058e243a040c44d08fe11dc1c4838b0776153203dca83010200ec532844d073a01ec65e8a9314be2fa4544415180863bd2040c03b14ca0b1c1648a5f1e222a4a03dc04302a100ee01d808114bd00ee01d81eb14ba00e403d8a8d0fba06dc53e824d03ea00fc08e85370dba33041348e5714ed09a62aa8b3c83d700e403d8a8d00761f740db81eb14fa07d429b86e70eae093401f87cf1a6606c41ae8a770c3a02ca0f5c113049902ce29781eb0aaa15ba03dc08100f6297a040c081007501ee03d803b016601c454540b380f600ec2268e0b15121f740db8a7d049a02cc52e81011146115c1fb40b3807600fc738807b80f606dc12687dc810311342298ea080f7047401d407186fe023201dca7d148a00c43ee821b03e614dc36f870100762a2c0848071152218341538269150d01c6522803b1516042401881f30a6e1b7c38087dd043601c4546861f055901c6522803b1516042401881f30a6e1b94350844d0ab601c43ec81b1002a29dc02b807d06ba0d946298a8880e3291401d8a8b021200c40f985370dbe1c043ee821b151e1864156403b948a00c40f985370dbe1c043ee81b700e20204546807b0ab600ec52e80fd016629dc0d887f10fb20942059c7dd0436098c151403b948a))) (q (ReplayFast.packedGroup 6 0x3c1c3b18a4f0f9227e23d3ca39092a0cec51484dd0f4e0ba44ac89f902e61f343d589e4888b396c22247a7924e281c3d38a388d5f3d2c6c488c8882f105c50c433b8d5e0cec6478a188d5f1abc1c2833a8d5f0cec0d1895911ce0cec0d288a3082f0dbc518433b873e0cec51c411182ae01d420b81110d5a1abc4458a4f1ab6241409e89d28f4b1e944e5416982d2196a19dc33b124d1f4e4fc8d3f12b10cee19d87a78f4e27923e7c5b70dd11e9e4fc8deb11cd06566bc81948df316bc37c44b7829e32f43d3441d8ca21d121f7c3ef010504ee21987f4801b04ec006433b867628a21ccc3bb04a90cee3e6868d1476281c4fc892711ce279426b8159106620c47a786bb149e222c3b18d5d160a25641f884f5034205ec4518d810806286451884a30b0210747468ec7192a0f941cc833b096e0674526848a830b02ac0c247cd947a1b0c50347c99e9e27923d7c4d71a3d1eae328831d0e120ada3d2c41701aa3b243cec88d1a411cce12a824d19d239d233ec49700f219f2233cddd0f92399c233472989c2330a38fca7f077632d20a8cd7702a2049237bc4f5057e0aec76c863f1e450b5e5c282d716fd1bd615f82d08ddb012477446e38bca374a30fc61f0dc608c41198b728dc7307c620461f97f22f9c11b8b488c032e7c16a8be6879f0f3c30f82250c01187e30f8bf08d7f2dec1678b6484d3098c1d082688d6b003c00c80ca8d53015c2aa8dba8d232c1c1128afe8a5714ac1944683985a09ac5c5466f8066335a336c13302c513fe19684fe8cd31f9c5ff46638ace0a2a30fc3cf043e2f82300cc27043a30e21f3c32b065a0f9c041422d82d608a61148601045a087c11c8bda845b2f941168bd08c0308a46d4823f1ca50886110816a8beb0cac1968083085e17b61f385e794d617942ce83e88bb32d9c5ab82311681174e2b3862e8b7306cc2b38b108ad718bc2ad863289ff0cac27f80828acf179404185d8880f05cc0ab879d030d08be20386b6845708ac5c481f9158d08ae0f781ed15a9088611585670ad60884117456b8ace30ac11b8b508acf08e411d8223169d153601080130195142e1318bfe89ff10bc1f44139827a04e2276c9b9120e04fc46544e9807e0aca262c58d0c461c7a0cdc19b0301130e0108013018512ce0208148895f17946c74487821203f45c7447d840605aa238c57f127d11be0ab84950d6d11a603a8938888f1a344fe443785ee36bc17e43df87be25ba206c65500521a1a202c98f1e16264a1f9c937088e258a1f0c4e3093a1d3215ac2b51ab90f7e4808977131a25c46f588be868f0d1c23243cb827e1afc5934385894237c21b6c4a30caa341a19ec531006e0cca077c0a301dd0c3629781f718f90b7e24e848a857b128c1c24299810617d46e385f08333088c07e825d012e231415341918cda19bc2f68dca82d319b433786f71b95052e6aa800f1b91043e0078d3081c704f479f40db9e22153206cc0111a5500a601488b10ce224640cc866d057a24540ac82b101b20534493814117720c3c18688f7121624040d181a119fe24ac42b8d61125903664478671123224543f087e30cda127448080db11ee036449686f70c9a337a06dc2b102b20c3c69f86d5149e1c4c61882e305be07b4234816c81b31f843f1888f120219b40d181a11256215c24a841900e63d2c15084d50d8224843588795021e179c2f6892501b2242a047cdeb129500a64478199005219c446a83010cda0af44698dbd117e023c45c80db061a23342f181a111d621341508c2e81b723541808dbd189d023e1878c4e80531a0c0cc8671027a038c0148a0901b626fc6b9808f0ce228140d1894d097612840d284ff11120fc44a184c30ad5036e014867101c628240d1894d0332055c09e81a513e2222418c85d31e76280c24b8c8f140100a6071802901b60664180866d0ce2052c4e682bd13f60ac41868c4e829720dc41c817506021a0c2e2866d0cd235cc2f68a33029628ac3ca8168829705d426e84e90d8e3342014c14b196a12640ba81990cda19a425d80290a1619340d181a5067a0a640c884370dee209c3f58b0b0f610cf621285e7083e1b8a0c8c19903460cf41ea8190867b04f44ae813913f90a6609e8955027227da0c8c14b033206940d184bb0932142c32680290cda064414c85ed003a06c401181b31d110a6609e8947027226f20c8c1a5034632d4180813d04ae32e40c888610272220a0c8c0d905322e320a5c1a50332036c0a584fd02ea0c0409e8683034606444ac813913f106460d184f3092233ac2b386cb0c861ccc52788d70d1e1ad440685690af227cc72e836c82970534180813d1781036e0cc80e309760fc406d81911a4a04f451f840502960f7c4ad419181b6038c0cc866d032228fc41c88371466179c1e5833d02960f844ad433d8976105c19e8a1c87c304f41efc13913f50f2e0ba8199060205a651c849119d61b2c527868f13f5036e1f880e3033204f42f185e102d228cc4e381a3034a32d44aa80f101b605341898b8082d30fc407184bb02d20fcc69287af0cda132425d883714561bdc2d986330a7e0f2a0b4c3f10f5e178c2ed80e30cda19bc3388191106e28740b486f70aee0fe44528e970b6215142a3816b1bda0e1c08e822683230fc425d8d2482d31ebc33684c9097620dc51584c51439052e0d1810d8342) (q (ReplayFast.packedGroup 6 0x1b7431788fe901f31d411a8bf68dbb203c36e89a28b2f156412b8e310b2e2fea161c67f0585208e0d9838d1de120760b5881d18ea1f9c13286f10e4e141c33f8bfa903b08d45fb87f78b0e1fda36ec0570f4a086c40e8bdd187e00c410086dd198238a4410c27b1869207610d88210c2e2072410cc7517ea1f9c01883070401207610d881d17ee207e3f382651961207610d803104021b7436f8cc10e021f9c40dcc5d10330984152480f901e206461e8c3f0bfa23fa40cc815101e23fa408c81117952026284886b1012300430b8c10902b185c3058c74901f203c4d14813971a08d45cd4811980208d4608480f8bf2086c404880f0199110e01882010dce1a6c22180fd186e30f461f85391c75110e5ca8b8d173a2e6c29c8e32819b30045e58c1118262e1c25380cd0885203e10d85f90f4a295c12b880f17ba2fd45f78bf70b0e14c4664480f84ae00c440782010dbe1c0440880fd054d204661e85d1187d203e5ca8b8d173a2e4c406c1c1019a18da093cc3d024e30fa405cde10a11202610d850910d630045e58c111826129c36f87010c6e3022400c05f10011fe63fc8ecb0bf5201e39687f883d714bc2aa80b30eda1dbc66086df03b2000463e400383d6000c63e4803806614b43e88db90c0d0df6799808906fa075a400c03f023e39223fec3a30b451fde3f38eb9072d110e07e84428bf717ec71643718cbe0dc23fac3d912451fc6057891e8fdf213c457807511f51fb632f8bba8fd71c0c15447e18bc612223efc03f1ce111a623488b500ee22ca234c07308d11f7603c88908f57212403b88d886df213c45788fd06de23ea224c65508921eaa3edc5291e551a6605586988a3b144c28e47d98b3619da0a4c5a116dd04be0a4812f1cf11f5e1198ba28e7700fc798471b8e361cec0e3418d8186027c04e82fc826304c40c647d3826e04fc68b800485b3190c16c47c992e604923dfc119051d1e7e5838c3906ca30da371cb0701ee2e3236dc1d91d721732309c07500ee230206cc49909be373406280d90f3d0e5e2ac8e34817302e41cb448181d21b8a20dc03308350cd6296833484ef120413b44db86561b6a033c28500cd0c36018830c867b0eac19e41138226184a22cc4db08b11ef601987be8f4f14bc3de47a5809632922eac5db0baa178404185248693143c1a443a984760ea212ac00f03b9093e26f849904aa093c04f872e810f2be4043439788720e5a36dc5150a421b6a2f4c32b065a0fba0c8c1910bd11ca632a87a50c961ca21a3cd17068d1ca632a80291b05179e2f3875b0e511e9624e864d0af6199a3cecddd0399172e10185ca8f170a0c2fb4787827a230a077cefd02f1019e03383e501dd1d264e189f503a626123a3c3e901051cee57c878a8e6f195c32985b08db7159c1968d9b01051b5e0a7816a8d8b059403989708d3b0ec406444cb88aa132a33ec143027e233a32dc41f1a35179e0738ca089d705ec57740f38ca213ac6ae815d01e5172e7568e6289f7138420f8d0889db136c59386c508b1137610a80110395132e0a184ec899332542dd449f971a1e1c60c44898d161a242448f0887f334bc2448d2c875b24d4432896b12da0fe41d64417849e1bb4129440b849e3a0c129422d849e08b21a9c61518710cee7028508858b292c3444267953e122a107c0e9192907160f38bf0822319f403c869d0e6d03c62178e64800b001449340a98992132c577400591ce1e9c0d1800480d70d4c2fb40058f9202a410d87a7034a0014088833b01e210ac035849f16560d4425c8dd707d2082472c88bb0fb501ae08887a708560cec51488a3015a1f241748847011a105c6a58a1908162c5c0358aed164614e401e82c519520712078ceb1034a28a404180f1041e2cac21d84bb1bae1094655820b0cb618bc2b585f6841f06944518a29108e1b0c51e820f14621b6c2e582951275083e4a286db138903c607888a3015a083c21d8a3107f22dd45ad8b3104ce035c4a244258b6a15f4319420f81e2228c0568847011a2af455c8ab704ce272a054c33b14521e9c0d281110f920324054842b114602b41078847011a105e3a38abe841f10ac595874906a2179c6eb40a981520cec3d381a50192001408887c91452228c05684dd093e2cac21d8dd71b9e0044786820f0fb612141a98d2f0bee18c472f862e800b0cec51487d7114602b408887c90f4e35fc20b842b0bca1d2469284bb097a211c0468aef000a03242058abd158219fc50d44178fae228c19d87c90f4e105c25d84bd09f62bbc06480a9067628a40568a3107f210945ad441782221e9c3eb88a31656105c4ac44dd9146211c0468ab9084b0a6c4c44411801e3c82088c7a7034604421d6c0ad09ba0e3c6a083ac8223239c51d833b14521f5c45180ad08221e7419d8a290fae228c2088111015a1f243d389591432055c39d8a31084a3a4474a86d68f3b25644e580d50f3a39da36bc33b145216fc06480a90fa62de2088c33b14521f5c45180ad0816044403a87a512ae272406a86d71a4104463eb88a300ea0cec51480ad0f9228ec4ac86db14621f644c482a102211f662f78c888f4b1e944ac47d7834a1e9a3e9c5a114751b5e36b86b102151f3618088708f931e9c0d188e7140e0cec51484dd0fa61b4c1848cd113c91eae7048a848f4f249c473833b145228e43d381a11146) (ReplayFast.packedGroup 6 0x302c19b862f181a06361d1891e824f17ac01c88151bc607d401f805f1c8a18ac6388b9907ee2aa463780b718d20f6448f892307460fb41f58c9f18c611e425c8d4b1c063472044c089193e227a05bc05f007e047c1be405b8072016c5fb81f31639016e01c805501421584284886b040a20542f5805b022629b45fa8bf115d62e1420d8bef04ee0dc405b411390d607cc5668b1704d604041ec8b130cfe141c17482a88143028457581f917e502860fa81f31631016e01c88150bd6016c0508bf515d62e142c381f901fa09ac5f987a517de14c408940a1814205ac02d8039102a14240f98acd04d62c4c33f8909125e080c244891711ea0c3c4fe41138552063438040a18bd618ac01c80550a12027c03e8121018901f60078e4680b700e402a88150a1217ac08b828110d618ac42a8295121101564ca81f303ce2bda01cc05500fa30f461f8b070bfa00e410d805b014218bc61c8113054d028610d85eb0b8e142202dc5eb007e142408e80c6807301f461e8c3f0bfa2f74299858700aa2c1c2f5836107ce18bc61c8127073e169c3bd8a11038213e461b8039076a0f145d882a70bd600fc61e85fd152a2a5c28481b300b6028461a84cf0cfe00a44974127987a30fc2fe8bdd0bd6049c61d8d8d186e0e8c4c14127987a30fc2fe85330aa60bb461b81270ede06f42fd8c4106ba1522093cc3d187e17f42998759024d0d862f5805500fa2c1c01f8c3d187e17f42c38bdd0a12027c08f80c50a660e7c1dd85a70ff630da089c21b022617aa03ec07d10590c8e01f880a85db0d8c3fe418d8eb2169203ec8150bd60c8c1cf83bb00fa31d45fb880f18ce14cc0e081478f021b9a03ec5eb00aa142403e821b028e171c5754147843617ac28482350b8e2c6a059c539007a0ccc76580b280fb17ac19183bb073e205421e8323102a015447f839f0bd60eec1b088150c5610cc40087d505ba051c0c6807d05da1ddc0e08cc104fa2e521b0cb1b162a1fec03e432380aa14242f5809f06462c7419bc03f023e0312191c5eb0242205402a85090bd6027c191821b018a00b401f804b15d6080436f87010c6e2c4a191c16b018e00fc183caeb046a2c6a174c7270e090b76132826b170d081e2a98559181d06365cd8c6504fa0c1c0e0414795ee0dfc6814001828e0bb40e084f918aa000431b8caf1c51051e605880d181101562f58055028e18bc1038c39187a30fc2ff818d022a0a9e5c685dd0fe906361cf8bdd187a30fc61c85ff0b0e0b7410d85eb031a0a9c6aa814b00963a3461b836512350a9e61e85870a120a042cb8c00831b30f461f8c390bfe2e3407f818c840f051c416418d90261774103414780aa0e7c2f583bb054e2f7461e8c3f186e14cc0a38c3b06d21fe20a3c2a70bd601541d883bf187e0e7c5ee8c3d0b0e17f416e818d171a0eec61b83270a6600c40d481471802156413e8ba50dd61cac28683370c6a191422a86fb1881051e2f581210a1217ac02a83b1077e0a9c1cf8bdd187a30fc2c385fd05ba086c2b0818d05d20eec61b809f0986175c5d883230dca10240a38c410a7a208c5fd86890cfe240a191cebf0dfa0b2c62085ab185d0c86648868912190ba619583ee831b086c61e85fd0b0e2a5454b85090bd6027c08b83b31802165c6488e51099e06340bd8e5885bb14cc70d84a6854f01542f583bf07620eec1cf82e9054e05ac16e880f06422fcc5f786dd17090c8611a881318de1b7463242a78bd60eec1cf821b054e31c45fb8c6706d2168a174c81500aa17ac1df83b107760e7c22182dd05d22e1407e884f087223fa174c16b102617ac09080fd109d0b760b5880f14ea20541f885090bd6027c08b82dd14da2fd41d985871796165c40e83d502950b760b5880f14ea205428485eb013e00c411a8aad155e2aac6328539076630443f3881d0dd60f54395833306c20d9c0a587e70dde1c9413280cf02d617ac04f859717f616141c885c9042e349c174874106460c840ae82dd0ea10ece2278e1f0ba205ec1d94443902a01542f583bb073e086c05f82a718ea2fdc25386df0e02206c60985cf0886213a2e7c86b0a110a9e10d8815054e10f65fa8bef0b0e14c42d3869b0e0a18dc5f642a78436205401882010dce1b7c34d87010c6e316c03ec5331c6501562f58509054e10f40b588030c0a173c61c8bdd187a30fc61d836b006214cc2fd876f0ee61cac35087bd186e012c06380f50d5201f440880550c922e322e7c605101e1f445fa8bf317e2161c294855306d6181c3b68cc10eaa1f9c4088649170a09ac1ec85ce8fa300c411a8c6b18de04241b5852f0c0e1aa43b988110d421f4432488129007268c2f546dd86d2200a2e8c2811d3910f6153821b087a2f7461e8c3f0f8a174221ec815087a0a9e28485eb013e1b74317882f054e209461c8c3d187e17fc418483398d62fd4084803100fa0d741b280b718c90a9e2f5821b054e30e45ee8c3d187e17fc2e842a780ae20541538c7518da2fdc0848031094e1b9420486a10f7a01f4633835d016d0a9e3f382650dd6330436f86ff054e04245f884a718d520be2f586dd0c5e142404f882518722f7461e8c3f180217fc417821b1063032c48f804b074630da417c0311872129c37284090d421ef461b80b706ba21ac5c6805501fe01f2416c62f102a23fa415c10901fa2e5a412c8150bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac12983d481af0dbc478402d807211b41fb800703920c841418416800f068c4d780390bc6179412b85f90a1217ac2448283050a027c064884f120623f447880c50436093c06b88f9005a011c0258007000a0b5c36488ae87ef00e423685e50106177c42b8901053605ac1fb81af116232f403984a7034e12e4021808d036e3c3473881cd02be04ec02f8611024d12e627a8b15163207bc57b828305c209dc726840b033e043c58f84bd1c22386456d44a78c4e1bb477982a687ef142424482830da20fda247c6270b0202341924321997a26bc31385811de61bb465a82a70641122628485eb0506027c6da805488eb106c496446d9202242c14a8856854f0d9c1534463823a02321d4c11d00a90c9e0d98326871330446058b4b0752303a100c2631725002600481e703de2fca004cbcb03ea303a003c2a50e061bfc50884630402001c0048bcb07122e12231ca11196e08040ea8bca889f30341d18c0a8887146478c443d98d23034630852d1e5510c630b862118d5106e30b861d18dd0fde046805486db399c1b643b589460ed402884a31dfe010c1da43ef98aa316c1d58b6687ab09fc57b8e15163100f601e886c878b13d479243b59cce305a1d9c24516b90ec671f805482bf057c0cf43978a660ca21c8c0b717e50c9e2f0832686ff006410a412786fa03e4093437d96da07bc5a54127973207bc5c3403d807a049c07e8b9b171614a411183718b12332212ec25d171609645c3425d84ba142a1b3c10902062daa1b0cb8517220b2c5bf432590562c5c0808acc831b16642b1878a8073063461e8c3f0bfa24b40c68c3d187e161c2fe80390c560c9419eccbd186d0c962a086611d021bb46208bb1064a2d520ccc5590db506360c68198866f196c23c8df0831b063401c862f0c5610e42a088570cc21994740846312263bcc37688b1000a0884161899a8663028c031c0ed00c6333a135cd0d010906a65b88265169506360d480391de6066413580390a820634317843f161222c44908e810cc2199417684651226050400242ed978a2cdc1d58bbe85bb0b746098263173909ae40a826b05da0dd4317892c85db09ac1ae818d0442205417682c30b0222a2193c08302d10b0e40a8253020621ac5b88b6f1696161c13287e70ab21bc41618b6684d700e42a0818d102a2c2474086610cca1194774800f0022391c135832186420c9c427426b88ca094c13583d501da13d40d18441000a067431780d30abd0c9e0f68b4b1822302c1d58852864b0eac01b845708d909ae1358abb16362c7413f8b1515ee161c29883970f0a10c2191cc151816115c5d5432186622c52176cabb16362c7413f8b15067a161c1d585310e590ba658d83ab16290a9e55d8107025109ae0818b7116de1fdc5a5425384d62aec07c8acc8443094c110427f9e3a2aea135c0fd02062cba102c1031639063640a818d0c5624b20d4c62b03332054496418d8dda00e20adc1f903da303a031c06301d9049e56d8b1f162a115c4c4411380ea25fa069cab31546115c53040d196022c7457b8259054a1c0c37f8cb707a61d0a060cacd03f22e6204bc5610cca1fb203ecb011636025c566405b8d06097c12e8b9c807b30a458c8c6f03322e6201cc039007a30f461f85fd00b601f406880c1180237f461d838100e218bc61c8af310aa24a420a840312363a3449140d18112016a060c05b00be34142f5407d80b617ac08e85eb0646016e01e8c3d187e17f45ee80390a1217ac04f8b0703d207dc6008c3b10d630d45c6867f04fe030402d821b00fa0c8470681210c5e1fd461c407d807200f45ee805b0436142458381e9180207dc61d85eb013e01f4061405b81820e7c01e8c3f0a122f7401c8b0703d230040fb8c3b186a19fc4358031187a17f42c385330bd605ac2d380bf0ef6016c58183bb186e0ccc03b888f10b1030601e8b07007a30fc2848bdd007207a460081f7187630d433f886b171a30f42fe85eb018204843178c39125e0f6469c8922818300f42848bdd007207a460081f7187617ac04f807d0189016e5c68c3f0c5e30e407f83d9115634e444f403d807a016c10d85eb0a12022427440b7846a31ba044c11d0bd5016e01c803d0522203c10d88150a1217ac04f830700aa07cc3248b8517f619fc02d808906423834090862f0fea2fc2044c03d0a1200e402a80a10ac2086c2f5809f0186003c0f1405b807a203c284803900aa0c1c0f9821b0c922e145fa85eb013e18e40908bf10836348c5f7403d902a00e42f5816b00b602fc060803d0112395c06980b70c560342069c5eb007220540b5805b017e030401e8e57011218bc068c855052a0a3c48440b782d617ac05f8070811300f40b585eb00b6030405f8e70807b05ac2f5805b017e205401c850900aa0284435803d15d62e1407e88550c5e10cc4288079108900f64358569073e20540d481f316362c745238acd0b0e14cc2d3811304d61ddc3bd877f0d360fc41dd8b130e461d545818705162a19fc39e8327007a141c2e682a90666034c06880d70aae123c34b832502b611d202dc815007214242f5809f00b6049c5fa8089179637f45f98d8d17de0cdc317818d17e1022602d812717ee29b453785eb007e205402f8e450c5602dc5f88de3170a0f64080811d0111049e40a80390a1217ac04f81f503ce049c6078c111b1a) (q (ReplayFast.packedGroup 6 0x10340d083f30bca26344bf83fb130d019e033807f094e21b203fc627160e30e443681050dda2d52033c50900fe199432f886d091e0a1403381a71c4e25940ce826104cd01fe03f8b06800315ec2c0800d000e18bc000808108722c2445f8e810cc2199423286ed000a04fc1768984810300042fc800d0102072420b86ed019502062fc8c3d160e30fc02b8090800318bc2f58121001a020431785eb0f4a16042fc88bf10da044c58d8aeb060e2c746458000810317ac284809f0c5e2c1c5ee807f0872020405d89a2828f20541ce8c3c8257046c16e828f12c9032e0658127858621b2065cb1b163a09fc13285590b0e0a9437f8b130eaa04aa018c235006214cc70e8d190dbe0424380881918ad02460488c34810330f42998c3f0c5e10e408b80cb171a086c33d827c80ff30f45ee85330062015c2f585f9000e02040258047186e2ec461a8091187e189c61c87bd06ca102439886e50d46070c09e807e8123161c33f827b0331020661e8bdd0a6617ac284809f0bf20314061839f0436051c70e405980623452006c00703d20db4036800d1822300430b80590012010c51f89ed11d637a409e8173175602044ae8179096501661b68ef3001a29ec53c836d0bd600fc1c4400d86da07a4003847702ee07bc20d8c6f03de002451f84d7107a010c0d5806d09d20df411d812701ea06844ae8173010223ac62c8b9919fa098402c8091001a1faa093c009008622a4738812689d313a408e88a889d30024021829b052a05ac4e7824501020a220bbc06d000e30f461d860f1bfa010c51f8e17039a27b447581770a2604f467a89cf1762282c63f8db288ef0db4779836d0bd638e401f847703ce29b41c444778bd600fc54a8389823a0dce32f86651e660dcc046436d83d2001c1c48c1118022bdc30b805502b615047408bab0cca198465e867d06d907b623b81ef03da2c621cec5fd187d07a60f484e9073a13a40f480899de60222274c4e918022bdc27c805489d307a41c4839d07123bcc0f4808907110e760918632871307c419d41e989d207a4600850715ee010c1ce8ef3197a073404680850276043c20883230711141e0f48c0109d213e60ad85411d0219843328cbd07ef0c8c1b6c465000907a627481f100860db40f7839d197a3ba4046808518c631cc251810f03d22f0a1b6c1f100860e746208cbd011a021461b84a3021e0db20f8c1f103de07b458c85410cca19847408cbd163e2b6c0f48b1483e32c1c0f88c3b0a820fda274c5eb0a12027c2748c0109b20152274c5eb0a12027c19d84d9807e0314368808c8677015419d8bdc8913010c32a8489133912f625d8792897312f46a4406b89463c4c36c806a8913128c046447b9dae27a21b1c0571e5509ce1b1827287632c041d88b1c87ab1e445c2436b87aa2c72139c36b162909be139826e86c70d8c1b28b1888eb2cbc5c38b99006a2e12236c0350aaa113c55d44638aaa113a139c273170e09b45c5427384f209cc5ff426f972630241378c2286eb2dc45a58271169d0b5e16b8c6b06ea2dba229c553089d00d62aa852f0ada370c01a444f8a5e07dc72a830c87ab2c043c88acc876309c457b42df889a0b7a13ac3b104ea304c1368c2c8763308c62e827118110e9e6a284f30d1611ec73f43a38faa109c780427584f609d45ff4375874a319216bce8b074e0e8c5b441ad981a2bdc07f8b86825b303457b8c0b089e0d94509409980922f2406480c51832086c04d85890d2a2e3201cc4e11919001e04c8007187a04b401c855b05ae02640038c3d125a240430a8c39035a15042c184a306ea30dc3308e8118820db65d881e988ca0f520d6c5090bd62f741418c0103d204840388b06825b30ec307892c8133001c01c80990bc61b0c06c8453187632f471f8c37180224040f88b0700860e741b6808b132e31040878c2f025a2ec204cc5f9000e30f401c82d704ae0ec44808453187618cc2948913197a22c461b809916aa08841d582831242300436881f11a062c1a04cc049038e086c1228c1912622454642865102b21ddc1e98e41035a026433583111e09114e1d880070af60fde33086651d0232f46208465176230dc1eac45700090ec601c82d7000e14242f58bdd050624046008dfd03d230ec583858108c50b5e003803912160b5c48043a9876a109c2fb436f9bfa3caa19dc1e9160d0c863078c3a85d31b8c5aa42d79c7e30040e98914859703fc5c6429d85962ec214bcb0104b22bda115c1af03661422003c40d000e11d414b822b000e00e42ad890105ae1504665892d08620a74214816b0be2166420b4297800e242c4808297125908ae003885712020a8449640d98a12166419d40078072001c06c890105ae08ac1108ec500720b5c12e822b8bf20a1406b86331d2e10e4681822a81af189c37680d685af14242f582830751036620680d884bb1bb4110418d8032004404540d981b2001c01c825d0c663a5c2178439161224840c68ec5044106364808599076606342fb837d02b6143c0e6804305d1097601c890b1202036471f857b0cc219947408cbd08a6119413083230009036600380390bd6240408e83b081af3bcc092402d8442045c12e40078bf200e42e2846d0bca0fdc4d781a3000e00b4319843b011a035c115822101b200144928921122622c426c891c84570a0c1428bc902b6) (ReplayFast.packedGroup 6 0x34615680d10e0632dc0a58c13185a31c412c875c82bf2cdc5b4845716e5052e5248668828f0dd408183b0825f0a9c5838b55020a30e203fcb5500fe2d2a096c9690a9a1bd2093c1270c12188461f41279872182c63640fd933e273a06ec591088901f61e0844880cf019c145827512c9019e29b8007023a14dc003803f001238e401e837305d629e202ac04104d500f600480071c722a541b9402f980230641388c3e805b30e40e28c0c801300246008dfd1875001e19d80551801000e12f82a50e061bfc50883d300050006000803d00ce01f40038147005e00b42a08ccb08521bb41bc822081b319bc5bf4007881a001c01e89fd00ce068423d80bb947e257452187af11d5020661f8c19171a30e41ec80dc80fb019c03e8081005901f6206803d0002263c2f58067023a02843308e47021e11ec1688ed900d32a6404b40678002019c110806900fa02466fa8c890ed501f60008067044217ac048803d00f902466fa814680d3000403385eb00d2077c0ee850f001e0732034c03d0002019c1108069028e17ac03ec8a90502026402f81b680d3158c14181be80b7016c24f4067800201a471f840d00d20004141850900923614170803d080a071c10d8e4d082e32f4208802f073e22a403e812f00cd01a600080690092024473481de812301a40248091000207342878eac80d3051c01e800100d202ea060c941014101a60348a57000101a6284809f028e00f400082810bd201a405dcd85131e02860508bdd160e07dc61d403d800202ec060803d0176000406c86ed1d89019e0338b06807b000405d803d018337d4110403d800202ec2b181df000202ec09380910092399c12b82e1025a18cc2fc8e4d0036017c065841104360e7c1dd807d00ce07343ca8513029a00f415f81f9018231446398bc301fa0b3c43e412f81fa0302096c001017637d412e8127800202ec06ccdf50a1102ee000862b01b2391c0078ee880fb2c1c58d807d0b8602ea06cc62f0bd6048431580010a1221ac2f485eb013e01a60d8865f0cca06ec72381a7001e01a40cf84c70789035e5ee8b07186e1aac61b836918750176192805d160d0336287851106fe0782065c00f1e5d02ee2d485030b59026612982e88123027c1228d9c8113124c117407f83520e8455d87e716e1015e02b8aea80cf30f460c8c3b186e14a42c4880680bb0b2c61c4059985e0a745ee405783822c52006c05d0f2d0006000800d00cd00b621883531879000600080570c66048c02b862b0c66000402c84890059016602b862b0c660004006805900fe2594044859907520232044c221074609ba03fc5eb0a12027c26c405980da08ac00385e50106023478688bf0da2128c1bb87b51b6a08842f582850086399c04281a7021e057c232817112de00140a08cfc80af0004044800100631604046402d8bc617ac06c808107460fe40d34001801a0004016898f005f106c1908c3c805b00c4000800d0bf218cc01780f51d2e10e402b807f12ca02440168c1115ee303c02c83b316122d2c6058369075625e2048c00d000200c42fc802f01ea3a5c319843900ae01fc4b2826101022c2401683b307de1d2203fcc01160e30ec0488555161204b202bc0010c6600bc21c8e9701ea003401885f904ae033415587030ee2015c57b8c0f00b215c458483691815015e12b82ab0e0632dc50880d70eba015c63781d90a0201fc584812718c60a145e4803317321a945b6407f97e60e4470e402f881a003400080310c6621b405d8965005e01fc57b8c0f020603f45a58b871bbe1ee46e48c0b08220da4368897e80ff0964130807f04c20a4c2fc8509019616646ef85f719162fb462c8551089d00be2fc8c3d18022c1c61d85550a5215b43b787590e5604b404c83b316aa00bc19e4099987a30ec2948c010aaa17e41108c190c7a02642c48ddf02960e7c239412d8bd614245ee8b5d0436113a05dc00d000200c443685f904ae02ec066812d18222bdc607810301fa14a45a58b8700920a146aa8bff04360dc2096c25701ae015c07e8127050a2e643ed8b9a824f088402481c7039a086c29382a51e561c046378c290eb2321206bc25716362c642aa85290ada0ca43ab8acd0e0a0a1415282231601033661e8c01160e30ec02b87da8177095c28482850176032c57b80fd170d032e06580fd170a2e645cd823508c5032e58d8aeb16320e5c56640bb987a30045838c3b00ae14a41b74091987a2c1c61d8c370a520da401986a8810304842f5407f9846322c1d9810316cd00c6000800d0c5600c2000c00d000230446008617131e00046088c010c2e2bdc006807f0c4e303408480590b0221b465e81c9096e04b202ccc011822204402c8bca80ff000457b800d0c5e01fc2a08581010210e45848e810cc219941fb4081801a00046008af700fe1bb4093822080ff30446008617102205ac40480cc800300340008067881a1012018c147131d000600680010c4e019c0188cbd0392105c37680d7096e0b5c1428748806301fc03386270af615d42fc822b000e17ac28485990cc20c9c45f81a1022a0f7c27f838d0a4a18d401883f304022592018c0f504ae3754155816b0e060c1c5088cb716061a7c3c7805703b20754280815900622fd463b88330dfa02f40978bc4806300c45f88bf90f7a13b4323407f80ce189c61c8581186a))) (q (ReplayFast.packedGroup 6 0xaea004c04d1151001e00080090a8e35340008007005a00c4004812f0b1a13142ad87070be2039407383e507c606dc65e82bc801300c40168007000200242c684c50ab617c4072803d81d2069a018c02d080a000401f8547007a00c201fc03d005a00260048404807b00b400080070b1a14ec2ad8707099217c2017cbf30382318a016c001007a16dc2da80070c4600b4067802f006222fc0d089010f6a24fc69081730da60c240c4813d12dd00be0008007007a00bc2db85b50c4a188c018898510da25bc068806d10da22fc01ac787120100c60048d4d029500be0168115000200f400386231aee002401682490c4a1634436802f12ca22fc01887df00d6044c14b4031980230641368c34805f001c00086231aee002401e886d0fe616d410d86250bf2095c2b38653015a0c2c45f8061005e0a943818a1100ae0424037843c805f00246008bdd18761e7c0f5402d800200f42da80070c4a188c016824b048e07340218151029600ba016c001007a086c00386250c4617e4004803f049a11d4018802d006a01fc15689650e06098c5088bcb0f4e303a03fc20307bd00c6004847500fe00c201fc0070002188c004803d049209bc1448964807b00040598dfb007900b65aa8b4b005a2db201ec001000e18940b5803f044e29ac02281b30c460024059806d0bf216340708901007a16cc52681030b3a085400c8011031a388406f83390cce31e42fb4103920222fc0d980010c46159c056896f029a36c409e87d7176100f6004816b0b8226142a180b10079038600380010c460024312816b007e089c5358045036602cc2fc858d10da03842d98a4d1e1a05bc73e808d0bbe159c1c68dd909460bea070c00902d617044c28543015e00f201fc0b3023a00fc78680c280c3023468284a300c20e0a059c0011bce00040038623029605ac31280b3044e0344535812510d902ce00380010c46052c0b5862501c20f1c1c3812b00020f1c2d9839f000e188c0a586250bf202cc43681a102062594655826e8207001c00086230296240445f8625008a029c2c68103036629342b380ad000a101c49f4103870e052c08140b3864a06b45ee8c3b0f3e02cc61b412b94d6040e5ec83cf04e625fa070c001000e16342e085130a86188c0a5812d12dd00f6004803d168502b624e864b0ccd0116195832d0e8d00c60228b2e800f223c003402f813221b2003c001005e00c41e18007001200c4202407f81f200d2022cb5502022daa01ec0450c3d00c6017800115ea000401e85b702d6001c31883c1168610cc21c80090bf200bc436808d0132028c0b78257120202ac59f852f006100d60048c0117ba00d461d4071986e08cc5f7404596aa2d2c2958b2e807b001c31885f9007a01c40918007001200040178249043604ac0224071800200f401782490436001c00489850bf221b4038808d06ba01fc056890080ff00245aa8b4b167e2db40d481ea80e30024022815b00e2040c40f8b4a80e32bac57b846d163101160048c0117ba11b461d403d800e00244c286310bf20004017816b007a03d40a3843f120202c403f818d033100f60038009000200bc2c985c1117e150c2a2852702d626142fc886d015e03245a1861f16aa2dc45a58b3f16d20a4c1038f2b006206f4029808d010a1dbc1ae80410f860f6a018cb4b06c62aea016c269165d001e017800715ea0002003c007005a048c000802f000e00c40cf81bf080a38e429d81270cc200f47058d1706f601142c183451c1e0d2201ec92d07c228ec0a683230cfa06ac5de402d800200bc0038031033e06fc20280e100e21014093802d1152041c01e83810cc201040228341177a28ea0dfc001005e00c429d8e74833f027c124803f0332030a018c02f036600042c9862907ce14ec003819f0b6e363401885750a4a29342c0818d0cca198408c81a1051e08641c68641057212cc2328005177a0c8c3f482dd07e6242c26581ab83ce2e8a0cfc031000200bc00381990b0206320ccc7bf02dd00c6018800681c32d545a581e7167d001e0708007080905de5368a9504662962070c007000200bc2fc86290aea038410d824901a221b40d083df0b9625941f981771916066460440e1805e001c000862907ce06cc2c985750a761494526838b02d6067c0a385c114a604940d080a302de208c6ab80e10cc219943d4866d0c81067e0b5802f000218a41f38575071614ec2c981b3033e21b40688213071a37640fe84f5034d067e31485f90192034403f884f016221a20ccc81f04c231720bbcc01104230fa068c0d102ee30e41b38b1682ef04140838b06828f32ac08a828e81a32d541b38aba80cf05dc0cc402f80ce0004017804319a900be447802f01a204be0a5840481a300bc00080670a8e101474086610cca32f4232819f0009024e097812711510136456868d114900be00080671aee17e401780f51bce086c02680d10296300460c8c3f160e024c5aa404d8002019c6f385b70b022c2466a804d0cc21994232828b04ea00140cf8964805f00040338d770356052c436828b12ca051c01741ab8002019c6bb85470c5204bc4368e810cc2199465e84651146067e0f88322833b010c2a381af0396388439b899c829707b40a58c00833330fc3018c3a82ef182c30e8c7081a3052c068807e829707b40a5415b840a2dc20a5c15b15ed) (q (ReplayFast.packedGroup 6 0x15e387873880a701cc3f7404d82e60ad201fc4250ba500f62c589da806734f433f8196806328dc4f189f7063a3ad2017c101020e2ada003c1051659000e30989808003001c0188e3d0002001c018828100ca04640db8d850a6d000600380311c7a00c40038033022a00046bb8281007a17e417080651d56391c28785170a32159431880a1078221b42e0821b12de22fc017830b0c9e01bc33380030946044a019c007006200041408537007a0b840328eab1c8e379c1da86310b6e046c019403d800200fc01e8d77000e00c41708065111e391c0508404807f001c71e8030807b00c400382810a6e00042a38e81007a0b84032888f1d56391c0498de719aa32f428b85191ce6019c3e080131dd60ebc1de84ab14760bdc06d80d3154a19dc0cd84ce807b001c01882e10236068408a812707ce38f401880070362000414085370a8e064405d400396322bac5838b01163a14b4001402f800200c400382810a6e0a1c31883c1013611540338257043600f424d87b9018a1cbc0178013008e375c38182bb054a016201ec3c1006700f42204031800e00c40198940806b143c01f4031809a00d40038001006200cc029809900ba32ac314805b00ae2592029c86d10ee016c0598a57014100d602685e9006600c40038001006a0244344805b00e22594033805710e900d607e803500110136019807e806b0264655805a806700cc0038031009a01a4029863107e2000402f85e9033a01ac036859f03c6143c28b85190aca023468280851dd6334c2518377086614dc02086670b82381c7768203096a13440eb8155006a01ec03e88d11ad227844eb89dd071e244c0ba839a80fb0d8402c80f9167e07d45b6407b90ae21340ff88a710f622043888886806b21b445f896f006a2612035c88f00d3017c7264053800e013402f8033006200040f1850f0a2e14642b2808d010a128c02086671dc616ea026c033009a014c3188031000201a41e0806b04920322035c04d051901a6019804d0062000404c886d01422bd41464057813235dc05040538066000402b80530131015e026888f00620022026c0330062001c0008563009a189402e80070002078c0078cd5014221b2026c00100660134029cd77014200c4000840510da01f402e404d800e0a0c000858d0062026429b854700d60022019c001009a188c31485f9000e095c0188e471c8a014c02e886d00ae35dc01980ca80af01340038001006218a4722805d10da391c007853b00ae05ac0e5817700d1015e02680070362000431185e9006218a4722805d10da391c00785610b6211440348cd50001013600080070ac214ec01881b11c8e391400f804d058a015c02e800880af001c0d880010a761584723801f009a0b147228031001202641e080dd0b750136723801f0ac214ec2c184a3036216343f28e2b149a2eea018c001006235dc026807b00ae32ac02d80810c62047c05089648103015c52b800680af015c018804d00f604843184057800e3914003856103c6014c02680010c52095c03d84ff0bf200c46bb80f50362015c0198a990d6a1be422880968067086c124808105521bfc1e9836b03e600ca02bc04d000e00c427f807b01ea240445f80010b0218a42b082571aee078c02b808b0b5e1ad2045c56103c6000429d81b10a4a11442e08661012e043c3e98a6280af014c007821b0b6e0924743808100ae0a8a03dc007009a000431286230bf200c46bb80a701ea047405081bb1c9a25bc45f89010aba043c09e8db1178603645df404d800200c46bb8007009a32ac03d804d00ff38fc003407b80b6259452b80c0809b103402640718362158429d85790b05013600080311aee001c02684050b7e02f41e083c7076e01c403d80a100be38840dd8383011501ee3b28593051901c62c685630be216f403083e8809b00040188d77000e02fc12484051ce6078c02f80a1009a0a3201fc5170b8100c6018800700e20e9c01f80310002001c038807b0c6210e403f8de70a6e164c06685c080ff00fc0188001000e01c403d8631087210fc10d80ad016603d44a081dd0142003c02981a107e6357c06b8c5900fe3152056c2551db901ee2b086290f9101c6068816b007e00c4003800100f618c421c8de70a6e2d0c2c985c10a8a048c03880a1015a2614058890081a300fc0188001000e01ec318828d15ea080c09180a107bd01ee3148e45024900fe018800700f60e9c03d8031007e001a059c593048e151c26e403f83be295c4a081dd0a1e019c00781a1039a00fc4fe407b8062223c01880070002101414683c3034201ec287853b03c6017c050407b880a02cc03d8067017724b423d80bb13f901ee2b085831c8a01ea059c5bf1cde39cc0f1800f0036017c76e8cd503b614ec050403f824a02841f88991131623fc49e88bd063a11ba018c0070002158c01886251c860492018c0071bea14dc2b18001007e00c464a84230482049201fc001007e14da056cb55165e2aec36e8b7080ff31745c986dd162501c60388b6880df319c5f78c6308a62c5202bc7030dfe28441e980330382319c5ca8791184900ce5fb83d517a500be5088b0300ae00bc1868bef00660cd2035c563036217bc14c406188f21214704404d8b1a0d2c05f87ba8087130c0c0403f8b1a151c2dd4007881a001a018c58d035e151c14c402d8266) (ReplayFast.packedGroup 6 0x16ac65d401d8406375c20580db1d4a02fc08a8e4a8013103401f8009129a28344f88d5d0daa293c4ec8f4f11a9002603b8009003a27bc477813913fd00760138ea709ae0c5c335801d1ab6022436983090e2e023c17c86cd11a2276c2e280ad08dd009e76b809302723b5200ec9df0f9a2382004c40d003a009c0b9800909ae13dc0148a0d00da16dc3688a0100de1dd420a84af0ebe00cc502402980e2007601b803f0052007427b806d005216dc3688027001203d401b805d018a0284477405d91a227bc4ed849502ae0c5c0484029804e002420684d71dae3b543e680ba8013009c004805d1112213443e8139110500763a580290caa353c00e405d89ee01b42db803709c610e405f814f00d6017405c83ff097a0f4419f84bf072a15ac24e8cbd04a206cc2dc8505149a013c320400989ee009c04a840d0011025604a8a0b0d1a10345064095881a135c27b8ed71daa0c043e689a5056e290c200841306263b447708afb01f9009e01f84f7129a026c4a4401d911e176c32a879509e6138c04a801d004e3b040b181e506b60b7a04ac88f093a1ca402788988127111c4ff4091882a1ada037ca0d137e06545004037806203d401f87ac806301bc01b86c30062001443e88ad109a3c3c18e888280df00c401f8860806300c400280b3006e1b0c048806f13fe23bc0ae8143091a135c203871d122213b41d28305065e1b5c517406f812200140598031028612347538093060a05ac0378d5d063a194436a85950e263702049cea71aa2064c365831d149e2c9c4694091806e1b0c01f895f006202cc002803f12961944246844b007e139c45c81591e9e244427680910d760fc419789510e9e1604251834d07050246246844b09ce024c5934031806e1b0c002803f016a123476a8ea7012a290c4ff8091080e244427683a50802104c517803115f6288a04ac03f016a1a3404a89fc816b257c346895c816702cc3618036816727bc00288d1007e25246cf89d4816323344698745117d02be4428ce110f1025618e8dad1da902463468ed51c02274201bc40d006e024400289d9141a2354787831d13e101be75388d31222101c276832f074a053c4fa4037881a01dc0028ea7006e050c1808193062e0c3c4ff403789ee01bc468803713dd024e48884ed06be1aea048c03f1299023e4698cd113a901de01f8949011e22e201bc3170cd605d4246844b09ae139c09f88c702ae11bc36986d51b7e0c242b98753149e061c22c809502ce00dc1b280b50d4e2c0c22d8535066501b6000816b060a0c0c4ec403f881a02c403b80af00da12540498091016604f426b86bd149e0c243b180d11a2215bc783816b07e2100c27584811d6219cc50b8a270b6e00fa048c13d092a135c05986bb0d7a293c38783090ec60344688856f1e0e05ac1f880c1019a034c464809081a725fc3e78984819b27043e789c2818327cc3e789f4816704f434786c4812702c403b80af027a12540d084d70f621ecc441868f0d761af4527870f0e1a1d8c68883f10126120445083f507f6227444a813b0946160437485b70b5e21b40b58a4d060a06e416c86668127024c45640b1815e01dc24a81a109ae13dc00480b30d1a02c44fe80fd02b21a3c5278d810ec6287c6888f07080628b41078ed08167125452189ff0832294434740b189ee125434689fd0d5e1012057c077092a068426b8ed710fa275405980ae80db01dc0d084d70162033406980c1018a01b2069c4d709ee002405d868d141605d418080e30809033605880770342135c76b887d13aa02ce30c84150806276c64989e2816301dc24a81a109ae02c409e80b3018203144f881590d1e1af45278d8106121d8c50080d11a223c1c0b583f10f9e280a062c4d702ea37ac18080e312e103064448deb110502ce27b80fd001202ec34680b314160ac44fe40bb941a290c20c89a48167135c3468a0b02ea3344180866b062a0bc2058c077092a068443e80af93de26ec4ea86af12dd0276104843680ef02c405d809d02f613d427b88eb00ee113424e87cb015e13ac10184bb0ce60bdc21b8789016502be06088d080ef02c405d88eb03422134468809d02f600140a180cd015e35f43b486b301a205ac1018437117e008400981791dba033c05380c5021616dc03b86d111b903461828184819b0c243b080af1af902c605d809d034202c401486870d1223ac32c85e101de0afc14f40b1813a068405888ee818302640b540bb881a3b4a059c77d198e006c32681d70cc502c603d8096815f0fc4201848111c902b62c08f3c81430c040ba84d7109a234c17c87190e421b3c2b78c970316237409b81e511c1027646a88d109ee026e180800081330c14000409180e60a5404884d713fe28bc0ac809902763604511409989ae01cc14a809103a63d3468586c107e21bcc0fd85690c6616dc5178827105205a204bc8cd117e213466c88d280db25dc03689f0812721dc43688c9110502467838df7081e37ca029c0f500a5010e04e80428117120c13b40818a46136a03fc497022101f633a8d6280f738f40ee81611a5901c6505868d141901be181800080db13546858a0308062584502406b8b6e02fc21c84b880d3158c3184067887218bc31885750df1019644a807910d9017e5da8c4508ae313202ec4391331016e057885680b301e44648d8902d9)))) (q (q (ReplayFast.packedGroup 6 0x140a081431161019e2cc807c802f005c033409d802e208a04dc0170bcd025e00b8a4c812b005c0b44093802e3b32048c0171d8d023e00b8b248113005c2104083802e1d6a040c017194501f600b85248057005c015407b80f62fcc05b8c3a80f701ec118823f188d01ee5fe823917c501de10f8ae680e318045ee406f863a2452036ce470c5501ae00e85c0808b25742d08952804700742df401f913602ac3f84015802a00740b58805036606d417b800105fe205a00ac01d02d606cc0d780150046007c11340319dae27aa012cde7038e0124110401f834a030a00bc017003e1eda00bc083094237c400f80170106147c28a842d0be601141f385bb0caa34bc08a83dd0441007e00b81a5002e03d400e85f5003e1d2c41c80310fc5007e00e851f0a2a310c2e08220802f007c00e851f0a2a00942de8016804b00745724017802e0094061806a803f020c00f85e501020f9c21581a6803f147c00e8025042a005c06182210a3e0074012821500da005c28a81cb0ffe020c00b851b003e02140f0825b00e2109c314806e80e3007c28d81e1002e02141f38783098a01be3b382cc80db1484291851500da1754447406d804a007436180830c1a084400b80c30a3e14542de822080d708f40b5406387822bca027c23d056608a2001c00310dd009e0138062806f244c01b89ea804f009c42d831b009d018e4428863063221e202bc92b005324c4346892c804f0c74027401d8052069402b801d0012009a02bc0290342018c20688b1122624ac24a891512623ce447b4029805225c402b802900d6103445f896f1362264a035c029003a25da02bc9010053015c014801d081a01ac037806d00e2068c4a440718346257c4d8894a80db01b40378073094213bc0c78ea700e227bc4ea866b1aba0c5c3668d6d1b5a1b542e289bb000a293c389844d09be2ca40b2879913b604dc0e88d130efa0a2c147865d066101c609e813902a6321c4ff406f91de234446987111d4e068c45c406d915a220c42689b110f901ae44488d513b227c4506813d02a61aec4458d5d0346253202bc029003a10340d189191262244c458891511ee3a9c02b82b10ca22b744634063803a246202bc317062223ca014c057005200740134057925600a600e8009081a246442b8913116224547a689310d760c443288056804f0004010ca09060227aa00ec01d034a00a410182f71bae007427784a11a4a068c010806d00c60e1421583e3004e01ba031ced901da01ac031406f8b96398c28785190ac2195c78b406d9db20a3414485631c9a2eec035c01b1aa500a601481a3003900a600e81a5003a1b0c01483f3117e01ac036886d00e2023c03740718d860fcc43684a1004e323c037c93f02ae369c36a8a4f165225fa036c471000901ae4808029803a13bc250807d0d86022403789af011e023403d8005029a01ac09f806d00e6059456c86bb052a222c014406f8112007427784a100fa00843618071004e00140a6806b027e01b4039806f02ca2b645d98ba70d7622ec4458b7d04f200a603b8946804f008426f8029197a009c3a640718112007427784a100fa1b0c64784e115e602340388005029a01ac09f806d00e601bc56c406d827e1244036886102e6339435d888b015e357402740718f2a1e743b380710cc21d3203dc4df196a119c03d824e8113022400e408f935e12843618eb1165626d421d858109be375c37484250c62082c39b8735088617da044c4ef094201f4361809711dd01f60ef8a571cfe143c32b8eed0ccd01ee314876680ef055c0b98d21079603544e1407187720e62037c2a1052a273a036c84d0afe2182035c49100dd00860bf80210139017628982be80b3044c436404f90e60c7c42e401d803a017410182f7055e13ac3398dd702f601f40d080a900b2013c75886c318fe2634520883911d227ec452807302b2194437b89eb0036004c0bc813d02a6388c76e80cf01d21aec3608ad9014e28cc38786b105420b947938a3f03de28742bb8ade80bb013c00e805d00f626344e689fb0636074c60182950219017602786c314810166495804f803a05ec01f804f0406068421b801302f23b7406780e9014e2404458891510ae24940398f4d08061cfa027c01d007e013c4858901116224540ac87790e2a0b6c7a681a110ad013e00e803f0d8624c200ec6c300b2080c17b82af003a24ac520895b13f63a9c0b98c81063a194456e401d80b2080c17b8dd71d62017401b849d009e01b420585430c96197466384c1034e00740dd866280bb139c02c820305ee0abc05486c3126223dc4588913122a3a9c24a831d0ca2000434682e30e1224b438a84a9095a069c078872108ba1a4c4928d1107ae3b3a02cc6c300b201744c68a4112b627345db89fa80bb24ac02cc6c300b201ac1f9896f117e04f402e893e80d70164361806b00e222e44a58947129223246c48f4e80e305cc03b84950112275403889bc811305cc18e86511d6a1d144dd407791a61944058406b92be23bc4ff89ef00d6274202cc6c3120222c46d588f71162125448a8931121601bc18e88c90ca21a3402c87130e8a24b448e87a10962160421f84f10d0101c618f8eb480df245442b893112161abc458406d84062bbc17b817d0b5501ae24a83191d69017624a8f3a80531cbc3994027997a3c4473384610026) (q (ReplayFast.packedGroup 6 0x74025804e815f240401f898c80371eac03987dc8033006400d80459dce0112013c22d0bd6027c05780c317f6033c0bd80b90242322401340b9845a17ac04f80c3015e2e846448028815331345da82cf1865028e2c786768137051438f407d802a192c326810f06b201f2044cc8f19f6107c65a8d46810306bc0d9822c80eb3a3c267406b8066133a034cc890d0e16340404003800601a444b807311bd01a6001861300f22132030c6bf1671010e02181fc80b716642c6822c809b11a45708ae30bfa257201ac84d10fa00d402681a310c1013601a886110ae00fc4524035831e007433c81a70942016c014803510ae37c41828699004618e4026405b831e069c00e89af0046026a01ac18f034e007442b88a1060a00d444a8c8f004618e402d804d8292227201ac15700c221b2011c023006a01a2011c035003a164c011806b00ea013400e808901a6032406c80a30fc1022600e85470bb2068c04480a9000e19fc04c89308113007431280f9003a151c29d81a103461e34003808d01321d9c480406b803a008c0d0805a804701ac01181a5003a016e02d86991241008e0358593006a00740118089009a150c2a28b0d000a187c003814d02be0b541ed40898b260222035c59300d6150c2a38035003a01d430f840d000e000404c82c905aa24ac4588915126223dc6d587a30ca20c746c540b181820072044c089003900d600e8035023a18e201ac01d01c218e46bb8023006a02c400e81a50cc200040f180070ece0c1448040b1803a008c0858d7701c602e40584077879e186c5ec4049809208c403b40b18dea001a055c2d1000d01de03b8ae8805b1994016848a80b71a6402d40a996e22d1c1188b608113151c02640219e5a0072003c089135e007401080f5000e026e31c84a10bd63cd479680d70151001e00e80890346008407a89af0c7201a42c980070b3e01342a18545161a0534002891301560eb414d87c680d301a400e4025804a007202ec0b10166004c02e409384622f52012c02504590246076851318fd02260448e3700410226489803f13d501a60128536804321f40108cff0342069400e8001122627ac4f78949006e23444ea817302ae127424a8651063a35746d186d512de04140c18a4f0e2601a42ec82e713b604740e88e6a804306840d2800101121b0c0108009122502264dd891313de25240b989d5083a25ba01ec8d110fa00f44a4407f893a0d1a034c15909a500ce31f803280cf06cc033406187fa01fa028cec3070e15f404740498d222ba201cc56100d100ce17a87d8805f00bc5348a73047229b2017c02f046208fc54d402f955a08d454a4007800e0124215801d01a2037c1ab80eb07d6166431980610099001e024842b003a034431c8cb501be001423c835706a203ac3cd803907d600cc6ff82d3005e02a4003864310c2215c65f884c807310ac34284c501fd00be0288038800f001c094802f01f62b22024c42b0bca012407f400781ee001a041c0890122020c5744091846a08e45754089961e2bc41188b1a810708fc583404981ca012400e80390b261794041853b1b2900e611e804f0c72012c01c408388560cdc026862e80a3164c29d804c8093028c2f2842b009218bc06c8434809310ac2f2808301ca039c051847d041a0124028804d08563c0a041c547021901460d98d1b09c213ec1c9847f06aa151c1e6809d00a2026a024c1b300923a4c04184e10112024435c809281ff0fb41f584791b2100be0178487025100be243802e80cf156c03340fb820203ec55c40f781fe03da003cb8f0212001a07bc487171e03dc5ad41118b320112010c021125500ce2cc8032821f025c16f410d8a8218b205fc303141102b678180be805302b4014801e815b0074056801f09ee0002085c21b0581009610d8024820f086c6f7410584361c6a027c21b009d007600e816a806b086c01a410384361cea07ec21b08d503e610d83428197086c06540438436010a079c21b0d3903be10d851c81db086c76d40e98436175a04ec21b0139021e10d808681c7086c2a640e184361ad206fc21b0bd9037610d84c281b7086c72840d9843639f206bc21b1d6d035610d89a081a7086c77b40d184361672067c21b1add033610d8df88193086c73640c78436031a062c21b14b5030e10d8b5c8183086c6f340bf8436373a05dc21b1b4902e610d89688017086c00540b78436283a05ac21b039d02ce10d82ee8163086c0e340af8436084203ac21b0b7d013610d85c0808b086c10b40338436085200fca3f034a007401980c9125a01d40b5801f015e068c2df8b6f008a290c516804d13f902be496801d02d602b618289ec80eb06944544033925a069401988ab0346217c0b98c8f11260e1444f834f1096125c056801d02d627b418280750312129407989fc80eb212c44984970e1500ce2708d2507e2068c1c28c8f125a00740b580ab00ea23b445b88db11c600cc3568cf1117901d64968c8f070a068c2708d2507e200740b580ab015a02bc03a89ed060a36c2057c01d02d628844a78a15006627b436380d0815b04f44f640a9803a05ac23280a8807700ec056821f043a29b2056ca95044a29a2054c00500bf02a402f823704722ddc5bd84571671017e02f82430f8d01b6726806c81532ef40af823b178a319422b8c76804f0fcc14d80268143) (ReplayFast.packedGroup 5 0x18ec75e80b100bd00b601b802b801200b401586c3004d00b602e801c805700740158001004300b401080d700c208dc054402d848608e40168b53058e0b2459a80bb16c500b611c8243016a02445b182d51669003600689ea8057007479a8023019a12aa013c00700610026000802700122462013c001003a0bfc1818912803314dc1e0822c802f06cc28c85df002d004660d821f0125002600e8009017d0036182892a801700342f5822d0c66027c07485810af6002c3328465009601fa006c5eb001a08b4008854f013e00bc53a808101d218e406e80f301560efc04a8033099e0bcc022400d80161e94332822d07c2119404f8c7a80170314116809f0016003407e80830b02009c003400d801e0314116809f0032002c05585750af602740178a750cbe1994006862f022e10e427280e1014a1ea4267808b05e60a3c06d400d818a08b404f80190aea15ec04e802f14ea0444179800d0059006621780ac801b03141168a75005e006400780070af6027c040865f0cca160421c80bd0c5e019c15c802b001a020c00083051162247403c8900805b139403a40198cbe16042ba80db016e00b400c80f106b5009e01381b900e20a6c032884c804f016445f400b808e031411685750af6027c04e865f009e002c21c862f00ce04c4320401f8082023404280551e6601f422f40139e1a03f2008c3bb0096031a007c011003a003c04389af0026008c2f54011803a003c043803d00260134007849909be007404381a50021004e00781a5003a037404d86388023013c6e685ea801f00f400e80b3007a00740078023135e013400780230942018a007c011034600f40d2801d09de00bc02785eb001e004c31c8089191e193c28c865309423562008c03d034a007400a806b0bd618e42708d25081a13dc00e81a50bd618e44d7801f191e13840278013002208b401781a309de13f4079807b0a2e016c2cd84cf03020bcc10680270b061f1203dc01d034a17ac31c8c8f135e013c009800f005e068c277809702c6157c333406b807a007401189af00f60f04026c5370b261b8201ec01d007a035c01e801d020e007401e8087000a152c2a38f3500bd00f620684ef009a150c011853b09c200f42508f291a4a3b640318135075e01ac29b403d809a008c2a18e9b191e06940d1814d05a2029c20f803c814f013403dc02309c23492026c5130a22143c20681a5003a01ec29f853d161a00140d1814d0bd6029c06e8639135e323c67d81030be20afc168891311a204fc05c8407009902e601a887e80f71444206801d034a17ac31c89af0a1e02e404485f109ee007c03d861d0f8902e62a785eb034a))) (q (ReplayFast.packedGroup 3 0x27c31c80fd0016164c2d983c9076e0f046ec81a709ea02bc04780390aea1d9a005c00f0032000c04f802b003a002c07e80cb0cc2069c0368767015d006600e800f00121b0c009c0270132015a001c02b004a008c00e800301de14dc01d8a670026002420680a30346010a009c01d005614dc012800300460f2400c801305fa34946ec401394ce00ec266867101aa01dc0144003804a008c4d780090b6616bc015801d000214dc00c8a671d62375c1db83c70042069c0098dd9015e0124028801b000600fc01a8053116100ae00e800f020e0012010c67100d1001600e802b005a001400080b100410016002801d1e6a) (q (ReplayFast.packedGroup 2 0x2c2d785b3092a19440dc870914e200445ef8171052208dc48585d907920edc00b808e803300745fd800b80de24c2003c027003a026447b40038032003c001802b003a002c52985eb0046164c0d380af000e02640dc885711620a6c0398ae9011a007c0f280a1173d002e00c800f0012000c0d9802b003a) (ReplayFast.packedGroup 1 0x3c00080050002041c00e4001801e00040d0800280030024361801d0002003400e80270012000404c80150006001c00c8023002622c44988901122a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21862 : (runProg 6 (evenMask 217) (s21862,get4 s21862 0) p21862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h92 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R u92 (R u80 Z1657 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1663 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1668 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1670 80) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4448 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1065,(R (R Z5723 u62 62) u126 126),Z1065,Z1065⟩,⟨Z2057,(R (R Z7503 u88 88) u94 94),Z2057,Z2057⟩,Z2844⟩,⟨⟨Z166,(R Z4844 u91 91),Z166,Z166⟩,⟨Z1186,Z6406,Z1186,Z1186⟩,(R u107 Z2234 107),Z3237⟩,⟨⟨Z363,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z363,Z363⟩,⟨Z1525,(R Z6809 u94 94),Z1525,Z1525⟩,(R u49 Z2490 49),Z3546⟩,⟨⟨(R Z665 u78 78),(R Z5389 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1883,(R Z7045 u95 95),Z1883,Z1883⟩,(R u124 Z2671 124),Z3817⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4616 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5813,Z1098,Z1098⟩,⟨Z2078,(R Z7574 u88 88),Z2078,Z2078⟩,(R u64 Z2860 64)⟩,⟨⟨(R u65 Z231 65),(R (R Z4887 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1220,(R (R Z6572 u94 94) u95 95),Z1220,Z1220⟩,(R u124 (R u107 Z2274 107) 124),Z3357⟩,⟨⟨(R u80 Z394 80),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1594 u32 32),(R Z6857 u95 95),(R Z1594 u32 32),(R Z1594 u32 32)⟩,(R u113 Z2518 113),Z3602⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z5458,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1950,Z7191,Z1950,Z1950⟩,Z2750,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4720,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5868 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2097,(R (R Z7658 u88 88) u94 94),Z2097,Z2097⟩,Z2942⟩,⟨⟨Z292,(R (R Z4951 u76 76) u84 84),Z292,Z292⟩,⟨(R Z1305 u90 90),Z6728,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2320 109),Z3436⟩,⟨⟨Z475,(R Z5207 u84 84),Z475,Z475⟩,⟨Z1775,(R Z6938 u95 95),Z1775,Z1775⟩,(R u113 Z2552 113),Z3683⟩,⟨⟨Z906,(R (R Z5557 u62 62) u126 126),Z906,Z906⟩,⟨Z1985,(R Z7259 u94 94),Z1985,Z1985⟩,(R Z2785 u126 126),(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4782 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1153,(R Z6198 u94 94),Z1153,Z1153⟩,⟨Z2203,(R Z7776 u94 94),Z2203,Z2203⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z332,(R (R (R Z5034 u62 62) u76 76) u126 126),Z332,Z332⟩,⟨(R Z1382 u28 28),Z6760,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2357 109),Z3491⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1841,(R Z6979 u88 88),Z1841,Z1841⟩,(R u113 Z2605 113),Z3759⟩,⟨⟨(R Z985 u84 84),(R Z5633 u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2021,(R Z7428 u88 88),Z2021,Z2021⟩,Z2821,(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4468 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,(R (R Z5745 u62 62) u126 126),Z1076,Z1076⟩,⟨Z2061,(R (R Z7531 u94 94) u95 95),Z2061,Z2061⟩,(R u64 Z2848 64)⟩,⟨⟨(R Z190 u84 84),(R (R Z4857 u62 62) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1195 u88 88) u95 95),Z6422,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,(R u107 Z2240 107),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z372,(R Z5111 u78 78),Z372,Z372⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R Z6821 u88 88) u95 95),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,(R u49 Z2497 49),Z3557⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5406 u62 62) u84 84) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1887,Z7090,Z1887,Z1887⟩,(R u49 Z2688 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4644 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z5826 u62 62) u126 126),Z1102,Z1102⟩,⟨Z2082,(R Z7600 u94 94),Z2082,Z2082⟩,Z2878⟩,⟨⟨Z258,(R (R Z4899 u62 62) u126 126),Z258,Z258⟩,⟨(R Z1225 u32 32),(R Z6584 u94 94),(R Z1225 u32 32),(R Z1225 u32 32)⟩,(R u45 Z2301 45),Z3378⟩,⟨⟨(R u1 Z408 1),(R Z5183 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6871,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5479 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1961,Z7204,Z1961,Z1961⟩,(R Z2758 u62 62),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4746 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R Z5996 u94 94),Z1131,Z1131⟩,⟨Z2101,(R Z7679 u88 88),Z2101,Z2101⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4964 u62 62) u76 76) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1314,(R Z6736 u88 88),Z1314,Z1314⟩,(R u109 Z2325 109),Z3452⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z5245 u62 62) u90 90) u126 126),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1781,Z6944,Z1781,Z1781⟩,(R u113 Z2556 113),Z3707⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5573,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1989,(R Z7399 u88 88),Z1989,Z1989⟩,Z2801,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4791 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1157,(R Z6302 u88 88),Z1157,Z1157⟩,⟨(R u43 Z2213 43),(R Z7782 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105⟩,⟨⟨Z346,(R (R (R Z5049 u62 62) u76 76) u126 126),Z346,Z346⟩,⟨Z1466,(R Z6781 u88 88),Z1466,Z1466⟩,(R u45 (R u43 Z2393 43) 45),Z3498⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5341 u84 84) u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1853,(R Z7002 u94 94),Z1853,Z1853⟩,Z2628,Z3764⟩,⟨⟨Z992,(R Z5643 u90 90),Z992,Z992⟩,⟨Z2044,(R Z7435 u94 94),Z2044,Z2044⟩,Z2828,(R Z4208 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,Z5792,Z1089,Z1089⟩,⟨Z2065,(R Z7535 u94 94),Z2065,Z2065⟩,Z2852⟩,⟨⟨(R u1 Z195 1),Z4871,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1202,Z6438,Z1202,Z1202⟩,(R u43 Z2246 43),Z3317⟩,⟨⟨(R Z379 u16 16),(R (R Z5119 u78 78) u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1585,Z6833,Z1585,Z1585⟩,(R u113 Z2507 113),Z3574⟩,⟨⟨(R Z746 u16 16),(R Z5414 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1904 45),(R Z7119 u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2713 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4686 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z5841 u62 62) u126 126),Z1106,Z1106⟩,⟨Z2086,(R (R Z7635 u88 88) u95 95),Z2086,Z2086⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z267,(R (R (R (R Z4919 u62 62) u76 76) u78 78) u126 126),Z267,Z267⟩,⟨Z1255,(R Z6588 u94 94),Z1255,Z1255⟩,(R u45 Z2311 45),Z3395⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1742,Z6895,Z1742,Z1742⟩,(R u49 Z2528 49),Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5497 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1973,(R (R Z7229 u88 88) u94 94),Z1973,Z1973⟩,Z2764,(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4759 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z6008,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7700 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z304,(R (R (R (R Z4989 u62 62) u76 76) u90 90) u126 126),Z304,Z304⟩,⟨Z1324,Z6741,Z1324,Z1324⟩,Z2329,Z3460⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5283 u62 62) u126 126),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u107 Z1815 107),Z6967,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575,Z3719⟩,⟨⟨Z936,(R (R Z5586 u62 62) u126 126),Z936,Z936⟩,⟨Z1993,(R Z7411 u88 88),Z1993,Z1993⟩,Z2811,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨Z148,(R (R Z4811 u62 62) u126 126),Z148,Z148⟩,⟨Z1161,(R Z6320 u95 95),Z1161,Z1161⟩,⟨(R u43 Z2223 43),(R Z7788 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z350,(R (R Z5057 u78 78) u84 84),Z350,Z350⟩,⟨Z1489,Z6789,Z1489,Z1489⟩,(R u109 (R u107 Z2419 107) 109),Z3506⟩,⟨⟨Z618,(R (R (R (R Z5361 u62 62) u84 84) u91 91) u126 126),Z618,Z618⟩,⟨Z1866,(R Z7006 u94 94),Z1866,Z1866⟩,(R Z2653 u60 60),Z3795⟩,⟨⟨Z999,(R (R (R Z5661 u62 62) u91 91) u126 126),Z999,Z999⟩,⟨Z2049,(R Z7455 u94 94),Z2049,Z2049⟩,Z2834,(R Z4300 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4548 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1094,(R (R Z5805 u62 62) u126 126),Z1094,Z1094⟩,⟨Z2069,(R (R Z7569 u88 88) u94 94),Z2069,Z2069⟩,Z2856⟩,⟨⟨(R u1 Z211 1),Z4876,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1211,(R (R Z6464 u88 88) u95 95),Z1211,Z1211⟩,(R u107 Z2269 107),Z3326⟩,⟨⟨(R u80 Z384 80),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1589,(R Z6851 u94 94),Z1589,Z1589⟩,(R u113 Z2512 113),Z3595⟩,⟨⟨Z750,(R Z5438 u90 90),Z750,Z750⟩,⟨(R u109 Z1930 109),(R Z7140 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2720 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4704 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R (R Z5855 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2091,(R (R Z7654 u88 88) u94 94),Z2091,Z2091⟩,(R u49 Z2902 49)⟩,⟨⟨Z277,(R (R (R Z4935 u62 62) u76 76) u126 126),Z277,Z277⟩,⟨Z1299,(R Z6719 u88 88),Z1299,Z1299⟩,(R u109 Z2315 109),Z3418⟩,⟨⟨Z460,(R Z5199 u84 84),Z460,Z460⟩,⟨Z1768,Z6913,Z1768,Z1768⟩,(R u49 Z2532 49),Z3671⟩,⟨⟨Z894,(R Z5515 u90 90),Z894,Z894⟩,⟨Z1981,(R Z7240 u95 95),Z1981,Z1981⟩,Z2779,(R (R Z4060 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4767 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R Z6066 u94 94),Z1149,Z1149⟩,⟨Z2177,(R (R Z7771 u94 94) u95 95),Z2177,Z2177⟩,(R u107 Z3037 107)⟩,⟨⟨Z310,(R Z5024 u76 76),Z310,Z310⟩,⟨(R Z1333 u28 28),(R Z6752 u88 88),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u45 Z2334 45),Z3465⟩,⟨⟨(R u43 Z522 43),(R (R Z5301 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1830 107),(R Z6975 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2588 49),Z3735⟩,⟨⟨Z959,(R (R (R Z5606 u62 62) u90 90) u126 126),Z959,Z959⟩,⟨Z2006,Z7418,Z2006,Z2006⟩,Z2817,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z161,Z4825,Z161,Z161⟩,⟨Z1165,(R Z6366 u94 94),Z1165,Z1165⟩,⟨(R u107 Z2228 107),Z7837,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3211⟩,⟨⟨Z356,(R (R (R Z5075 u78 78) u84 84) u90 90),Z356,Z356⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6798 u95 95),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R Z2457 u16 16),Z3521⟩,⟨⟨(R u109 Z657 109),(R Z5382 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1877,Z7023,Z1877,Z1877⟩,(R u124 Z2662 124),Z3811⟩,⟨⟨Z1008,(R (R (R Z5696 u62 62) u91 91) u126 126),Z1008,Z1008⟩,⟨Z2053,(R Z7459 u94 94),Z2053,Z2053⟩,Z2840,(R (R Z4362 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4452 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,(R (R Z5730 u62 62) u126 126),Z1070,Z1070⟩,⟨Z2058,(R (R Z7504 u88 88) u95 95),Z2058,Z2058⟩,(R u64 Z2845 64)⟩,⟨⟨Z167,(R (R (R Z4847 u62 62) u91 91) u126 126),Z167,Z167⟩,⟨Z1187,(R Z6414 u94 94),Z1187,Z1187⟩,(R u107 Z2237 107),Z3248⟩,⟨⟨Z365,(R (R Z5087 u78 78) u84 84),Z365,Z365⟩,⟨Z1527,(R Z6810 u95 95),Z1527,Z1527⟩,(R u49 Z2491 49),Z3547⟩,⟨⟨Z688,(R Z5393 u84 84),Z688,Z688⟩,⟨Z1884,Z7050,Z1884,Z1884⟩,(R Z2677 u84 84),Z3818⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R (R Z5816 u62 62) u126 126),Z1099,Z1099⟩,⟨Z2079,(R (R Z7597 u94 94) u95 95),Z2079,Z2079⟩,Z2867⟩,⟨⟨(R u65 Z232 65),(R (R Z4892 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1222 u32 32),(R Z6574 u94 94),(R Z1222 u32 32),(R Z1222 u32 32)⟩,(R u124 (R u107 Z2276 107) 124),Z3359⟩,⟨⟨(R u80 Z397 80),(R Z5174 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1596 u32 32),Z6863,(R Z1596 u32 32),(R Z1596 u32 32)⟩,(R u113 Z2520 113),Z3606⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z5459,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1955,(R Z7193 u94 94),Z1955,Z1955⟩,(R Z2755 u62 62),Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4732 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R (R Z5871 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2098,(R (R Z7663 u88 88) u95 95),Z2098,Z2098⟩,Z2946⟩,⟨⟨(R Z294 u78 78),(R Z4955 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1306 u91 91),Z6731,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u109 Z2322 109),Z3437⟩,⟨⟨Z478,(R (R Z5220 u62 62) u126 126),Z478,Z478⟩,⟨Z1778,Z6941,Z1778,Z1778⟩,(R u113 Z2553 113),Z3684⟩,⟨⟨Z907,(R (R Z5564 u62 62) u126 126),Z907,Z907⟩,⟨Z1986,(R Z7260 u94 94),Z1986,Z1986⟩,(R Z2786 u126 126),(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4783,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R Z6200 u94 94),Z1154,Z1154⟩,⟨Z2204,(R Z7777 u94 94),Z2204,Z2204⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨Z335,(R Z5038 u76 76),Z335,Z335⟩,⟨(R Z1383 u28 28),Z6761,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2360 109),Z3493⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5328 u84 84) u91 91),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1849,(R Z6980 u88 88),Z1849,Z1849⟩,(R u113 Z2614 113),Z3760⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5636 u62 62) u90 90) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2032,(R Z7429 u88 88),Z2032,Z2032⟩,Z2822,(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4496 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R (R Z5748 u62 62) u126 126),Z1077,Z1077⟩,⟨Z2062,(R Z7532 u94 94),Z2062,Z2062⟩,(R u64 Z2849 64)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4868,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1196 u88 88) u95 95),Z6426,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,(R u107 Z2241 107),(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5113 u62 62) u78 78) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1545 u32 32) u62 62),(R Z6823 u88 88),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,(R u49 Z2499 49),Z3559⟩,⟨⟨(R Z695 u16 16),(R Z5408 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1888,(R Z7098 u94 94),Z1888,Z1888⟩,(R u49 Z2694 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4666 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5830 u62 62) u126 126),Z1103,Z1103⟩,⟨Z2083,(R Z7601 u94 94),Z2083,Z2083⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z261,Z4900,Z261,Z261⟩,⟨(R Z1226 u32 32),(R Z6585 u94 94),(R Z1226 u32 32),(R Z1226 u32 32)⟩,(R u45 Z2306 45),Z3388⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6872,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2524 49),Z3633⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5486 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,(R Z7206 u94 94),Z1962,Z1962⟩,(R Z2759 u62 62),(R Z4000 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4747 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z6005,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7682 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z298 u78 78),(R (R Z4966 u76 76) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1315,Z6737,Z1315,Z1315⟩,(R u109 Z2326 109),Z3454⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5256 u62 62) u91 91) u126 126),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1782,(R Z6950 u94 94),Z1782,Z1782⟩,(R u113 Z2557 113),Z3708⟩,⟨⟨(R Z932 u84 84),(R (R Z5575 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1990,(R Z7402 u94 94),Z1990,Z1990⟩,Z2807,(R (R (R Z4114 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4793 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R Z6304 u88 88),Z1158,Z1158⟩,⟨(R u43 Z2214 43),(R Z7783 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z347,(R (R (R Z5052 u62 62) u76 76) u126 126),Z347,Z347⟩,⟨Z1467,(R Z6784 u94 94),Z1467,Z1467⟩,(R u45 (R u43 Z2394 43) 45),Z3500⟩,⟨⟨(R Z589 u28 28),(R (R Z5344 u84 84) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1856,(R Z7003 u94 94),Z1856,Z1856⟩,Z2647,Z3767⟩,⟨⟨Z993,(R (R (R Z5645 u62 62) u90 90) u126 126),Z993,Z993⟩,⟨Z2046,Z7442,Z2046,Z2046⟩,Z2830,(R (R Z4246 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4532,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,(R (R Z5794 u62 62) u126 126),Z1090,Z1090⟩,⟨Z2066,(R Z7536 u94 94),Z2066,Z2066⟩,Z2853⟩,⟨⟨(R u1 Z200 1),Z4872,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1204,Z6442,Z1204,Z1204⟩,(R u43 Z2247 43),Z3321⟩,⟨⟨Z380,(R (R (R (R Z5125 u62 62) u78 78) u90 90) u126 126),Z380,Z380⟩,⟨Z1586,(R (R Z6848 u94 94) u95 95),Z1586,Z1586⟩,(R u113 Z2508 113),Z3575⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5417 u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1918 109),(R (R Z7137 u94 94) u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2714 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4688 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R (R Z5845 u62 62) u126 126),Z1107,Z1107⟩,⟨Z2087,(R Z7639 u88 88),Z2087,Z2087⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z268,(R (R Z4921 u76 76) u84 84),Z268,Z268⟩,⟨Z1275,(R Z6594 u94 94),Z1275,Z1275⟩,(R u45 Z2312 45),Z3399⟩,⟨⟨(R u65 Z446 65),(R Z5194 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1754,Z6902,Z1754,Z1754⟩,(R u49 Z2529 49),Z3654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5501 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1975,(R (R Z7230 u88 88) u95 95),Z1975,Z1975⟩,Z2772,(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R Z4760 u78 78),Z88,Z88⟩,⟨(R (R Z1145 u88 88) u94 94),Z6044,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7703 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z307,(R (R (R (R Z5000 u62 62) u76 76) u91 91) u126 126),Z307,Z307⟩,⟨Z1325,Z6742,Z1325,Z1325⟩,(R u45 Z2330 45),Z3462⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5290 u62 62) u126 126),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u107 Z1818 107),(R Z6971 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49),Z3721⟩,⟨⟨Z941,(R (R Z5592 u90 90) u91 91),Z941,Z941⟩,⟨Z1995,(R Z7414 u94 94),Z1995,Z1995⟩,Z2812,(R (R Z4142 u78 78) u91 91)⟩⟩,⟨⟨⟨Z158,(R Z4814 u91 91),Z158,Z158⟩,⟨Z1162,Z6334,Z1162,Z1162⟩,⟨(R u43 Z2224 43),(R Z7789 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z351,(R (R Z5061 u78 78) u91 91),Z351,Z351⟩,⟨Z1509,Z6793,Z1509,Z1509⟩,(R u109 (R u107 Z2420 107) 109),Z3512⟩,⟨⟨(R u45 Z622 45),(R (R Z5362 u84 84) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1873,(R Z7007 u94 94),Z1873,Z1873⟩,(R Z2654 u60 60),Z3799⟩,⟨⟨Z1001,(R (R (R Z5678 u62 62) u91 91) u126 126),Z1001,Z1001⟩,⟨Z2050,(R Z7456 u94 94),Z2050,Z2050⟩,Z2835,(R (R (R Z4306 u62 62) u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4600,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5806,Z1095,Z1095⟩,⟨Z2072,(R (R Z7570 u88 88) u95 95),Z2072,Z2072⟩,(R u64 Z2857 64)⟩,⟨⟨(R u65 Z221 65),Z4879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,(R Z6478 u88 88),Z1213,Z1213⟩,(R u107 Z2270 107),Z3328⟩,⟨⟨(R u80 Z388 80),(R Z5161 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1590,(R Z6852 u94 94),Z1590,Z1590⟩,(R u113 Z2513 113),Z3598⟩,⟨⟨(R u80 Z752 80),(R (R (R Z5441 u62 62) u90 90) u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u109 Z1931 109),(R Z7141 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2725 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R Z5858 u62 62) u126 126),Z1111,Z1111⟩,⟨Z2092,(R (R Z7655 u88 88) u94 94),Z2092,Z2092⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,(R (R Z4946 u76 76) u84 84),Z285,Z285⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z6722 u94 94),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u109 Z2316 109),Z3432⟩,⟨⟨Z470,(R Z5202 u84 84),Z470,Z470⟩,⟨Z1769,Z6933,Z1769,Z1769⟩,(R u113 Z2549 113),Z3672⟩,⟨⟨Z898,(R (R (R Z5519 u62 62) u90 90) u126 126),Z898,Z898⟩,⟨Z1982,Z7246,Z1982,Z1982⟩,(R Z2781 u126 126),(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4770,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1150,(R Z6068 u94 94),Z1150,Z1150⟩,⟨Z2178,(R (R Z7772 u94 94) u95 95),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨Z320,(R Z5025 u76 76),Z320,Z320⟩,⟨Z1371,(R Z6755 u94 94),Z1371,Z1371⟩,(R u45 Z2336 45),Z3467⟩,⟨⟨(R u43 Z528 43),(R (R Z5305 u62 62) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1833,(R Z6976 u88 88),Z1833,Z1833⟩,(R u113 Z2602 113),Z3741⟩,⟨⟨Z981,(R (R (R Z5623 u62 62) u90 90) u126 126),Z981,Z981⟩,⟨Z2017,Z7419,Z2017,Z2017⟩,Z2818,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z162,(R Z4833 u90 90),Z162,Z162⟩,⟨Z1166,(R Z6368 u94 94),Z1166,Z1166⟩,(R u107 Z2229 107),(R u64 Z3213 64)⟩,⟨⟨Z357,(R (R Z5079 u78 78) u84 84),Z357,Z357⟩,⟨(R (R Z1515 u94 94) u95 95),Z6800,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u80 Z2476 80),Z3522⟩,⟨⟨(R u109 Z660 109),(R Z5384 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1879,Z7032,Z1879,Z1879⟩,(R u124 Z2665 124),Z3813⟩,⟨⟨(R Z1014 u28 28),(R (R (R Z5700 u62 62) u91 91) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2054,(R Z7464 u95 95),Z2054,Z2054⟩,Z2841,(R (R Z4364 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4462 u62 62) u90 90) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1071,(R (R Z5736 u62 62) u126 126),Z1071,Z1071⟩,⟨Z2059,(R Z7507 u88 88),Z2059,Z2059⟩,Z2846⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4848 u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1190,(R Z6416 u94 94),Z1190,Z1190⟩,(R u107 Z2238 107),(R Z3258 u128 128)⟩,⟨⟨Z366,(R (R (R Z5100 u62 62) u78 78) u126 126),Z366,Z366⟩,⟨Z1536,Z6812,Z1536,Z1536⟩,(R u49 Z2492 49),Z3551⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5395 u62 62) u84 84) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1885,(R Z7073 u94 94),Z1885,Z1885⟩,Z2681,Z3820⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,Z5819,Z1100,Z1100⟩,⟨Z2080,(R Z7598 u94 94),Z2080,Z2080⟩,Z2869⟩,⟨⟨(R u65 Z239 65),(R (R Z4896 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1223 u32 32),(R Z6576 u94 94),(R Z1223 u32 32),(R Z1223 u32 32)⟩,(R u45 Z2298 45),Z3373⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1597 u32 32),Z6869,(R Z1597 u32 32),(R Z1597 u32 32)⟩,(R u113 Z2521 113),Z3610⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z5460,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1956,Z7200,Z1956,Z1956⟩,(R Z2756 u62 62),Z3889⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4733 u76 76) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5978,Z1127,Z1127⟩,⟨Z2099,(R Z7669 u88 88),Z2099,Z2099⟩,Z2956⟩,⟨⟨(R Z295 u78 78),(R Z4960 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1312,Z6733,Z1312,Z1312⟩,(R u109 Z2323 109),Z3439⟩,⟨⟨Z484,Z5229,Z484,Z484⟩,⟨Z1779,Z6942,Z1779,Z1779⟩,(R u113 Z2554 113),Z3688⟩,⟨⟨Z908,Z5566,Z908,Z908⟩,⟨Z1987,(R Z7261 u94 94),Z1987,Z1987⟩,Z2787,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4786 u84 84) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z6298,Z1155,Z1155⟩,⟨Z2205,(R Z7778 u94 94),Z2205,Z2205⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z336,(R (R (R Z5040 u62 62) u76 76) u126 126),Z336,Z336⟩,⟨(R Z1384 u28 28),Z6779,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R (R Z2381 u78 78) u126 126),Z3495⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5338 u62 62) u84 84) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1850,Z6988,Z1850,Z1850⟩,(R u113 Z2616 113),Z3762⟩,⟨⟨(R Z988 u91 91),(R (R (R Z5641 u62 62) u90 90) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2041,(R Z7430 u88 88),Z2041,Z2041⟩,Z2823,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4506 u62 62) u91 91) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1083,(R (R Z5752 u62 62) u126 126),Z1083,Z1083⟩,⟨Z2063,(R Z7533 u94 94),Z2063,Z2063⟩,Z2850⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4869,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1198 u88 88) u95 95),Z6430,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R u43 Z2243 43),(R u64 Z3272 64)⟩,⟨⟨(R Z377 u16 16),(R Z5114 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1583,(R Z6824 u88 88),Z1583,Z1583⟩,(R u49 Z2505 49),Z3564⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1889,(R (R Z7109 u88 88) u94 94),Z1889,Z1889⟩,(R u113 Z2708 113),Z3830⟩⟩,⟨⟨⟨Z35,(R (R Z4668 u62 62) u126 126),Z35,Z35⟩,⟨Z1104,(R (R Z5833 u62 62) u126 126),Z1104,Z1104⟩,⟨Z2084,(R Z7602 u94 94),Z2084,Z2084⟩,(R Z2889 u88 88)⟩,⟨⟨Z262,(R (R Z4903 u62 62) u126 126),Z262,Z262⟩,⟨(R Z1227 u32 32),(R Z6586 u94 94),(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u45 Z2308 45),Z3392⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6889 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2525 49),Z3635⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5492 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1967,Z7216,Z1967,Z1967⟩,(R Z2760 u62 62),(R Z4004 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4749 u62 62) u76 76) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z6006,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7683 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4977 u62 62) u76 76) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1316,(R Z6739 u94 94),Z1316,Z1316⟩,(R u109 Z2327 109),Z3455⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5266 u62 62) u126 126),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1784,(R Z6959 u88 88),Z1784,Z1784⟩,(R u113 Z2558 113),Z3710⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5579 u62 62) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1991,(R Z7403 u95 95),Z1991,Z1991⟩,Z2809,(R (R (R Z4116 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4797 u62 62) u84 84) u126 126),Z141,Z141⟩,⟨Z1159,(R Z6314 u94 94),Z1159,Z1159⟩,⟨(R u43 Z2216 43),(R Z7784 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z348,(R Z5053 u76 76),Z348,Z348⟩,⟨Z1468,Z6787,Z1468,Z1468⟩,(R u45 (R u43 Z2395 43) 45),Z3501⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5345 u84 84) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1862,(R Z7004 u94 94),Z1862,Z1862⟩,(R Z2650 u60 60),Z3793⟩,⟨⟨Z995,(R (R (R Z5648 u62 62) u90 90) u126 126),Z995,Z995⟩,⟨Z2047,(R (R Z7453 u94 94) u95 95),Z2047,Z2047⟩,Z2831,(R (R Z4248 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5798,Z1091,Z1091⟩,⟨Z2067,(R Z7537 u94 94),Z2067,Z2067⟩,(R u64 Z2854 64)⟩,⟨⟨(R u1 Z201 1),(R (R Z4874 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1207,(R (R Z6458 u88 88) u94 94),Z1207,Z1207⟩,(R u43 Z2249 43),Z3322⟩,⟨⟨(R u80 Z381 80),(R (R (R (R Z5136 u62 62) u78 78) u91 91) u126 126),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1587,(R Z6849 u94 94),Z1587,Z1587⟩,(R u113 Z2509 113),Z3578⟩,⟨⟨(R Z748 u16 16),(R (R Z5429 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1924 109),(R Z7138 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2718 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5848 u62 62) u126 126),Z1108,Z1108⟩,⟨Z2088,(R (R (R Z7652 u88 88) u94 94) u95 95),Z2088,Z2088⟩,Z2893⟩,⟨⟨Z270,(R Z4928 u76 76),Z270,Z270⟩,⟨Z1276,(R Z6596 u94 94),Z1276,Z1276⟩,(R u109 Z2313 109),Z3415⟩,⟨⟨(R u65 Z449 65),(R (R Z5195 u84 84) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1755,(R Z6905 u88 88),Z1755,Z1755⟩,(R u49 Z2530 49),Z3656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5504 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1976,(R Z7234 u88 88),Z1976,Z1976⟩,Z2773,Z4048⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4764 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6050,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2155,(R (R Z7769 u94 94) u95 95),Z2155,Z2155⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z308,(R (R (R Z5010 u62 62) u76 76) u126 126),Z308,Z308⟩,⟨Z1326,Z6743,Z1326,Z1326⟩,(R u45 Z2331 45),Z3463⟩,⟨⟨Z512,(R (R Z5296 u62 62) u126 126),Z512,Z512⟩,⟨(R u107 Z1827 107),(R (R Z6973 u88 88) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49),Z3722⟩,⟨⟨Z957,(R (R (R (R Z5596 u62 62) u90 90) u91 91) u126 126),Z957,Z957⟩,⟨Z1996,(R Z7415 u95 95),Z1996,Z1996⟩,Z2815,(R (R Z4144 u78 78) u91 91)⟩⟩,⟨⟨⟨Z159,Z4822,Z159,Z159⟩,⟨Z1163,Z6336,Z1163,Z1163⟩,⟨(R u43 Z2225 43),(R Z7791 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z353,(R Z5069 u78 78),Z353,Z353⟩,⟨Z1510,(R Z6794 u88 88),Z1510,Z1510⟩,(R u109 (R u107 Z2421 107) 109),Z3517⟩,⟨⟨(R u45 Z628 45),(R Z5364 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1875,(R Z7010 u95 95),Z1875,Z1875⟩,(R u124 Z2659 124),Z3800⟩,⟨⟨Z1002,(R (R (R Z5685 u62 62) u91 91) u126 126),Z1002,Z1002⟩,⟨Z2051,(R Z7457 u94 94),Z2051,Z2051⟩,Z2836,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4604,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R Z5809 u62 62) u126 126),Z1096,Z1096⟩,⟨Z2076,(R Z7572 u88 88),Z2076,Z2076⟩,(R u64 Z2858 64)⟩,⟨⟨(R u65 Z225 65),(R (R Z4881 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1214,(R Z6480 u88 88),Z1214,Z1214⟩,(R u124 (R u107 Z2271 107) 124),Z3339⟩,⟨⟨(R u80 Z390 80),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1591,(R Z6853 u94 94),Z1591,Z1591⟩,(R u113 Z2515 113),Z3599⟩,⟨⟨(R u80 Z755 80),(R Z5449 u91 91),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1939,(R Z7142 u94 94),Z1939,Z1939⟩,(R u113 Z2726 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4715 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z5862 u62 62) u126 126),Z1112,Z1112⟩,⟨Z2093,(R (R Z7656 u88 88) u94 94),Z2093,Z2093⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,(R (R Z4948 u76 76) u84 84),Z286,Z286⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z6723 u95 95),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u109 Z2317 109),Z3433⟩,⟨⟨Z471,(R Z5204 u84 84),Z471,Z471⟩,⟨Z1771,(R Z6934 u88 88),Z1771,Z1771⟩,(R u113 Z2550 113),Z3675⟩,⟨⟨Z904,(R (R (R Z5530 u62 62) u91 91) u126 126),Z904,Z904⟩,⟨Z1983,(R (R Z7257 u94 94) u95 95),Z1983,Z1983⟩,(R Z2782 u126 126),(R (R Z4072 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4772 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1151,Z6118,Z1151,Z1151⟩,⟨Z2201,(R (R Z7773 u94 94) u95 95),Z2201,Z2201⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z323,(R (R (R Z5027 u62 62) u76 76) u126 126),Z323,Z323⟩,⟨Z1378,Z6758,Z1378,Z1378⟩,(R u45 Z2338 45),Z3488⟩,⟨⟨(R u43 Z531 43),(R (R Z5308 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1837,(R Z6977 u88 88),Z1837,Z1837⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5627 u90 90),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2018,(R (R Z7425 u88 88) u94 94),Z2018,Z2018⟩,Z2819,(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4836 u62 62) u90 90) u126 126),Z164,Z164⟩,⟨Z1167,(R Z6402 u88 88),Z1167,Z1167⟩,(R u107 Z2230 107),(R u64 Z3218 64)⟩,⟨⟨Z359,(R (R Z5081 u78 78) u84 84),Z359,Z359⟩,⟨(R (R Z1516 u94 94) u95 95),Z6801,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u80 Z2479 80),Z3524⟩,⟨⟨(R u109 Z663 109),(R Z5386 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1881,(R Z7041 u88 88),Z1881,Z1881⟩,Z2666,Z3814⟩,⟨⟨Z1063,(R (R (R Z5703 u62 62) u91 91) u126 126),Z1063,Z1063⟩,⟨Z2055,Z7479,Z2055,Z2055⟩,(R u64 Z2842 64),Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4464 u62 62) u90 90) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1072,(R (R Z5741 u62 62) u126 126),Z1072,Z1072⟩,⟨Z2060,(R Z7514 u95 95),Z2060,Z2060⟩,Z2847⟩,⟨⟨(R Z189 u76 76),Z4854,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1193,(R Z6418 u95 95),Z1193,Z1193⟩,(R u107 Z2239 107),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z369,(R (R Z5102 u78 78) u90 90),Z369,Z369⟩,⟨(R Z1540 u32 32),(R (R Z6820 u88 88) u94 94),(R Z1540 u32 32),(R Z1540 u32 32)⟩,(R u49 Z2495 49),Z3553⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5401 u62 62) u84 84) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1886,(R Z7086 u94 94),Z1886,Z1886⟩,(R u49 Z2682 49),Z3821⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4642 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R (R Z5821 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2081,(R Z7599 u94 94),Z2081,Z2081⟩,Z2872⟩,⟨⟨Z247,Z4897,Z247,Z247⟩,⟨Z1224,(R Z6582 u94 94),Z1224,Z1224⟩,(R u45 Z2300 45),Z3375⟩,⟨⟨Z406,(R (R (R Z5181 u62 62) u78 78) u126 126),Z406,Z406⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6870,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2522,Z3613⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z5462 u62 62) u126 126),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1959,(R Z7203 u88 88),Z1959,Z1959⟩,Z2757,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4745 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z5993 u94 94),Z1128,Z1128⟩,⟨Z2100,(R Z7678 u88 88),Z2100,Z2100⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z296,(R Z4961 u76 76),Z296,Z296⟩,⟨Z1313,Z6734,Z1313,Z1313⟩,(R u109 Z2324 109),Z3451⟩,⟨⟨Z485,(R (R Z5233 u62 62) u126 126),Z485,Z485⟩,⟨Z1780,Z6943,Z1780,Z1780⟩,(R u113 Z2555 113),Z3691⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z5570 u62 62) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1988,(R Z7263 u94 94),Z1988,Z1988⟩,Z2795,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4790 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1156,Z6300,Z1156,Z1156⟩,⟨Z2206,(R Z7779 u94 94),Z2206,Z2206⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z345,(R (R (R Z5045 u62 62) u76 76) u126 126),Z345,Z345⟩,⟨(R Z1385 u28 28),Z6780,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 (R u43 Z2383 43) 45),Z3496⟩,⟨⟨(R Z587 u16 16),(R Z5339 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1852,(R (R Z7001 u94 94) u95 95),Z1852,Z1852⟩,(R u113 Z2617 113),Z3763⟩,⟨⟨Z990,(R Z5642 u90 90),Z990,Z990⟩,⟨Z2043,(R Z7432 u88 88),Z2043,Z2043⟩,Z2827,(R Z4206 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4508 u62 62) u91 91) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,Z5789,Z1088,Z1088⟩,⟨Z2064,(R Z7534 u94 94),Z2064,Z2064⟩,(R u64 Z2851 64)⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4870,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1199 u88 88) u95 95),Z6434,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u43 Z2244 43),(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64)⟩,⟨⟨(R Z378 u16 16),(R (R Z5116 u78 78) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1584,(R Z6825 u88 88),Z1584,Z1584⟩,(R u113 Z2506 113),Z3572⟩,⟨⟨Z724,(R (R (R Z5413 u62 62) u84 84) u126 126),Z724,Z724⟩,⟨(R u45 Z1892 45),(R Z7112 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2712 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5837 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2085,(R (R Z7634 u88 88) u94 94),Z2085,Z2085⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨Z263,(R (R (R Z4905 u76 76) u78 78) u84 84),Z263,Z263⟩,⟨Z1254,(R Z6587 u94 94),Z1254,Z1254⟩,(R u45 Z2310 45),Z3394⟩,⟨⟨(R u65 Z437 65),(R Z5189 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1731,(R Z6892 u94 94),Z1731,Z1731⟩,(R u49 Z2526 49),Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1972,(R Z7227 u88 88),Z1972,Z1972⟩,Z2763,Z4008⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4752 u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z6007,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7697 u94 94) u95 95),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z300,(R (R Z4987 u76 76) u90 90),Z300,Z300⟩,⟨Z1317,(R Z6740 u95 95),Z1317,Z1317⟩,(R u109 Z2328 109),Z3456⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5281,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u43 Z1789 43),(R Z6962 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2574,Z3716⟩,⟨⟨(R Z934 u90 90),(R (R Z5582 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1992,Z7406,Z1992,Z1992⟩,Z2810,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z4798 u84 84),Z146,Z146⟩,⟨Z1160,(R Z6316 u94 94),Z1160,Z1160⟩,⟨(R u43 Z2218 43),(R Z7787 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z349,(R (R (R Z5056 u62 62) u76 76) u126 126),Z349,Z349⟩,⟨Z1471,Z6788,Z1471,Z1471⟩,(R u109 (R u107 Z2409 107) 109),Z3503⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R (R Z5350 u62 62) u84 84) u90 90) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1863,(R Z7005 u94 94),Z1863,Z1863⟩,Z2651,Z3794⟩,⟨⟨Z996,(R (R (R Z5652 u62 62) u90 90) u126 126),Z996,Z996⟩,⟨Z2048,(R Z7454 u94 94),Z2048,Z2048⟩,Z2833,(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4546 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z5800 u62 62) u126 126),Z1093,Z1093⟩,⟨Z2068,(R Z7544 u95 95),Z2068,Z2068⟩,(R u64 Z2855 64)⟩,⟨⟨(R u1 Z206 1),Z4875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1208,(R (R Z6460 u88 88) u94 94),Z1208,Z1208⟩,(R u43 Z2251 43),Z3325⟩,⟨⟨Z383,(R Z5144 u78 78),Z383,Z383⟩,⟨Z1588,(R Z6850 u94 94),Z1588,Z1588⟩,(R u113 Z2511 113),Z3591⟩,⟨⟨(R Z749 u16 16),(R Z5432 u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1925 109),(R Z7139 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2719 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4702 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R (R Z5852 u62 62) u126 126),Z1109,Z1109⟩,⟨Z2089,(R (R Z7653 u88 88) u94 94),Z2089,Z2089⟩,(R u49 Z2898 49)⟩,⟨⟨Z272,(R Z4933 u76 76),Z272,Z272⟩,⟨Z1279,Z6713,Z1279,Z1279⟩,(R u109 Z2314 109),Z3417⟩,⟨⟨Z459,(R (R Z5196 u84 84) u91 91),Z459,Z459⟩,⟨Z1756,(R Z6908 u94 94),Z1756,Z1756⟩,(R u49 Z2531 49),Z3660⟩,⟨⟨Z883,(R (R Z5508 u62 62) u126 126),Z883,Z883⟩,⟨Z1979,(R Z7239 u94 94),Z1979,Z1979⟩,Z2776,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z6056 u88 88),Z1148,Z1148⟩,⟨Z2175,(R (R Z7770 u94 94) u95 95),Z2175,Z2175⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z309,(R Z5023 u76 76),Z309,Z309⟩,⟨Z1327,Z6746,Z1327,Z1327⟩,(R u45 Z2333 45),Z3464⟩,⟨⟨(R u43 Z519 43),Z5299,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1828 107),(R (R Z6974 u88 88) u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2586 49),Z3733⟩,⟨⟨Z958,(R Z5603 u90 90),Z958,Z958⟩,⟨Z2003,Z7417,Z2003,Z2003⟩,Z2816,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z4824 u62 62) u126 126),Z160,Z160⟩,⟨Z1164,Z6350,Z1164,Z1164⟩,⟨(R u107 Z2226 107),(R Z7792 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z354,(R (R (R Z5071 u62 62) u78 78) u126 126),Z354,Z354⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z6797 u94 94),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,Z2435,Z3519⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1876,Z7018,Z1876,Z1876⟩,Z2660,Z3810⟩,⟨⟨Z1005,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1005,Z1005⟩,⟨Z2052,(R Z7458 u94 94),Z2052,Z2052⟩,Z2839,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4608,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1097,(R (R Z5812 u62 62) u126 126),Z1097,Z1097⟩,⟨Z2077,(R Z7573 u88 88),Z2077,Z2077⟩,Z2859⟩,⟨⟨(R u65 Z226 65),Z4885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1217,(R (R Z6570 u94 94) u95 95),Z1217,Z1217⟩,(R u107 Z2273 107),Z3353⟩,⟨⟨Z392,(R Z5168 u78 78),Z392,Z392⟩,⟨Z1592,(R Z6854 u94 94),Z1592,Z1592⟩,(R u113 Z2516 113),Z3601⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5452 u62 62) u91 91) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1943,(R Z7190 u88 88),Z1943,Z1943⟩,Z2734,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4716 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R (R Z5864 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2094,(R (R Z7657 u88 88) u94 94),Z2094,Z2094⟩,(R u113 Z2937 113)⟩,⟨⟨Z289,(R (R (R (R Z4950 u62 62) u76 76) u84 84) u126 126),Z289,Z289⟩,⟨(R (R Z1304 u90 90) u91 91),Z6725,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u109 Z2319 109),Z3434⟩,⟨⟨Z472,(R (R (R Z5206 u62 62) u84 84) u126 126),Z472,Z472⟩,⟨Z1774,(R Z6937 u94 94),Z1774,Z1774⟩,(R u113 Z2551 113),Z3680⟩,⟨⟨Z905,(R (R Z5540 u62 62) u126 126),Z905,Z905⟩,⟨Z1984,(R Z7258 u94 94),Z1984,Z1984⟩,(R Z2784 u126 126),(R (R Z4076 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1152,Z6182,Z1152,Z1152⟩,⟨Z2202,(R (R Z7774 u94 94) u95 95),Z2202,Z2202⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z330,(R Z5028 u76 76),Z330,Z330⟩,⟨(R Z1381 u28 28),Z6759,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2356 109),Z3489⟩,⟨⟨(R u107 Z551 107),(R (R Z5312 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1838,(R Z6978 u88 88),Z1838,Z1838⟩,(R u113 Z2604 113),Z3758⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R (R Z5630 u62 62) u90 90) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2020,(R (R Z7426 u88 88) u95 95),Z2020,Z2020⟩,Z2820,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z4837 u90 90),Z165,Z165⟩,⟨Z1168,(R Z6404 u88 88),Z1168,Z1168⟩,(R u107 Z2232 107),(R u64 Z3220 64)⟩,⟨⟨Z360,(R (R Z5084 u78 78) u84 84),Z360,Z360⟩,⟨Z1524,(R Z6806 u88 88),Z1524,Z1524⟩,(R Z2482 u128 128),Z3545⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1882,(R Z7044 u94 94),Z1882,Z1882⟩,(R u124 Z2668 124),Z3816⟩,⟨⟨Z1064,(R (R (R Z5707 u62 62) u91 91) u126 126),Z1064,Z1064⟩,⟨Z2056,(R Z7492 u94 94),Z2056,Z2056⟩,Z2843,(R (R Z4416 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21862 ok21862)
