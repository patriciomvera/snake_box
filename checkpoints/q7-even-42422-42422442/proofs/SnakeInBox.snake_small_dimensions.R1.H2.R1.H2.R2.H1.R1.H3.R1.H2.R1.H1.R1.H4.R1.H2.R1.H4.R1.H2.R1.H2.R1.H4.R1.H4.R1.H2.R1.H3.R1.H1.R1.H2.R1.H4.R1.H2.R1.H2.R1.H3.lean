import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s19648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819747501761806366) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 950360687853895722) (lf 16308953267) (lf 16308953267)) (node (lf 1827015) (lf 140753863868476) (lf 1827015) (lf 1827015)) (lf 17248952545)) (node (node (lf 11476787339) (lf 12886392886) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665754) (lf 1044909887320457224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 141302345441489) (lf 3408207)) (node (node (lf 1253401) (lf 131954281758778) (lf 1253401) (lf 1253401)) (node (lf 13490512007) (lf 936826793187835918) (lf 13490512007) (lf 13490512007)) (lf 132506789388489) (lf 107215269904414)) (node (node (lf 352291) (lf 1080987070099095636) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 936839987327369254) (lf 113813078204559) (lf 113813078204559)) (lf 16577880243) (lf 131956429316192))) (node (node (node (lf 1089541) (lf 864791194616905758) (lf 1089541) (lf 1089541)) (node (lf 134152768077972) (lf 122608297689148) (lf 134152768077972) (lf 134152768077972)) (lf 5973286937) (lf 3195157)) (node (node (lf 113260302033034) (lf 14228652116) (lf 113260302033034) (lf 113260302033034)) (node (lf 69823216705591) (lf 738678309214519308) (lf 69823216705591) (lf 69823216705591)) (lf 1876163) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 1008908579568877626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 114912455598217) (lf 1062930883168141332) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235) (lf 14228676692)) (node (node (lf 127005875314855) (lf 1004392886252634124) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223437) (lf 140748897353770) (lf 6510223437) (lf 6510223437)) (lf 2023543) (lf 927833892416241688))) (node (node (node (lf 2617368583) (lf 1117024659587399710) (lf 2617368583) (lf 2617368583)) (node (lf 9076626847213796245654) (lf 1004417079266902084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 680011) (lf 3195173)) (node (node (lf 46730922074131) (lf 136354475212896) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115624272032) (lf 7231889365801174908940) (lf 106115624272032) (lf 106115624272032)) (lf 15638241477) (lf 3375481)) (node (node (lf 10403094669) (lf 954876383585796174) (lf 10403094669) (lf 10403094669)) (node (lf 15772262603) (lf 97867272781874) (lf 15772262603) (lf 15772262603)) (lf 132507057823949) (lf 107215270133818)) (node (node (lf 1400875) (lf 950352989393338382) (lf 1400875) (lf 1400875)) (node (lf 1080987069898653896) (lf 1062947375842558002) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 13872496543863466164312) (lf 7379517368183718068248))) (node (node (node (lf 110512261111943) (lf 109964049055816) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953526441) (lf 765699906710355976) (lf 12953526441) (lf 12953526441)) (lf 6510321749) (lf 3277113)) (node (node (lf 14295408773) (lf 105565331111990) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943859833552900) (lf 140746884087820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577847527) (lf 819744752580083736)) (node (node (lf 8191075032088930599054) (lf 1080987069293789256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 130306155323589) (lf 7674611236765148987428) (lf 130306155323589) (lf 130306155323589)) (lf 141303419363561) (lf 13087801470)) (node (node (lf 499749) (lf 129757338665068) (lf 499749) (lf 499749)) (node (lf 729159) (lf 936856480001851452) (lf 729159) (lf 729159)) (lf 16846250171) (lf 7822320290746845429784)))) (node (node (node (node (lf 1204357) (lf 131952670916638) (lf 1204357) (lf 1204357)) (node (lf 12416606373) (lf 1004407181917274154) (lf 12416606373) (lf 12416606373)) (node (lf 1630359) (lf 8707800059272789360708) (lf 1630359) (lf 1630359)) (lf 141303956250817)) (node (node (lf 5167489035) (lf 16107618358) (lf 5167489035) (lf 5167489035)) (node (lf 138001528610987) (lf 7231979435594699227144) (lf 138001528610987) (lf 138001528610987)) (lf 1153045214564909264) (lf 3391829)) (node (node (lf 10330573011789929414664) (lf 8265042167208377647162) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1646665) (lf 7674728318260832927758) (lf 1646665) (lf 1646665)) (lf 128108474212521) (lf 1008913529518686238)) (node (node (lf 1400995) (lf 131955623444564) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 801734196187250730) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528306159701) (lf 16107724926))) (node (node (node (lf 9463472261) (lf 1080966175753977886) (lf 9463472261) (lf 9463472261)) (node (lf 31339772796967) (lf 127557509644348) (lf 31339772796967) (lf 31339772796967)) (lf 16711885013) (lf 3277079)) (node (node (lf 663567) (lf 1572990) (lf 663567) (lf 663567)) (node (lf 106115691405495) (lf 6272631652368769122316) (lf 106115691405495) (lf 106115691405495)) (lf 1990891) (lf 3178857)) (node (node (lf 3959676955) (lf 927851487286640712) (lf 3959676955) (lf 3959676955)) (node (lf 128107132035209) (lf 936838893184614436) (lf 128107132035209) (lf 128107132035209)) (lf 16846282987) (lf 1597566)) (node (node (lf 1035927981061849222) (lf 950357387305697292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178595533) (lf 1153029268155433002) (lf 132505178595533) (lf 132505178595533)) (lf 8523800679) (lf 1116985076766146584))) (node (node (node (lf 11208302727) (lf 14228455508) (lf 11208302727) (lf 11208302727)) (node (lf 171527639580696) (lf 140753327775852) (lf 171527639580696) (lf 171527639580696)) (lf 614427) (lf 3260711)) (node (node (lf 1243039678253408260) (lf 16644030584) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 140750441873568) (lf 9002776796880513089548) (lf 140750441873568) (lf 140750441873568)) (lf 15906676901) (lf 3187075)) (node (node (lf 10738679948) (lf 113262583595086) (lf 10738679948) (lf 10738679948)) (node (lf 15772246155) (lf 104464342564924) (lf 15772246155) (lf 15772246155)) (lf 1957999) (lf 1008913531397734458)) (node (node (lf 128654337392778) (lf 140752454795278) (lf 128654337392778) (lf 128654337392778)) (node (lf 1990867) (lf 936849882932019256) (lf 1990867) (lf 1990867)) (lf 141303956283577) (lf 819738703521300504))) (node (node (node (lf 110512261243017) (lf 16107700392) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622825) (lf 6272631650169745866760) (lf 16711622825) (lf 16711622825)) (lf 778319) (lf 3162431)) (node (node (lf 2080563207) (lf 927841587252805686) (lf 2080563207) (lf 2080563207)) (node (lf 125908377247941) (lf 1153035863212032012) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 105563317362712)) (node (node (lf 10805829785) (lf 1080977173957427276) (lf 10805829785) (lf 10805829785)) (node (lf 1062963875027697860) (lf 828752495416639524) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507057856721) (lf 109962102554696)) (node (node (lf 892989) (lf 122606552842276) (lf 892989) (lf 892989)) (node (lf 974919) (lf 140750642249788) (lf 974919) (lf 974919)) (lf 17248985325) (lf 8265060162915189489688)))) (node (node (node (node (lf 1204359) (lf 12886196254) (lf 1204359) (lf 1204359)) (node (lf 16443138213) (lf 1044951123436044330) (lf 16443138213) (lf 16443138213)) (lf 6510288981) (lf 3195139)) (node (node (lf 13758472325) (lf 112162668904506) (lf 13758472325) (lf 13758472325)) (node (lf 1126004372998078634) (lf 8707800026287440527368) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9445746397715736690848) (lf 3391835)) (node (node (lf 88520954929289) (lf 1080976073237823546) (lf 88520954929289) (lf 88520954929289)) (node (lf 57729259970569) (lf 765693304540315668) (lf 57729259970569) (lf 57729259970569)) (lf 136904835670185) (lf 107212987940894)) (node (node (lf 11342749829) (lf 950352988990685192) (lf 11342749829) (lf 11342749829)) (node (lf 44535523156041) (lf 8707691958588081111082) (lf 44535523156041) (lf 44535523156041)) (lf 2007283) (lf 6715326495137909162008))) (node (node (node (lf 10000375941) (lf 1080973872335487006) (lf 10000375941) (lf 10000375941)) (node (lf 93696104703966975552176150) (lf 129749620613180) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101272217) (lf 3490073)) (node (node (lf 1225023080049508360) (lf 123158993305676) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 864796144299327646) (lf 8560027917512914272268) (lf 864796144299327646) (lf 864796144299327646)) (lf 8929278100447367282850) (lf 3195245)) (node (node (lf 1532059) (lf 1117002671636545608) (lf 1532059) (lf 1532059)) (node (lf 8560226109437932765320) (lf 801734202898137130) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15772246187) (lf 107215270101046)) (node (node (lf 101716168319113) (lf 1004407179904008204) (lf 101716168319113) (lf 101716168319113)) (node (lf 123709085556937) (lf 1153035865225297962) (lf 123709085556937) (lf 123709085556937)) (lf 16712130743) (lf 12886147096))) (node (node (node (lf 13355835527) (lf 837769597523804214) (lf 13355835527) (lf 13355835527)) (node (lf 12416639129) (lf 6272523563778688778248) (lf 12416639129) (lf 12416639129)) (lf 1826971) (lf 3375405)) (node (node (lf 14295408787) (lf 8264979114614571089974) (lf 14295408787) (lf 14295408787)) (node (lf 1630403) (lf 828739301277106188) (lf 1630403) (lf 1630403)) (lf 7449944167) (lf 3383707)) (node (node (lf 10551960965571011592206) (lf 131956429291616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114947084) (lf 129753110380604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192058063) (lf 116561118781524)) (node (node (lf 499755) (lf 140751649538068) (lf 499755) (lf 499755)) (node (lf 102762089264516544363790356) (lf 7674728341350577111096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445854497302006923448) (lf 9150422813661565763608))) (node (node (node (lf 900812294652502150) (lf 1008918477992099916) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 136902151184537) (lf 747672308961034248) (lf 136902151184537) (lf 136902151184537)) (lf 1827023) (lf 3260741)) (node (node (lf 10671562903) (lf 1080987068085829686) (lf 10671562903) (lf 10671562903)) (node (lf 8412670170696942895236) (lf 936836692953399310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621353597059760200) (lf 131952335323160)) (node (node (lf 123705863954585) (lf 131955086573644) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695823) (lf 1062939679261163556) (lf 1695823) (lf 1695823)) (lf 1085498367919587536) (lf 112163273293900)) (node (node (lf 7315169293) (lf 1062972118612672548) (lf 7315169293) (lf 7315169293)) (node (lf 1777875) (lf 140751447654460) (lf 1777875) (lf 1777875)) (lf 16779215084) (lf 1080980469002698776)))) (node (node (node (node (lf 1335435) (lf 16107421726) (lf 1335435) (lf 1335435)) (node (lf 16443187349) (lf 116010422599730) (lf 16443187349) (lf 16443187349)) (lf 6510288969) (lf 3318163)) (node (node (lf 5301854223) (lf 136351925076026) (lf 5301854223) (lf 5301854223)) (node (lf 9224227823600260169882) (lf 1152999579327774732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 106994141370981130044981282) (lf 3408225)) (node (node (lf 119309428007049) (lf 927843786276061242) (lf 119309428007049) (lf 119309428007049)) (node (lf 99135754527527676485877768) (lf 855765297222090772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150634525732254580904) (lf 1597632)) (node (node (lf 1324114369164140578) (lf 140751649439752) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5436465225) (lf 1044928579018129450) (lf 5436465225) (lf 5436465225)) (lf 16712114405) (lf 1080950782188306456))) (node (node (node (lf 13221666949) (lf 7822347315643144585246) (lf 13221666949) (lf 13221666949)) (node (lf 135802505322675) (lf 17181597756) (lf 135802505322675) (lf 135802505322675)) (lf 9150593986187708924056) (lf 3440927)) (node (node (lf 12013707411) (lf 16107864148) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389089) (lf 747674507984289804) (lf 106115691389089) (lf 106115691389089)) (lf 7315693637) (lf 3482023)) (node (node (lf 12550627475) (lf 1008918479602712652) (lf 12550627475) (lf 12550627475)) (node (lf 5302231115) (lf 936842191719497770) (lf 5302231115) (lf 5302231115)) (lf 16175177963) (lf 131953610481718)) (node (node (lf 1044936279962468516) (lf 1098994316951322636) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1008921229322191048) (lf 1153051258388316202) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2039929) (lf 16107372568))) (node (node (node (lf 4899151881) (lf 900822191330361402) (lf 4899151881) (lf 4899151881)) (node (lf 136902151184567) (lf 1152998479547695112) (lf 136902151184567) (lf 136902151184567)) (lf 2056395) (lf 3424567)) (node (node (lf 10268876933) (lf 918839889314283574) (lf 10268876933) (lf 10268876933)) (node (lf 55531042086981) (lf 936825693676208140) (lf 55531042086981) (lf 55531042086981)) (lf 16040927463) (lf 3506559)) (node (node (lf 86441664369572064459407374) (lf 1080976074177347656) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912724082829) (lf 1044949473497514064) (lf 114912724082829) (lf 114912724082829)) (lf 131407344877774) (lf 16107700387)) (node (node (lf 2885984269) (lf 14966587452) (lf 2885984269) (lf 2885984269)) (node (lf 972894631594852500) (lf 882809985133166652) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056435) (lf 954868684320047128))) (node (node (node (lf 10403029131) (lf 136355549347960) (lf 10403029131) (lf 10403029131)) (node (lf 34638710399027) (lf 1153014972222357512) (lf 34638710399027) (lf 34638710399027)) (lf 12986944728738600517712) (lf 3391821)) (node (node (lf 12282159251) (lf 900825491073204282) (lf 12282159251) (lf 12282159251)) (node (lf 4899528711) (lf 765690006005432334) (lf 4899528711) (lf 4899528711)) (lf 136904835915977) (lf 13087522846)) (node (node (lf 123708011454617) (lf 954876379156611150) (lf 123708011454617) (lf 123708011454617)) (node (lf 100949364644900102929465358) (lf 1153051257985663012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986896947) (lf 1117009268907638868)) (node (node (lf 11289668611578869858322) (lf 116009617293350) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777815) (lf 1071986461069115452) (lf 1777815) (lf 1777815)) (lf 14093884496544365527102) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900812295054622750) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824083) (lf 116009885728810) (lf 12550824083) (lf 12550824083)) (node (lf 2023647) (lf 7674728344649111994430) (lf 2023647) (lf 2023647)) (lf 17248952513)) (node (node (lf 11476885643) (lf 112162400469046) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550600218) (lf 1062924286098374664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709622460577) (lf 3440975)) (node (node (lf 13745439023113) (lf 1116998273187381306) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843527) (lf 1044913185855340558) (lf 15503843527) (lf 15503843527)) (lf 132506789388457) (lf 900827138461597726)) (node (node (lf 417827) (lf 9150593983432754987092) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1044926379994873894) (lf 131405532717199) (lf 131405532717199)) (lf 16846315699) (lf 1117015865977405536))) (node (node (node (lf 1409359877) (lf 7822239229252087496734) (lf 1409359877) (lf 1409359877)) (node (lf 134152767963284) (lf 116011630624828) (lf 134152767963284) (lf 134152767963284)) (lf 8120901657) (lf 3277077)) (node (node (lf 113260302033030) (lf 15033958496) (lf 113260302033030) (lf 113260302033030)) (node (lf 69823216705567) (lf 765699906978791436) (lf 69823216705567) (lf 69823216705567)) (lf 1925351) (lf 3539297)) (node (node (lf 7969822190145161576584) (lf 1117024661466447930) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 119310502109321) (lf 140747420958740) (lf 119310502109321) (lf 119310502109321)) (lf 16846266603) (lf 15033983072)) (node (node (lf 127005875298439) (lf 950350790235832332) (lf 127005875298439) (lf 127005875298439)) (node (lf 6510223433) (lf 8707718980185845383210) (lf 6510223433) (lf 6510223433)) (lf 8523817079) (lf 954855490180513816))) (node (node (node (lf 4764852231) (lf 131951999565854) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651826838) (lf 1062965523690389572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1007699) (lf 3162407)) (node (node (lf 46730922074117) (lf 15033417824) (lf 46730922074117) (lf 46730922074117)) (node (lf 140750441922744) (lf 7674611223571009454092) (lf 140750441922744) (lf 140750441922744)) (lf 15638241445) (lf 3424633)) (node (node (lf 10805747853) (lf 1008919579114340430) (lf 10805747853) (lf 10805747853)) (node (lf 13758980235) (lf 140749435043890) (lf 13758980235) (lf 13758980235)) (lf 16175177933) (lf 900827140340645946)) (node (node (lf 10994736881380117200906) (lf 116008006680590) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 696403) (lf 140749434224690) (lf 696403) (lf 696403)) (lf 13872496543863466033208) (lf 7600878297068635340824))) (node (node (node (lf 92919001325701) (lf 112163072311372) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953526425) (lf 87970057519112) (lf 12953526425) (lf 12953526425)) (lf 6510321741) (lf 3391803)) (node (node (lf 2080579607) (lf 1080973873946099766) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 8707718963693170966540) (lf 117111747322053) (lf 117111747322053)) (lf 16040911047) (lf 878301993096364056)) (node (node (lf 8191210140627843104918) (lf 1008916276150272072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724033677) (lf 8560054952304818077732) (lf 114912724033677) (lf 114912724033677)) (lf 132507192074449) (lf 918844288233209928)) (node (node (lf 303117) (lf 950352990869733412) (lf 303117) (lf 303117)) (node (lf 974937) (lf 1044942872669356092) (lf 974937) (lf 974937)) (lf 17249034485) (lf 8265042148516679974936)))) (node (node (node (node (lf 1335429) (lf 1116985077168799774) (lf 1335429) (lf 1335429)) (node (lf 12416606357) (lf 950367284923760682) (lf 12416606357) (lf 12416606357)) (node (lf 2023575) (lf 1153035866970128452) (lf 2023575) (lf 2023575)) (lf 141303956119745)) (node (node (lf 5167489029) (lf 136351656640566) (lf 5167489029) (lf 5167489029)) (node (lf 102816351084699) (lf 7674701293364533772296) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976446263456) (lf 3539285)) (node (node (lf 10330573028832560988180) (lf 1080973874214535226) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729259986953) (lf 1153029266276384782) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803273) (lf 131952335372318)) (node (node (lf 1466531) (lf 1117009264277127252) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 8707664936990316838954) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306045013) (lf 136352529105016))) (node (node (node (lf 10000343173) (lf 131954281529374) (lf 10000343173) (lf 10000343173)) (node (lf 34638441930791) (lf 127558314950716) (lf 34638441930791) (lf 34638441930791)) (lf 14564368537) (lf 3375385)) (node (node (lf 106505) (lf 16107765832) (lf 106505) (lf 106505)) (node (lf 106115691405471) (lf 6789140486433576091660) (lf 106115691405471) (lf 106115691405471)) (lf 1925315) (lf 3211625)) (node (node (lf 1302683) (lf 954873085050912840) (lf 1302683) (lf 1302683)) (node (lf 128107668906121) (lf 140748495519780) (lf 128107668906121) (lf 128107668906121)) (lf 16040943819) (lf 837769597188259894)) (node (node (lf 92919941079177) (lf 950360685840629772) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573321) (lf 8560226092389193351210) (lf 123709085573321) (lf 123709085573321)) (lf 8523800631) (lf 92369178312728))) (node (node (node (lf 13355786375) (lf 15033761888) (lf 13355786375) (lf 13355786375)) (node (lf 1405189058262908952) (lf 140753327874156) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 1007643) (lf 3309863)) (node (node (lf 10268876947) (lf 864793395250806838) (lf 10268876947) (lf 10268876947)) (node (lf 565315) (lf 1153014972490792972) (lf 565315) (lf 565315)) (lf 16443547845) (lf 3219847)) (node (node (lf 10335977612) (lf 131955623985236) (lf 10335977612) (lf 10335977612)) (node (lf 8634004080183119200394) (lf 107762877497404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1648386740300103782) (lf 131954483085370)) (node (node (lf 1053944578863022218) (lf 950352989795991572) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728659) (lf 1062950674377441336) (lf 1728659) (lf 1728659)) (lf 9445854497302812360888) (lf 864793393237540888))) (node (node (node (lf 756688309476966532) (lf 136352328122488) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16711622809) (lf 738665109706276872) (lf 16711622809) (lf 16711622809)) (lf 1040479) (lf 3350935)) (node (node (lf 3691241495) (lf 1080980471015964726) (lf 3691241495) (lf 3691241495)) (node (lf 8412670172896167502018) (lf 1153051256375050252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 107215269855256)) (node (node (lf 12953329823) (lf 954875279644983372) (lf 12953329823) (lf 12953329823)) (node (lf 936861435992506508) (lf 855774093315112996) (lf 936861435992506508) (lf 936861435992506508)) (lf 141303419347153) (lf 954875284275494988)) (node (node (lf 892941) (lf 950373881590972452) (lf 892941) (lf 892941)) (node (lf 581655) (lf 1044949469739221052) (lf 581655) (lf 581655)) (lf 140754267570412) (lf 1080976070956122136)))) (node (node (node (node (lf 1335431) (lf 109961766567966) (lf 1335431) (lf 1335431)) (node (lf 16443138197) (lf 1062965521945559082) (lf 16443138197) (lf 16443138197)) (lf 5973385289) (lf 3252619)) (node (node (lf 112159649513604) (lf 116560715481146) (lf 112159649513604) (lf 112159649513604)) (node (lf 1126004372998078618) (lf 720654015100207116) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 942181) (lf 3490139)) (node (node (lf 101715094462601) (lf 918836587021303866) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729796874249) (lf 8707628896098669903892) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579048063176) (lf 107214598897718)) (node (node (lf 15369314469) (lf 116007604027400) (lf 15369314469) (lf 15369314469)) (node (lf 53331750412365) (lf 855777391849996330) (lf 53331750412365) (lf 53331750412365)) (lf 16443662549) (lf 6862900447727854010392))) (node (node (node (lf 11074117765) (lf 900806795349000222) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 129757338239036) (lf 135802102669479) (lf 135802102669479)) (lf 16711885001) (lf 3522841)) (node (node (lf 3422724115) (lf 13691240524) (lf 3422724115) (lf 3422724115)) (node (lf 105565935583390) (lf 8707601870102859120652) (lf 105565935583390) (lf 105565935583390)) (lf 7315726437) (lf 3244397)) (node (node (lf 10671579283) (lf 109964048711752) (lf 10671579283) (lf 10671579283)) (node (lf 8560262138234951729288) (lf 828755800662409258) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610) (lf 900827140072210486)) (node (node (lf 128105521160357) (lf 950367282910494732) (lf 128105521160357) (lf 128105521160357)) (node (lf 132505178579145) (lf 8707908131370195288106) (lf 132505178579145) (lf 132505178579145)) (lf 16577880247) (lf 112160387203096))) (node (node (node (lf 7305658333200028598407) (lf 105565331456054) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711622839) (lf 630578718649188360) (lf 16711622839) (lf 16711622839)) (lf 1728715) (lf 3162419)) (node (node (lf 10268876933) (lf 1080966177364590646) (lf 10268876933) (lf 10268876933)) (node (lf 1663171) (lf 8707691942095406694412) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 3408255)) (node (node (lf 10551960982613777399830) (lf 136355549544568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827939109294114897932) (lf 17181179964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131957436268774) (lf 116561320345684)) (node (node (lf 352269) (lf 116009886548010) (lf 352269) (lf 352269)) (node (lf 102762974726248130400632852) (lf 1153029269094957112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854496202495295672) (lf 900825488791502872))) (node (node (node (lf 900812294652502148) (lf 131956429095008) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 136901614182553) (lf 765686707470549000) (lf 136901614182553) (lf 136901614182553)) (lf 1826975) (lf 3342661)) (node (node (lf 10268893319) (lf 9150593966940080570422) (lf 10268893319) (lf 10268893319)) (node (lf 8412670172895966150788) (lf 1062937482520002574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803303) (lf 131954482806808)) (node (node (lf 12953329817) (lf 8265096221399022469198) (lf 12953329817) (lf 12953329817)) (node (lf 61028331806735) (lf 1098968476816998436) (lf 61028331806735) (lf 61028331806735)) (lf 1153054011731804368) (lf 1008922877850550356)) (node (node (lf 7315365901) (lf 140751649669156) (lf 7315365901) (lf 7315365901)) (node (lf 1827033) (lf 1062977062656868412) (lf 1827033) (lf 1827033)) (lf 17181868268) (lf 9150539907251877609496)))) (node (node (node (node (lf 1597579) (lf 136350046027806) (lf 1597579) (lf 1597579)) (node (lf 16443023509) (lf 1062965522482430002) (lf 16443023509) (lf 16443023509)) (lf 8120967257) (lf 3547567)) (node (node (lf 86871016292486) (lf 12483280954) (lf 86871016292486) (lf 86871016292486)) (node (lf 21206900794) (lf 6272559594774731063308) (lf 21206900794) (lf 21206900794)) (lf 1892581) (lf 3440993)) (node (node (lf 6789122479188201341064) (lf 8265096210403906191418) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99135754527527676485861384) (lf 882786895388966932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1925227) (lf 13423370312)) (node (node (lf 1324114368157466630) (lf 950337596096102412) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6510223439) (lf 1062942977796046890) (lf 6510223439) (lf 6510223439)) (lf 2007269) (lf 711652312464211992))) (node (node (node (lf 13221798021) (lf 8265096195010743402526) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 17181696060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761931) (lf 3473695)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (node (lf 141300197744825) (lf 6789167508031340363788) (lf 141300197744825) (lf 141300197744825)) (lf 7852564549) (lf 3178869)) (node (node (lf 12550627467) (lf 131955087114316) (lf 12550627467) (lf 12550627467)) (node (lf 7181279307) (lf 1044928582776586282) (lf 7181279307) (lf 7181279307)) (lf 132507057873101) (lf 131954483052598)) (node (node (lf 1044928033423917192) (lf 140751649472524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080978823360118984) (lf 1153055656434892842) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 66528440295481) (lf 136349643374616))) (node (node (node (lf 9740205143286557491204) (lf 1008908582387449914) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107875993) (lf 720654014831771656) (lf 101717107875993) (lf 101717107875993)) (lf 1663131) (lf 3506487)) (node (node (lf 1220741) (lf 927847088569040950) (lf 1220741) (lf 1220741)) (node (lf 46734412128261) (lf 1044912086343712780) (lf 46734412128261) (lf 46734412128261)) (lf 16577798375) (lf 3539327)) (node (node (lf 88521357615247) (lf 1080977173688991816) (lf 88521357615247) (lf 88521357615247)) (node (lf 130305886871749) (lf 140751448309840) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107241) (lf 16107700291)) (node (node (lf 7315218469) (lf 116012436684880) (lf 7315218469) (lf 7315218469)) (node (lf 1098997070630109332) (lf 1062953972912341052) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2056427) (lf 131954281480216))) (node (node (node (lf 11476770955) (lf 16107503742) (lf 11476770955) (lf 11476770955)) (node (lf 34638710399019) (lf 1153022668803866632) (lf 34638710399019) (lf 34638710399019)) (lf 1585320401457348696) (lf 3457357)) (node (node (lf 10671546503) (lf 918839889582719034) (lf 10671546503) (lf 10671546503)) (node (lf 98531217785703672605851654) (lf 7010528438015769264142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835915945) (lf 819744752982736926)) (node (node (lf 1008911880453079192) (lf 1080987069696442446) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100949364644900102929432590) (lf 765703200144965670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577896691) (lf 116559172321364)) (node (node (lf 11289920813158002606098) (lf 1062965521677123622) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728711) (lf 1099008059235991612) (lf 1728711) (lf 1728711)) (lf 17249018097) (lf 1008889887871205400))))) (node (node (node (node (node (lf 1106053) (lf 954855490583167006) (lf 1106053) (lf 1106053)) (node (lf 16308986035) (lf 122606955495466) (lf 16308986035) (lf 16308986035)) (node (lf 1826967) (lf 8560172060188781084734) (lf 1826967) (lf 1826967)) (lf 17248821441)) (node (node (lf 13624500363) (lf 116560447045686) (lf 13624500363) (lf 13624500363)) (node (lf 105015911276715) (lf 1071931485487333384) (lf 105015911276715) (lf 105015911276715)) (lf 141302345441441) (lf 3457359)) (node (node (lf 31337759301653) (lf 105565599547450) (lf 31337759301653) (lf 31337759301653)) (node (lf 13893165191) (lf 1062927584633257998) (lf 13893165191) (lf 13893165191)) (lf 136904835899593) (lf 918841536971112478)) (node (node (lf 1351843) (lf 1008922873220038740) (lf 1351843) (lf 1351843)) (node (lf 8781650092566125297862) (lf 1062940778772791334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056519836713138) (lf 123158389571680))) (node (node (node (lf 4630585349) (lf 819742002056183838) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 116012436029500) (lf 1499191) (lf 1499191)) (lf 15101272277) (lf 3293461)) (node (node (lf 122893) (lf 1966272) (lf 122893) (lf 122893)) (node (lf 69823216672799) (lf 87970325954572) (lf 69823216672799) (lf 69823216672799)) (lf 1990887) (lf 3195235)) (node (node (lf 7969822190145161560200) (lf 131953878614074) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 128106595131529) (lf 765702107344224292) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091) (lf 1966275)) (node (node (lf 1035920284480454790) (lf 950352989259120652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858317001) (lf 7674728333653995716650) (lf 114912858317001) (lf 114912858317001)) (lf 8121147447) (lf 1008898685709058072))) (node (node (node (lf 9597689991) (lf 12483625018) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 1062977069569114216) (lf 1515577) (lf 1515577)) (lf 679963) (lf 3211559)) (node (node (lf 1243006692703223812) (lf 16644964472) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1153027620231119008) (lf 8560054939110678544396) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16443613413) (lf 3449251)) (node (node (lf 87971266199692) (lf 131955221332046) (lf 87971266199692) (lf 87971266199692)) (node (lf 15772278987) (lf 101165807665208) (lf 15772278987) (lf 15772278987)) (lf 15906676941) (lf 918841538850160698)) (node (node (lf 102266058326154) (lf 1004417075643023374) (lf 102266058326154) (lf 102266058326154)) (node (lf 1745107) (lf 8707718984583891894322) (lf 1745107) (lf 1745107)) (lf 13872496543862660726840) (lf 7822239225953552613400))) (node (node (node (lf 110511187370117) (lf 113262583939150) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711688377) (lf 1062937482117349384) (lf 16711688377) (lf 16711688377)) (lf 6241820749) (lf 3506491)) (node (node (lf 3691192343) (lf 900819989488533558) (lf 3691192343) (lf 3691192343)) (node (lf 125907840344261) (lf 7674728317161321299980) (lf 125907840344261) (lf 125907840344261)) (lf 16040911015) (lf 878304192119652376)) (node (node (lf 8191210140627843104910) (lf 1117024662405972040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 130306155323533) (lf 8707628904894762926116) (lf 130306155323533) (lf 130306155323533)) (lf 141303419363537) (lf 954873085252239432)) (node (node (lf 892965) (lf 1004396186398179364) (lf 892965) (lf 892965)) (node (lf 729111) (lf 1062957271447273532) (lf 729111) (lf 729111)) (lf 17249034477) (lf 1080973871932833816)))) (node (node (node (node (lf 1597573) (lf 100066161770526) (lf 1597573) (lf 1597573)) (node (lf 16443187379) (lf 950373881993625642) (lf 16443187379) (lf 16443187379)) (node (lf 9076798002143725928598) (lf 1153049061915164752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303419248833)) (node (node (lf 630797) (lf 12214845494) (lf 630797) (lf 630797)) (node (lf 138001260109995) (lf 8560145008904202862600) (lf 138001260109995) (lf 138001260109995)) (lf 1153045214564909216) (lf 3359063)) (node (node (lf 84628054252196339615170568) (lf 900822188511789114) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 57729796874309) (lf 765699907515662356) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803241) (lf 131954482855966)) (node (node (lf 1351717) (lf 131956428750944) (lf 1351717) (lf 1351717)) (node (lf 8781650092016033906830) (lf 828755793951522858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1675403390463279188) (lf 756691609017630744))) (node (node (node (lf 11074084997) (lf 105563720499230) (lf 11074084997) (lf 11074084997)) (node (lf 34638441930775) (lf 129749620514876) (lf 34638441930775) (lf 34638441930775)) (lf 15101272265) (lf 3408153)) (node (node (lf 663565) (lf 13422805064) (lf 663565) (lf 663565)) (node (lf 106115691372703) (lf 738667308729532428) (lf 106115691372703) (lf 106115691372703)) (lf 1925283) (lf 3260777)) (node (node (lf 1269907) (lf 1008916280579457096) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769540) (lf 765703206855852070) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787) (lf 878304194132918326)) (node (node (lf 128104447402149) (lf 116007872462860) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595529) (lf 8707800044979138199594) (lf 132505178595529) (lf 132505178595529)) (lf 16712130803) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 1966248) (lf 10134610055) (lf 10134610055)) (node (lf 12953526455) (lf 5239505895649074839560) (lf 12953526455) (lf 12953526455)) (lf 104576584825608356753915930) (lf 3326247)) (node (node (lf 10268876947) (lf 7600896327959819272246) (lf 10268876947) (lf 10268876947)) (node (lf 581699) (lf 801717703512834060) (lf 581699) (lf 581699)) (lf 16443547813) (lf 3416479)) (node (node (lf 10738630796) (lf 1117009268706312276) (lf 10738630796) (lf 10738630796)) (node (lf 1679437) (lf 114359947362364) (lf 1679437) (lf 1679437)) (lf 1648378493627318350) (lf 109964250579016)) (node (node (lf 1053944578863022218) (lf 116008409333780) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135043605) (lf 140749836877880) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812229816) (lf 8264979098121896673304))) (node (node (node (lf 900803497552822404) (lf 1008916278968844360) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115288604825) (lf 7674584199774221926408) (lf 106115288604825) (lf 106115288604825)) (lf 778271) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 9150539923744552026166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7822338331541218279556) (lf 765699907113009166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 918841536568459288)) (node (node (lf 15100813471) (lf 1080987069562224716) (lf 15100813471) (lf 15100813471)) (node (lf 1062963875027697804) (lf 936838887815741476) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303419314385) (lf 1008918479804039244)) (node (node (lf 4093943821) (lf 1004417077119418404) (lf 4093943821) (lf 4093943821)) (node (lf 974871) (lf 1062963868517138492) (lf 974871) (lf 974871)) (lf 17181917428) (lf 1080977170467766296)))) (node (node (node (node (lf 1597575) (lf 116558836432926) (lf 1597575) (lf 1597575)) (node (lf 12416491669) (lf 1098994318964588586) (lf 12416491669) (lf 12416491669)) (lf 8120901717) (lf 3260675)) (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (node (lf 1126004372998013082) (lf 639588116927201292) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 942183) (lf 3318163)) (node (node (lf 101715631349897) (lf 7822347331036307374138) (lf 101715631349897) (lf 101715631349897)) (node (lf 99135754527527676485877828) (lf 1153014973027663892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063144) (lf 13087719478)) (node (node (lf 1026913085091496068) (lf 122604673794056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465229) (lf 882798990016872490) (lf 5436465229) (lf 5436465229)) (lf 16712114389) (lf 7379409281792660979736))) (node (node (node (lf 13221601413) (lf 8265060166213724373022) (lf 13221601413) (lf 13221601413)) (node (lf 105015642841255) (lf 130856044576828) (lf 105015642841255) (lf 105015642841255)) (lf 14564270233) (lf 3359007)) (node (node (lf 10134659219) (lf 16107814990) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550622) (lf 9002749775282748817420) (lf 105565935550622) (lf 105565935550622)) (lf 7852597349) (lf 3285391)) (node (node (lf 10671579275) (lf 927853686309896268) (lf 10671579275) (lf 10671579275)) (node (lf 8560262142083443769480) (lf 93469226270762) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941613) (lf 918841538581725238)) (node (node (lf 128104447385737) (lf 1044951121422778380) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353741) (lf 1153049059365027882) (lf 132506252353741) (lf 132506252353741)) (lf 16577781943) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 1116992774421282870) (lf 1122313) (lf 1122313)) (node (lf 106115288719529) (lf 7674476113383164837896) (lf 106115288719529) (lf 106115288719529)) (lf 2056403) (lf 3195187)) (node (node (lf 1253525) (lf 837769594705231926) (lf 1253525) (lf 1253525)) (node (lf 1613893) (lf 855760899175579660) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3441023)) (node (node (lf 10551960982613777399822) (lf 16107700350) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912724082885) (lf 140750240350270) (lf 114912724082885) (lf 114912724082885)) (lf 131957436268750) (lf 123158390112352)) (node (node (lf 892971) (lf 122606956314666) (lf 892971) (lf 892971)) (node (lf 134704470204565) (lf 1153035866164822072) (lf 134704470204565) (lf 134704470204565)) (lf 2056315) (lf 918839887301017624))) (node (node (node (lf 2885804043) (lf 1117015864165466208) (lf 2885804043) (lf 2885804043)) (node (lf 9150449853405433495704) (lf 7674611221371986198536) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1843297) (lf 3162439)) (node (node (lf 12282175639) (lf 1008906380545622070) (lf 12282175639) (lf 12282175639)) (node (lf 5302198343) (lf 140748226936846) (lf 5302198343) (lf 5302198343)) (lf 132506789404873) (lf 1116999920173121560)) (node (node (lf 15100813465) (lf 1080980472626577486) (lf 15100813465) (lf 15100813465)) (node (lf 61028197523471) (lf 140748494700580) (lf 61028197523471) (lf 61028197523471)) (lf 1153054011597586640) (lf 131955624009812)) (node (node (lf 11068532865973654683660) (lf 140752454975524) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1777863) (lf 1071984262045827132) (lf 1777863) (lf 1777863)) (lf 14093884496544902529118) (lf 954846692342661144)))) (node (node (node (node (lf 1597587) (lf 10604232734) (lf 1597587) (lf 1597587)) (node (lf 101167016476820) (lf 116010825252920) (lf 101167016476820) (lf 101167016476820)) (lf 6510288921) (lf 3326217)) (node (node (lf 927828394254614662) (lf 13423345736) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1564735) (lf 666609714691473420) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3473761)) (node (node (lf 7969714099905612644488) (lf 9150539925943575281722) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 114912455614601) (lf 936830091722719252) (lf 114912455614601) (lf 114912455614601)) (lf 7449976939) (lf 13691805772)) (node (node (lf 10847144912192639614982) (lf 122606285062156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395977) (lf 1071950177185005610) (lf 53331750395977) (lf 53331750395977)) (lf 2007253) (lf 837761899868667928))) (node (node (node (lf 1105927) (lf 1080980469405351966) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 1062965523287736382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1007709) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 14228111444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744801) (lf 765688906493804556) (lf 141300197744801) (lf 141300197744801)) (lf 15906709733) (lf 3277173)) (node (node (lf 10805797013) (lf 1117004870659801164) (lf 10805797013) (lf 10805797013)) (node (lf 5167996939) (lf 1062942981286101034) (lf 5167996939) (lf 5167996939)) (lf 15906726093) (lf 107214598553654)) (node (node (lf 1044936279962468488) (lf 140752454778892) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1080987069898670284) (lf 855781789896507442) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 66528306077753) (lf 10201579544))) (node (node (node (lf 92919001325703) (lf 1116994973444538426) (lf 92919001325703) (lf 92919001325703)) (node (lf 136901614297257) (lf 639585917903945736) (lf 136901614297257) (lf 136901614297257)) (lf 2056347) (lf 3178809)) (node (node (lf 14295408773) (lf 954868686333313078) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1062926485121630220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 878288798956634136)) (node (node (lf 105014166282383) (lf 927851482857455688) (lf 105014166282383) (lf 105014166282383)) (node (lf 112713566560397) (lf 140753327358060) (lf 112713566560397) (lf 112713566560397)) (lf 141303419363565) (lf 16107724992)) (node (node (lf 4093992973) (lf 122609506451536) (lf 4093992973) (lf 4093992973)) (node (lf 1098995421161226388) (lf 1098982770468175932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056379) (lf 1116998270905679896))) (node (node (node (lf 13624254603) (lf 136350717165688) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 882780298319200264) (lf 33539064487979) (lf 33539064487979)) (lf 1585320401457348688) (lf 3539277)) (node (node (lf 12282224791) (lf 927847088837476410) (lf 12282224791) (lf 12282224791)) (node (lf 13893181639) (lf 7674611224670521081870) (lf 13893181639) (lf 13893181639)) (lf 128108608430249) (lf 878301993499017246)) (node (node (lf 303139) (lf 1117024662808625230) (lf 303139) (lf 303139)) (node (lf 114912858300559) (lf 7674611237864660615206) (lf 114912858300559) (lf 114912858300559)) (lf 16846332147) (lf 116561319805012)) (node (node (lf 12550856883) (lf 1071972720931880998) (lf 12550856883) (lf 12550856883)) (node (lf 2023635) (lf 140753326932028) (lf 2023635) (lf 2023635)) (lf 17249018081) (lf 1117024659184746520))))) (node (node (node (node (node (lf 1138821) (lf 1008898686111711262) (lf 1138821) (lf 1138821)) (node (lf 8929061901273685835922) (lf 950363986388828202) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023623) (lf 8560226103384309628990) (lf 2023623) (lf 2023623)) (lf 141303956250849)) (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (node (lf 105015911211163) (lf 140746615652360) (lf 105015911211163) (lf 105015911211163)) (lf 141302345375905) (lf 3375445)) (node (node (lf 31337759285257) (lf 7600959380553625829434) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503777927) (lf 140747018305550) (lf 15503777927) (lf 15503777927)) (lf 136904835899561) (lf 954870333990141982)) (node (node (lf 1368227) (lf 1117024663211278420) (lf 1368227) (lf 1368227)) (node (lf 8191291231262545068174) (lf 140748628918310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157) (lf 136355549569144))) (node (node (node (lf 4630683653) (lf 864793393640194078) (lf 4630683653) (lf 4630683653)) (node (lf 34638441930803) (lf 122609505796156) (lf 34638441930803) (lf 34638441930803)) (lf 14564368585) (lf 3326229)) (node (node (lf 122889) (lf 16644571256) (lf 122889) (lf 122889)) (node (lf 1432179320012849182) (lf 1062937482385784844) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1892547) (lf 3309923)) (node (node (lf 1269787) (lf 918844288031883336) (lf 1269787) (lf 1269787)) (node (lf 119311039013001) (lf 90170691387428) (lf 119311039013001) (lf 119311039013001)) (lf 15906726059) (lf 16644595832)) (node (node (lf 8486322021408760414342) (lf 1004396184787566604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085573325) (lf 8707746001783609655338) (lf 123709085573325) (lf 123709085573325)) (lf 8523800691) (lf 131952670867480))) (node (node (node (lf 10134560903) (lf 1573032) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136281) (lf 1071986467847127148) (lf 66524279136281) (lf 66524279136281)) (lf 1007691) (lf 3227943)) (node (node (lf 1243039678052057092) (lf 1966206) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140750441922720) (lf 8707628891700623392780) (lf 140750441922720) (lf 140750441922720)) (lf 15906676933) (lf 3506553)) (node (node (lf 10738679956) (lf 1117005970171428942) (lf 10738679956) (lf 10738679956)) (node (lf 13893197963) (lf 936849888300892216) (lf 13893197963) (lf 13893197963)) (lf 1080994218402152652) (lf 954870335869190202)) (node (node (lf 128655344099490) (lf 1062965520066510862) (lf 128655344099490) (lf 128655344099490)) (node (lf 1728707) (lf 855785088431390776) (lf 1728707) (lf 1728707)) (lf 141303956283625) (lf 1080963976328036376))) (node (node (node (lf 110512261111941) (lf 123158188589152) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524441) (lf 140748226887688) (lf 12416524441) (lf 12416524441)) (lf 794719) (lf 3195197)) (node (node (lf 2080563219) (lf 8265060179407863906358) (lf 2080563219) (lf 2080563219)) (node (lf 117111478853765) (lf 8560226075896518934540) (lf 117111478853765) (lf 117111478853765)) (lf 16577781927) (lf 105563317100568)) (node (node (lf 8191210140077751713934) (lf 131954818138184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130305886822541) (lf 1153014974101405732) (lf 130305886822541) (lf 130305886822541)) (lf 141303419347177) (lf 1117002671837872200)) (node (node (lf 499725) (lf 116009483075620) (lf 499725) (lf 499725)) (node (lf 680007) (lf 1071964470836232252) (lf 680007) (lf 680007)) (lf 16846332141) (lf 9150485864056349065240)))) (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (node (lf 12013838485) (lf 1004417077522071594) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 1153051260938453072) (lf 1777753) (lf 1777753)) (lf 1157561459784024256)) (node (node (lf 13758472331) (lf 12886425658) (lf 13758472331) (lf 13758472331)) (node (lf 855786745484361882) (lf 1153025967338799112) (lf 855786745484361882) (lf 855786745484361882)) (lf 1153045214564843680) (lf 3424599)) (node (node (lf 10330573028832560988168) (lf 8265060181606887161914) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 44535120437257) (lf 747678906030800916) (lf 44535120437257) (lf 44535120437257)) (lf 132506789159081) (lf 1116999920575774750)) (node (node (lf 1315106069256880132) (lf 136355549003896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1712209) (lf 7674674290458467172394) (lf 1712209) (lf 1712209)) (lf 1675405039932047444) (lf 86871619387416))) (node (node (node (lf 13221568645) (lf 8265042151815214858270) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855638) (lf 129756532932668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16711950553) (lf 3424537)) (node (node (lf 663561) (lf 116561923440716) (lf 663561) (lf 663561)) (node (lf 105565935583414) (lf 7674584201973245181964) (lf 105565935583414) (lf 105565935583414)) (lf 1990851) (lf 3342697)) (node (node (lf 1269899) (lf 131954818678856) (lf 1269899) (lf 1269899)) (node (lf 7969930299079227113608) (lf 91270203015206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846250155) (lf 105565331415094)) (node (node (lf 101716168335497) (lf 122604942229516) (lf 101716168335497) (lf 101716168335497)) (node (lf 132506252353743) (lf 9002947950159027896362) (lf 132506252353743) (lf 132506252353743)) (lf 16712130791) (lf 102264782405656))) (node (node (node (lf 11208351879) (lf 1376382) (lf 11208351879) (lf 11208351879)) (node (lf 12416639145) (lf 720652915320127496) (lf 12416639145) (lf 12416639145)) (lf 2056415) (lf 3195179)) (node (node (lf 1220755) (lf 7822257256844736544822) (lf 1220755) (lf 1220755)) (node (lf 1614019) (lf 8707664920497642422284) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3359103)) (node (node (lf 1302559) (lf 116561118478420) (lf 1302559) (lf 1302559)) (node (lf 100344237589254090412032012) (lf 127554087092284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507192090831) (lf 112163273834572)) (node (node (lf 352293) (lf 1062965520469164052) (lf 352293) (lf 352293)) (node (lf 102762974726248130400632900) (lf 1153025970560024632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9187586568371679461560) (lf 1080966175351324696))) (node (node (node (lf 900812293645844612) (lf 109962438099016) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136902151184553) (lf 8707601867903835865096) (lf 136902151184553) (lf 136902151184553)) (lf 1843423) (lf 3195205)) (node (node (lf 10268893331) (lf 954863185017077814) (lf 10268893331) (lf 10268893331)) (node (lf 8412634141899923931268) (lf 828750301896310798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621361843598311524) (lf 1008913529116033048)) (node (node (lf 106113677910169) (lf 1008918475173527628) (lf 106113677910169) (lf 106113677910169)) (node (lf 1062962225558880396) (lf 1044925280483246116) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153054011731837160) (lf 1117004870861127756)) (node (node (lf 7315365925) (lf 1062965521542905892) (lf 7315365925) (lf 7315365925)) (node (lf 103367511432038938879508502) (lf 1098992666072973372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17181917420) (lf 8265096191712208519192)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (node (lf 16443187365) (lf 140751649718314) (lf 16443187365) (lf 16443187365)) (lf 5973385241) (lf 3293443)) (node (node (lf 5301723147) (lf 16107651130) (lf 5301723147) (lf 5301723147)) (node (lf 1126002723126591642) (lf 7674485122781442850828) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 942187) (lf 3375457)) (node (node (lf 119307817394313) (lf 1080977172749467706) (lf 119307817394313) (lf 119307817394313)) (node (lf 99135164195684672269221896) (lf 1153022669609173012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8855486620552901755048) (lf 13087752250)) (node (node (lf 1368103) (lf 1062965519663857672) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 936842186350624810) (lf 53331750412361) (lf 53331750412361)) (lf 2040053) (lf 7822131139562495524888))) (node (node (node (lf 11074183301) (lf 1080976071358775326) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841239) (lf 134154579509308) (lf 105015642841239) (lf 105015642841239)) (lf 16711884953) (lf 3408159)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (node (lf 105015844192414) (lf 1153011673955860492) (lf 105015844192414) (lf 105015844192414)) (lf 7047258181) (lf 3342703)) (node (node (lf 12550660251) (lf 954875284074168396) (lf 12550660251) (lf 12550660251)) (node (lf 8560262142083443753096) (lf 882798996190953514) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1639370194860933196) (lf 1008913531129298998)) (node (node (lf 128105521160329) (lf 1062965519932293132) (lf 128105521160329) (lf 128105521160329)) (node (lf 132506252353737) (lf 9003074050948594499626) (lf 132506252353737) (lf 132506252353737)) (lf 1117028513516142774) (lf 123155503644696))) (node (node (node (lf 4899020805) (lf 100066833449014) (lf 4899020805) (lf 4899020805)) (node (lf 106115288719513) (lf 8707493781512778776584) (lf 106115288719513) (lf 106115288719513)) (lf 1728667) (lf 3359031)) (node (node (lf 14295441557) (lf 900825490804768822) (lf 14295441557) (lf 14295441557)) (node (lf 46734412161093) (lf 882782497342455820) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 3473791)) (node (node (lf 10551960982613777367054) (lf 136352327778424) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130306155323595) (lf 140750643003460) (lf 130306155323595) (lf 130306155323595)) (lf 131957436235982) (lf 16107700259)) (node (node (lf 4093992997) (lf 14161281084) (lf 4093992997) (lf 4093992997)) (node (lf 1098997070630109380) (lf 1153055657374416952) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523833403) (lf 927847086555775000))) (node (node (node (lf 9597722763) (lf 123156577632352) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 8707628889501600137224) (lf 1531963) (lf 1531963)) (lf 12986944728738600517712) (lf 3424585)) (node (node (lf 10671546515) (lf 131953610178614) (lf 10671546515) (lf 10671546515)) (node (lf 6912811079) (lf 738668408241160206) (lf 6912811079) (lf 6912811079)) (lf 132506789404841) (lf 107212585287704)) (node (node (lf 15101075617) (lf 9150539936938691559502) (lf 15101075617) (lf 15101075617)) (node (lf 100948774286038799349235726) (lf 1153035864822644772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679219) (lf 1117009266760155220)) (node (node (lf 1466419) (lf 950352991003951142) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 140753058463804) (lf 2023641) (lf 2023641)) (lf 14093884496544902398014) (lf 1080987066072563736)))) (node (node (node (node (lf 7158066364012550996100) (lf 6863008537417445982238) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134152768077988) (lf 1062965522885083192) (lf 134152768077988) (lf 134152768077988)) (lf 8120901705) (lf 3522833)) (node (node (lf 113259295359110) (lf 13825998926) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638576148511) (lf 8707529812508821061644) (lf 34638576148511) (lf 34638576148511)) (lf 1990885) (lf 3490145)) (node (node (lf 7969822190145161576596) (lf 1080987068354265146) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 128107132035269) (lf 1044916484390223892) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491) (lf 13826023502)) (node (node (lf 100616656707719) (lf 950349690724188172) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448841) (lf 1098971775351881770) (lf 5436448841) (lf 5436448841)) (lf 16443547861) (lf 105564391800856))) (node (node (node (lf 2617319431) (lf 1080987066475216926) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925142) (lf 1062972120357503038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761883) (lf 3522847)) (node (node (lf 1220629) (lf 16107962464) (lf 1220629) (lf 1220629)) (node (lf 141300197695649) (lf 7010528436916257636364) (lf 141300197695649) (lf 141300197695649)) (lf 16443580645) (lf 3309941)) (node (node (lf 10805797005) (lf 112163071967308) (lf 10805797005) (lf 10805797005)) (node (lf 13893214411) (lf 140748898172970) (lf 13893214411) (lf 13893214411)) (lf 16175177957) (lf 105565599850554)) (node (node (lf 1044936279962452104) (lf 122606285078542) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1080987069898670280) (lf 1044932977064640562) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 66527500640313) (lf 6863008534118911098904))) (node (node (node (lf 110511187370119) (lf 102265856704570) (lf 110511187370119) (lf 110511187370119)) (node (lf 136901614297241) (lf 1152999579059339272) (lf 136901614297241) (lf 136901614297241)) (lf 1126021966727823514) (lf 3211577)) (node (node (lf 1745045) (lf 131954281726006) (lf 1745045) (lf 1745045)) (node (lf 97926681115941660810297348) (lf 1098955282677465100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 13087473688)) (node (node (lf 105014032031887) (lf 1080980472223924296) (lf 105014032031887) (lf 105014032031887)) (node (lf 130305886871693) (lf 765702100633337892) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107217) (lf 12886237310)) (node (node (lf 7315365931) (lf 129756533358700) (lf 7315365931) (lf 7315365931)) (node (lf 729171) (lf 140750239547452) (lf 729171) (lf 729171)) (lf 16846315707) (lf 105563317846040))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (node (lf 34638576115755) (lf 936823494652952584) (lf 34638576115755) (lf 34638576115755)) (lf 1585320401457315920) (lf 3359055)) (node (node (lf 12282159239) (lf 954868686601748538) (lf 12282159239) (lf 12282159239)) (node (lf 15503794375) (lf 882783596854083598) (lf 15503794375) (lf 15503794375)) (lf 136905372803301) (lf 878304192522305566)) (node (node (lf 319523) (lf 131955220791374) (lf 319523) (lf 319523)) (node (lf 131405666967695) (lf 882796790993616934) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515) (lf 131956429054048)) (node (node (lf 12282388627) (lf 950357389318963242) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 140753461166140) (lf 1728663) (lf 1728663)) (lf 17249018049) (lf 131951596912664))))))
set_option maxRecDepth 524288 in
private def p19648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12220d2c18703490f761e283dc87b30f141ec434b85a60d2a176c2cf05d90bbe16782ee870f11c41c3449188de12420e3c189038d072e0c481ca839306240e4438988e20e221c2c47107090e2e238838a871b11c41c642078316081a60bc473182d0586239816082c711cc0b1416588e60592652c16b194907360c481cc98ab062462a4c2d885a30b20b3c47302cd17362ca85cc87b710a41ed45058866165c2e685cb0bda16bc2828d1687b70f1406f83da9a430bfc2064d1f82a211241bb4477883a119c0878cb708ed33ae1e280df19d5347629f859b0be517ae23785ea9a37130c28b447b88ce11ea683c46d01c6054a1cbc3971a0d34662cb85cc9a2f176c2ec84b09a2b11742f846778d8a19da689c53f0a7212c2368c46f0c021232367c6d108d61b3c2fb4caf8b62165c6574d118bae11ac15085ab0bed322e64583e387ca0f8c6114d0f8b2e09ac2e54d0d8836175c1518c8a9a1716942e24d05885634121e8c3c307a13426239843102e21232683c2f5063133f62148cfc998f061410f4695843e331c110461780061a5430b4c9188da3242682c59d1961314e0c48c529a07038c0854c1582760d0c22f466d88da0a9460a461f8cda187a33fc6d10cfd34062ee85970bd9319e0c48c6699ff180466b4cfd878a0f6a640c3c5190133ee1fc840b0b9933e62cd85f098b30f142ce8c5887b716541ed4cb1878a32c267bc5fb193533d61d68c2e99df0a8c611c46b184503862118cee81a303840684cf38812101c11f4cf1867e117a655c5dd195533be08586318c62170a11ecc1118e6024a11dc23b081608f2611cc2302a533b606b80f50856047a675c59d07b533a62188cc581ea09446624ce783fa09441104ce5878a3162331c6cd0cc5338e1e182d7079d338601480928caf1b4432b4cdf81aa337609881468d1b1b4434683ee99b7112c6494cd9878a035c21583da99af11bc1db842d09111a1635c868499ab01640874cd38b3a17b2668c2630235333e13182c89943119c2d285d7054217dc650847a999b18142464ca582563292665c3c908bd3326608801e998f036c0ca4cc581aa047a661c5b10b9917ae1da848889ff13fc2f584b099830fac0844cbf80b204222f5c5390bb617aa65ec419074611e2648cc9101c61a8c0a9863f8cda18fa65dc45d0bd9196636286589973042c65bc69b0c5f1b143174cb58b5e16b425840d181a2007a653c5dd0bd918d6653863499670f141ed43d7878a0f5a34fc6a10d3d32c606b83da995f094c2e64cad984e042a039c301081901c6038800500e532ae0fe8292995310dc08f4c8b88d6322a653c6d10d2d329623982ad01fa058a645c47b0d2e1b4431a86cf1915322621b8c888d13105c1e18688990f11bc0ba8c86994710cc28585d08c1711bc217860a99431a5c64fc6d10d9d32762ee8c9b8a8617ba64cc6971831325e06a81468b930b1c2e482c0992b035c0a34c9388d616ac15285f68c1705dc3054c91883a11ea069c0d30196007a647c46f190d323617e83348c17182c246468987a618b608586890d9a18b2645c15307da17da643c42f190d322607a811e8c7b1a8431e4c878bfa1232642c69f0d421b1a1a4c13b0692117a628c46f18a1320e21383d899030b8c1ec4c7f80f6314a273c4e909ce103263ec52d0aa518c636386a10c6131d60c4807b039529b6041845e8d7f194c5368a7f03ae29d463a8a550316194c536807b14fe07bc35f4c7b8a4e071a63cc09b009a103263bc081039131d63298a6d03da29fa639c35f08bd31c61ae845e839b01ec0e645d38602007a16fc2cb079a0b7a2e5c5cb07ee174a637c13b0272007a636c4d90a42156c2a946bf98ce2a42308c6110005194e0c28a7f03ce07440f48a5514ea2a4403d8c668c6714bc22f42f3859e0d9c17942e1859612ec1e682e086b70d6c22f461b8d92194a30cc61b0c65163622c836c818f163406386190d7d1af616782f28c8f19c435a86bc8c871b2432146138c26191a635c5230a4a117a0d1c4b1003e068c258801f0b6a31a607f82428c9f1b2c3274c678a4e07220fcc0b303f13196098829298c7194c364865c98c30b3c01d84cf05dd1896167803b099e0bc230cc6190c491956365865498bf0fe41214c5d86860db262dcc390295316621383da98af061401d84cf0329315629880850395314e29681c898a310942454c4f830201040cd4c4d8da218d2051c3ef0c721b1434740a18142003c051495b989a25641ca895a989b0e7c1cc8968989700fc26a819a98930fcc1f8812f010a117a623c177188b09841644c43896215442a341cd8a4e0732620c46f074e0cfc1c34c3f82560582617c471185d177e29781c8866f17842ef84b086630cdc1fa83308a5714ac294845e987b0d1422f8529071930ee21a8120987304b4097801e986f1a6461ac6cd0d1130ce1a3838c986311c417e833f074a0e1a617c2fd071530b623783b1091130ae2ee85f098530cfc1b445578a5a07322aac55709461552613c6350da218aa612c46d0252175c0aa8c238bee18f435086d8852307140e48125826214bc298845e823704941fc811a851f0a4422e828e9843134428f854c983f14f42a284b0983b01a41994c1b8846091c2e14c1988ce1044230847a982f04ac0b14c1581d6054a609c46308ce0e8423bc41d08ed304603c807d08bd) (ReplayFast.packedGroup 6 0xdda70ac4230215384e09881489a9b35340b24c81884e3202708c4270669383e018803507b1383609581489c1701dc04f4e09883a11ea703c5d70d9d381609b81649c070fe420483329c03180c64d4d2f88c234ba6ffc16b1bf9360e23084111b0531a60998c689bfb04ac0a34d838742360a6fdc5dd052534ae07d8d2a892310b41db84909af7108c02c8d389a4712a42a34cad81d632b46914aa985ea35ea407c80f039e078c0f08abc901f203c55481e716bd21fe0e781e503c22e6a407c1d303a22ab2406c80f101a0a8c43f480f85420a944074df99116226414f881a9bef106c6fb4d7b80b235ea6fbc41508461fba4c1c46507a5136e26e84db08191fce3f9841d1305376e33c8350897f12fc6ed4df58a86024a367c6cf08f132e665c8c129be70b5c1e84df1854a2212642c5c3190a11e26f7c5a30b4a1f226f6c5dd0bde319c14b4deb875e123a6f4c43f087a308a641c3b5091d2a4e54980ab14b50b9e17e83ad0669037617380dd1905379e1fa84889b9f09642d88dce8d9f1b3c34b44f389e6172a6f2c54306d1378e219850b06593786003806c998709646614ddf8102007a6eec2a90585376e25e85f29ae7026417a8d729bb3180c1614dd799b61a5a6eac2d308bd374e12a82c29ba30a741614dcf8c12328a6e6c46108f1372e27d8d169b9317fc6804dbb8442088c0ff81911b76007a6e3c45f052a371629880850391196e32d86590c7a370e36a866c991704a415185d71915019e033801e995704c4655450989fa14242584dc182620aa46554dbf841a0a4a6dec0071b77023c62d4db9810e052a6dbc0b102a2021c093814a889311241a84db5813202c232bc09902a108c634d862f0d2e195c072810b021e02fc02a8221037a07dc0cb82309b0304a46c04db38a1a172a177c4c705dd32f60758cbc9a6f026469b4db187de1b526c7cd8f02a136be133811a9b5b02645784dab9afa052a6d4c4070669369e17e83849b4b111c1a84da3806a0bb26d0c40b023d367e22d836c9b3b02640aa4273886e143413985d09b371184208839d05ae34b2697cd2f07a5366617884c706d9365e68a81469b2b30e40a34c29875230a2283c5070961364e2c38ca69b23133c35e4c5d8a860ecc0478c5c9b1f0fac1bb4d8d853e04a46914d8b85fa0ef26c4c5210a8d361e02481b89b0b150c1d9836908b217c26c1ccb908f10dee2a4837a9b030a8c6834d7f8b0e0f4a6bec03505dd35ee0718099021235e63178d469aef01dc0494d75876e3306216848a86330bd404c8d470cee0c6218dc31b06320f3466042198432051a6b9c3170cee351a6b8c45906dd35be0d085b509d535b6017806c9ac304c42ee8d60997b04a465e4d6b8b2e172a6b4c04500d9359e07180990d693596342863a80e701340394d639a2e117a6b0c5ef0bda117c26285250a8d357e1b280929abb14d404383529ab7150c64d8d1d08b20db41b4803505e135662d982010b09355e223837a9aab30440494cdb989a327c336ccdb0cd9354e2128cea9aa310942444d4f868a153c1c24d4d85260a3c2f08c76805700ac0364d2780520daa07cc0f91a4d352e0478d3a9a9302046294d478c721a0c35a4d458052024c007806c9a87175c6a0c5a30bed342e1238d0a9a7f109c6754d3d9a2e17b269dc34306d534e60728247021d34de17a83768c5313bc31486aa9a6b0d0422f46b781fe1ada699c42f0c0e1222698cc19186f30dc1e74d2f986a1a6423d4d2d87a230d434c8478889b113436c4d2b81ee007a694c3f9187d1b2e21985110d960cca693c1ff0179347e26582ee9a1b0cfc1c24cbd8bae0a7c6114ca188920dda63dc479186e0f4a634c0f70179310e1ee8c610445126630b84988d7f1afc329821e86171714185868c987b067c6344c25989a1b3634b847e8d97101c2e746c986ae117a362c19303221af2361c02b005e0f6235cc04b08191ade07c801e89ff13cc27f46b588d2347a358c52118850a460c482908d5f04a468646a788363282352c47118791a861518c248d27119c65e45f9831231ea0fcc18303f10556236815488ff119c23f41fb830607ea0cdc17f033506660bf8198838706040e142dd85960b721bbc46906ed0f4e1e183d2879f0f0c1e7447d88ce11f22fbc46b0bed0566236815882a311b40a8415788da055a2fac46b0bf10dee23585f486f311a41bd418f88d20de20bec17d031d1136350844c8c531b2c31446118d961842337c6cb0cdd199e36586668c431b2c31046418d961902348c6cb0d6119ee35c867a87df1b141f7468f8d8a1b0a30ac6cd0c2919e636686788cd719ac35b46758cd61aba339c66b0ce503b635a80ec8cc31ad433046238d6a188a17dc6c905f519a6364866889331a9c24c46298d4a1262226c69308991856348844c87df1a3c1f742fb8cea0bea076c62901d9000e30a80029a4b168c677c5d7025233ba0cec17f0339348e075815388da054a23cc46708f1058e095816901e2058a60dc5a5183533a60ba8ce89913097c6444c83878a320a666c46f19990b8601382e098ef062463b4c7f831231fa61fc473187d177e0c485de986711c461945578312155a175c2cf05d50bc616782f08b0b0f242c240bd879602f20cac1850329069e0c381a68353061c0d441c583120712247c46f091d1236237848c891711bc245448988de)) (q (ReplayFast.packedGroup 6 0x162c2c484989db7037c2ce8c429db327942fb47c78fee1ffc6f487c69daf2634692891e9dab0e741518e069da7038c6774ed19c72087a767c005000e026a646c42d07563232656c339013205446b28376992703940858cad0c56112c64f8c929b4b10f46d24ecd9a82112c6834ecb989a327c0aa844b1a813ade2d285a311c12f1606a8eb697172e2c5d18bc504fa2f6a5c5cecb173609e45c54ecb84fe09ec5e04b91972216f45db4ec985a20f1c20646c58d8a06fa658ce350856347c6584203840603bc05e4da187e20ffc08f4bdd87ee36825ecc0f300a52f5e0c5818704812c6658c8bd9079a2f725e9cb2317d20f346004b1797ae2c5c1e68bd29d8f0c040294ec5866a0cbc26086bc9d870114760c02900dd3afe09780d504ce338408d4ebd825a062c10384af18713aee36883bb09153ae61e184650c291bf6111821d0afe081a37dc6fb0dfa007a08ec0f300be047275bc0691b5d35766cb8d5d02993ad62c385ec9d6710b41d5848a9d631094738c0df196503ee2328df2816b03ec05a801e9c97061c7384c7b88c231ea3f9cdf70fe534e61328dd89a17108c68542fb884634e2166c2cd05f50f5626583d49c4702040e24d2d8822118469643d9884a0f62332c1751c950fb62188e2285030a0433286630c7a1b4c1f64eaf825605a40a3467b87420d4c33d8dcc9caf04dc2398e569d5b04dc0b04eab8bfe165c2f94bad975a07445f64ea9853a0b0274fc42507ad3a762d18e069d3711740a34e8788ba17ba73fc4610d9d38c616782d1086a0cca0ecc1d91c610fb60948153854617dc1f68152850f0a1c22f4e738bba17ba736c435059e0b442878c1c9cbf0b4c1e38e598262395e2ee845e9b3b0a8c6ce4e538752379616782d31bc938d62158e348d3b118c1c983391bb6373233dc67b0d39378e16782d11bc5324621b8cae944310dc1e382d10b6203d42064a0981e209c465449f18aee0a5a283c74f05ae1d4a1eac3d505e113ee27d85068a53136429484b093d3106c61249e5887a112c64849e19362268403d8c67125926c64d88a0503c227924d8c1d11d392676002800f012524b674d81e103d227c2179c035098e0bca0eec1dd134224b44f481d103d227942bb89f0925b07744d081e1039e3a6c2bb8a04880724e41cf892c83bb11bc23989b1133a3964228844f08e627840ee8e53056a0a520eec9b113c226740ee8e6d080639fc51081d11411100e201846f080a11cc1f982430356397a4f0c9e103ba3a5c72b4e5f824205ea4f0c9b1133a077472b8191030a3a7c03d89e1003e12ac0e449e188de101423983f302f6017409041dd841e2784228844f0806101414b8e5f1cda08fc73f8a2103ba28224f0c21b13c217e474349e18806113c107821b0b0a26c40c9818508a211cc1498e870a4e319c00d84b11ce6068415a499d93b226740e881e913aa15dc4f04e5f88a2113c14b8e5f0806101411f8e7f147f28fc5104ea793b207a44f0499d93b2079c4ce49b19362065426484cd1d0d26c601980371cad07760ee89b09c5711c42378e2a9d4b07140e380071d313a8e5258a3b03de27d2750c5770529312e0c58189052d15de03d8c6682ff05fc62540c78aee031a74fc451080a080c05e4ded80f637b274ec1cf13d13a6e51981e513d138a60198e289d3312740ca4a3f83d2074451f4e9780f6071274ac4c31d2700cc0ca4a3f947e073450449a19d2626bc0f089a09d27078c0f389e89d2304a46834e8f898606d4746c02d03293a2e0fe82b49d13128c2a34e87889e17c2742c32900dd3a0e23987410ec20a8c3804e81813226fa73fc4731cfe209c482882c9cff11cc41088e11cfb0a8c4654e7b8092069a73cc04900d539de1048292916b11c42398819013222d2731c099113d39762398e5d103a398c4464e7580920692720c2651c8132f62d58cbc9ce711442278403080a11cc1498241056939c60d28015096139be2308c8a904f0a941508826807f00fc7304905853e2412115c22b033139b623982b29cd711c42aa4e698c860662733c4d109e139960208e609cbf11cc72f82b49cc70a7c44d4e6189ae066a72fce5305653976239880c9cb701dc04e4e5984ce05ea2abc0810aad395e228814a9cab086c0a54e5388a2113c7294dcd88223732729c1fd052d39462788e4f8cea1932726c0450139392e218848c9c93180c71c4e478a4e31da722c32118c1390e0b9814c9c8317fc68c4c2581320e6c61281549c7f10a42ca83d69c7b15441818384864b0c94260802f05e136d61ca8db49c77106423f463587c20fac23c863502a538e62938e378992151a71ac0d707b138ce26384cb0be52dbe5b78e2596ea078c5704b6f83c2079c55b4b6396c62e640e78b6e96c707440f08b6295632ac45b781e315b52ac60f381e115612abe5578b67159607b45d04aaf955e07740eb8ab6955f38945ba41d9955e2db40ec8ad8955f07740eb8aae9c632e5c56181ed16c138be11180b9040d38b626485f29c570d941de4e298992065263dc41118f5389e13082c29c4b2b840ec8ba09c4705e46664e2180c6017400f4e1f884a12326a6c1371a9938760b58e0c9c3710ec23c4e1988c611e270bc41d0746016423f8cb71a7137a607585a508360a946f48dd79bae11ea6edcddb0d310b9e21382e6888318ec342863908da026417a83ef0882) (ReplayFast.packedGroup 6 0xd342cf8c4307ba0afc16a84c709820d3c2b7844706f50b6669f8042820704b407c404385b2205402182d905b61e3c231841b08f61a6c34786970b460f0c23388131b360be4081810706150b6e41982db0f350b6616c88bd09a6118c22444d3869a0a9c442431b88c61efc76a87c085b3190426985a305b20c6c231841b08f61a5c64f8c8b0b463b6414e86698c06374c42242d987420b62320c4d3069a0a9c3d6841b08c60e8423c8697193e04c42d18ed9053a180c2ee814b1d4217ba269c0430c82106c231847b0d2e3134269831b0cd21b0e14e867b9d22226a334c6030ccf374c4274641869a0a9c269c8e50f920b6e02c82f880870b6c021447797222eca16dc2db07420534043824d08ee106c23184790d3219e434b8c9f05820a746a085d51b4a14d430185ee88ef09341a682a7103a11dc26945c58546350a23bc5a30836118c23c8697193e322c23b829d1db21eba269c41b08c611e434b8c4d113604a423b829d1a0e1ef223bc60305891126645889285b70e8416d42a7849a0aa415342db85b6118c20d847b0d3219e434b8c9f08920a7415e881d1a82175404685ef0a6a3692224c24d1bb10b6e16d831b88c609341a68449054e0c6a224c46305520c6e3de831799161eba16dc463083611ec34c86790d2e313412682db0c060b0c5f8829d03ce07a42248d0685b7038c231841b08f61a5c64f8c4d049a0eb430187c705860a744f28e9102ae350404c8918854f04c40fe828f043a052c12dc07b04b50a6e5f88bb103be303a021c3a100860a6c2d183e90836118c23c86970cfe31346f788251ace215c47482610a1e0eb45ac85bb168d0a6e021846305361e443e48c8b19ba1efa14dc41b19ba0a9c14d82611d51010e02183a10b460fa4231841b08f61a5c33f8c4d1bde20943018d6710ae23a4130850f075a2f542dd8c0c80870e84231841b08f61a5c64f80430f8a208c4778df11db1010e02182d988c60b643c887c90d5e1efa16cc60308c6106c23d869b0c5e1a3c153829d059a170c2c385ed0be6117429a808d029619ec0e682f3079a2c545e98d0304f6207a166c24505850a9e23d8697193e0a9c40f8ed911a90a9e23d8697189a3a4470388248537200442b86af10a1010e231841b08f61a6c347804302fa170a021c309008605f62c3810d8c06329a021c27708c6106c23d869b0d1e1a6461a85c118f60f3c16a82db05b2010c15e87ad0786106c233810507de134c27886a90d56186c320866703f205f414d8b7517a608445e140438f5a118c20d847b0d3230d41e782d905b60b5463d869b0d1e17041e186a30c3e119c082810707de134c27886a90d56186c320866703f205f414d804316322dac1088bbc808719a404680b100860b3404c82a68187030c086831582d204ac64b42f98836118c1ce84790d3618bc33b892505ae0c6c18b85bd07d611da086c0c3021a229212dc03301250436086825b0fee25842118dff017e3294478877f0f0205ac06f80db130211946f986871c3a327c05a82ab131a344448f425b862a37fc12d80df05f10c566ff825b06290be63f88e1712bd096e6528dff017e366c3f282f911c5043612d87f7021a26041e8c0df1bfd043665288f10b4a039412384230efe1e040b5834d08ca37fc05f80db1c3a263405a82ab123e344436986d5186a1a3c31783d10b8a043416a84ed00aa380c215cd77187d096e12d8dff062a02fc20d80df0fe2091c0728cb8862b329406f88ea84b737fc06d825b1c3a02fc20d846302d60e8423c8697193e0be4378831505561bcc05a43158f9e34443ff42f9848e03946c1425b8836118c652816b0e721cec70e88f70b4602d414e82ab11a6175c1d086ce816b04ac60b816500ee02d2061c0c312a220ac6ee842b0d8e096c2c386c3018625446ee882b08561b1c12d85870836118c497839d08f21a6c33b834d05ae366c05f82510446088463081fd0782240417c8be117a204a45d285bd04f618d418a425b8836118c49780f5069a249412d894a8d8f030c4a8882b1bba10ac06a86c699630ccc6c583308d8f10d407a8251024201a443446c399b2252a215c8df0836118c363425b8856035c65886c30242096c4344ded9bd225526eec0c312a220ac3ed8ddd11be304c34b8c9f08c625542d186af1db2240414e8caa9bbb030c3ed882b12a2304c34d862f0d2e313420d82471b1a340c48080bf02f633726dbcd3f05e60cc2363cdd712a91626363869f0b1133460b980d519a133861cf82d7181530de024806e924b0e7416b8c3708f121ee1c4838d05fa0f0232dc65b19651f1e1268ddc8cb7109c62141a9809206a22c5cc6107b9030e19e80c28b130e8470c4499830a087219ec173069a035464b82631c86046c0978ce08187030c40c42f99c7217c422e85db18ea052a061c2f90f8e0be4071834d018604c42ee833d131a23dc60982470d361a3c3178c1b1a160bec70a858709da015405f8ca70be2337415e82bf052a39240df887a867b030c2ee813101c6108c2d1833b11e2091c32d82a5045e324c0fb80bf052e0a4c66e814b057a37b219dcde911110be66e087b901c63b5c23188c70d5e225a17bc0e3017e041c6db40c38186247c4788cbd1319030e2318c130d2e313406189251b1a23da061c6af1bd2234a060c3d10186030475c83ef079e0cec19e82f905ee))) (q (q (ReplayFast.packedGroup 6 0x23457445318696021440743ab885a0eac24444478a620d2a1a9c39f067234da084c2d10ba503060608cff114903862ee813103fa27c2060c34d018204c43ad8423029e03841238447017e04241a9892f1266235c3008cab194e0a742c3879d0d0e260a1a9c46501c6108c1a9410981c6108c495894f11ba01646558109053a1e7431544478bba09141a681310296111c3008619020e27443ab4619869a17743008d4513321d5a223c86911be07f410e829703220e721a9cdf30d16186465f40e181820d34098875b01c6108c07080bf0296021c3168353125e24cc30085a3194e161c2e186c10d1e1e74223829d1956235a1a9c46508460b5c3188587185614d41cf805906a619f4087463188460f3c345861919a918b6211863112950386060834d02621d6c07180e108ca18b449787970d1118b623280e3084618b46f940e1929603843cbc6011b250386070894e8eb7037c3674757826211bc3c8864a8c6324ac4a7860100b2168c653810f0b0e18c2367c14b084a383c367448380b222b2060c4230182354c48088ff01c60d3467f860111f21e5c1cf805905ae302c1d78d7311f90bee26384bd065903066a980e3018233fc6928954818304a4071834d018218043cb8d25129e24cc17d82d7073e2d5c2418c0a81831d5c3ad89551296030449742fb99fe1804499848905f60ebc4a4467d8c3219f2060c2d708ca0f0c09480e3084611b42d180c087cf11b419c8099072a32b40a883e70c2a18da3d5c1cf16e9000e001862301891e8e15c88a28c970a5c74582948c2f185c32547a1860e13aa3cecc4d193e3b32362c12f08bd144e22e814a89b713940de41a789ce069a19ec4db0a250ae619e82b88cb301dc226458b85ae2422260c0f504851136022809a8573162c15c8658863f0c8418f86c485db00ec6c842c785da0bac630802f098206fa15cc1770f6e181436382c704c20ae414e87a71bd611b43d1879d0f421eac1e1846508991ede0bb86c704c2333430282b9085a01c413087b70b461f0a226c1290bae0ce42268d408f87038c6778a6700b221623dbc86f0f5b0164533479b80e2299a3cbce3305d503062eb82a31a821b4c36a8c3501811b1e0bb860505910ae609885dd0d8e0afc15c8dbf194d1b1e0988cdd1c26082c36347919b8a117a3c7ce2f043d1e3603b809a8eff0f7467282311b551cee17c8061037d196e06f865a8b17162c32c47398436318474f46cf884a32cc68f83d88b17037c2c546c78bba0a5c1498577057617ba24fc49f1a451b0e36182a3053e23d2361c921054a234232cc14f0085190629381ca86030c04030833281c3038c070463981320dda070c5a301c106a60dc81a9037d1696014839c8b3f132c01a86bc8b1710940bb834d029a051c707812f0125162611c8237081915be0f08b7889a7085c117431b87e6117a153c211171508c626284c707b905f618083348087010c05f80c3046205f4153831b01be37a43fa83a1021a161c63d431b808608c418d817c88cf175c2268d10863702fc153831a85b70e4c70c42a781d6304c1238cb71c2905f63db80c3008608c407585a5017e091c0be8231048e108c02180bf054e091c07589211b1a309c70a42a7854a324a118c043018608c415387ad0186010c1188dc105b50e7603d809285b70a9c16d87bc854f106c23180bf18261a5c34c869b193e30d43178d03048a0a9c6e080df073a23bc6bf810c854f106c05f8c130d3618bc68182450d2e327c153839d8b463b6414e8dd8854f304c34b8c4d083602fc34d862f1a0609143618dd884631edc1538dc1110d05f60be80e083ef230c15188948087010c40b82310086030c0fb87b71186111c347817d183508be672858a83ef0e7411780eb12420a9422381f704c2216a223c6391b8508be65e844683ef091c2d2868f0cb2306c117858703ee0882224cba103c22d9a223c2250c060adc14f8247179e098443b439d8f9a32f43fd437b860a0e321a8c2b916a508c60218817008608c43db43178b463b4a17dc39f05ea32b2118c0430462221a153c2a7112908c611882a781c634944614231869a0a9c44a40438086030c17d8317083608c43ca8463073a11e41a88697193e0d343018edb0f2e1e6c4928eb51a2217743c9435184c21e32118cc130d361a3c60d85871a1613b412385a5083608c470b8802862f0dec609869b0d1e306c34b8c4d1b1a118c20d8dd702fa385c48642fb8086030c18b82fb0b4a106c23183a108f21a5c34c869b193e19e434786030f3634443c98131021a17740a585870bde021c2e18535048a36946e88d4085f70394123841b08c616246858c1b09da161c67286030bda17cc22e85350296021c179847b0d321a6c33c862f05f6385402a8331071e0eb41a98351079a0ce441c4317862e0dee20d84631bae1ef218dc41b08c611ec34b8c4d1b1a1eba18bc41b08c6304c6eb869b0d1e342c60d841b0b4a091c276858704621a5c6268d8d021a217a118c26104610be617c81be85b7118c18b42d9984a1f0a021c0c305b60b64021834d06360d3440082611db50b6e061804305b20b6c1a6831b849a3b6a185c3f718bd0b6e20d8463074211e434b8c9f111a168c16d831b101a3b6216dc5a30836118c1d084790d3219e434b8c9f069a04c466e814b010e0b6c6be859d07b90be66c3806c85b7) (ReplayFast.packedGroup 6 0x312c01c81dd1cbe010c20d814f1d6e170c3118c190d321a6c61a868f0c960ad42bb807b052617c410685870b3e0d3c2e0849909da19c403280b08ce310d470181208cd31774615856b0bd90f3e64f83cf111d13d627a84b08c4723746f4894e8b8724fc6f488d88933235c6f48932860f0f1c6ea42eb860e35ba174c3a3125d0b561cd8940849b2fec0ea8b9e80bf150c1d983688087106c02f824d008600e424c40438d3230d416c80d50072106c02180c1120234142a188ff02960ba422e82d50be2161c08f40438d2e010c16c8039027e023c04888a903ba0bac44744998d2e327c1e7c5c511510cee0c5849880bf010c16c825101ea03540818039067630641e78c811876252c3a8875300be019462e801e879f3414495433b8d2e327c02182d904a203d406a810300720cec2e285c3029604bc1e7893300ca30ea2e1c25101ea0354081808f01220f3a19dc69700860b6412880f501aa040c01c85c30182240447c8c5d1876019419d45c384a203d406a8103027e023c04881dd06760f3c175c25101aa040c17581fd0bba32ac72f859b043a312c14b829d003e06541488ecb033e01741fd809517b10cee3a0873f067623e21e7c9330ebe1d8419dcc3b0163017c00f40438162010c01c8dec85ef10d460e42d9807211d40a7817a848b188c338411f88c20f3a079c3cb0792081a058c0391101010e02180391bd222a2021c039029e11d40bd872f0e62150c20d8d0501aa23742308c1911c23adc34c869b0d46322c61a868f0c3e232c06680c11856021c04780910b0e007c2e185c1079e03cc12282d51852236c1cd8099016201541888c3b11ad00e623a814f02e6010c08f80390f6509361d1847e80730b6419d86031936177408f803902e609343d78e6f0f690b6619d86031936177408f80391bd205cc20d86e30dc21efc31d812905460b6208fc03908ea05cc0a7804301c6349408f889108ea05cc0a78043007237a408f8dc11105047e01c833b0c06150c333811f0c06326c2ee80e31a4a19a433d8c991125047e01c833b0c06150c64d85dd0be6199c2c380e31a4a37a42d1872d0e56233c31d84611832233434b86a307360264626861f18f60bdc08f46678b3a17ca23cc50f065900e60b980390f790a6e2388cf0807311d40b9814f0676010c30180390ef6180c23c89128073199c19d86030a8617cc64d80390bb6177404781cb0286161c20d8d1d0b3a0a6c6ad838f08fe1a6c3478c1b1119199e19d86030a8617cc64d80390bb6177404781cb0286106c1268d1d0536356c1c7847f0d2e19ec333429b8a8617cc2c38c9b08ba1164227845506120ecc1b4829b05aa0e6c3e487688f2f11c419f83a91c7a30a42a0853b0f2d1f262308d30867705cc3dc87c90676231a3e4c8c701c634946e088968e730cfc1d287388f3b009c33782dc8eff1dfc61546e98bba167467583f30dd1196e2ce865a8cf70a74626867a849b167412642e988b604fc1b7424d81be0f741748cb307f20fdc12682210316088c3ce8243057a334c3e3c5f308ba0d9c0a5479d859e1f1c3ce8d168f8f0b3c345879d8342315a33dc79d0cf51f0e33786aa8dd304c41e286e901be31c41ee4103819e040a3dbc33f074a369a31dc543067e0ea46148e3d193638cc68b43778c76313434286971c360dda3d1c4711c7a1e5a3bdc5dd193622ca3b4cde50f4638f46b1876919021dea3d1c95d190225e223cc7a30f7a04a423c8d8d1a0e0a74333888c8f470e8445944798836313434b84791b9a118c3d1403988b20db41d9845d08b200e40a547a38dce25aa3abc39b08c611e434b8c4d0cfe1d5a3cbc4b1066e332a3adc43f08f11d5e19c80991b1d1ce61718c8102860daa374c0df01811b9e2ce80df19a617cc22e877e8d7b1af4369406384ce018a367c3ff01e6332235ec663050514c626386bc87ab14c448288e080730dbc01c83d48d8319ac32646a1800621c2345cd590273307c2f840cd819a04e2344c50f0c1d1a0e0cf8ec68cfb16742f8467981aa390a318c8fb1a4a24fa101c045003d04e609c820281b336641b5406380c6036408d462d86c6368a315c03300f63a640e4461987b20d8c0a645d3825236721a5cc11069511b6027809a88cf0b8c71a43c387f6117a15cc3a70915049e1d18e3a823f106c64240038006341408f87a3000610c40ba82b90da2252a08fc0030f4610c40ba834d01aa049c0a3814d1d7e0f0c122811f023603cc76043c385721e8c0018ce902ea337c09386650862122c30080d512aa14c475b89010bae17dc36a868f0da619e42328415071e170c2c38d5d05ae24ba093c2b90f46000c674817519be035423283c308da35d47598147024e119c4aa4531854a39f2233c8df128a240419c8466869f0b5c1a7435382ea337a1a7c41508ca0f3a175c0d519cd03a62da8d2081cf131c17540c18262052a001c2b900061e8a045c59b0b2212c2044c601075e3542001c0c10fbe030437486e70b46174c3eb85310fb21864232841507860e5419c846d05ea0b5c1a986810d0619e461a83ef069e37cc07380e9011602240014531818214c430cc7d319fe1f6a298c425078a03042e987d70132168c237834d06123aec35087cb02621774367845f02861f6c30085ef0e7214e429845d381821f6c1a68cff0c020ebc3e98d51073e1f6416b8c0b1b46)) (q (ReplayFast.packedGroup 6 0x2a459c856b167d1fee01980930fee07444eb89d9182217945a947f78dc22cf40e88b508dc307a40ea8b34818f0f3401380b3018d1a060ba86e0869f1a0431b834e828b00ac036802902891fd6695840c8fc301dc6fa47df987e005400d809e8f8f17646ac46e78b3a037c1ee8cd30f8e1b9a3ebc605091d1f4e21b826b02411f2e2cb85f30bda16646e585ca8f93062c0c3823a85d312dc17447c582d230fa3e0c19b1c9e13ba3dfcba5062229d23dec04300051eee62a852714da072a3dac5970f6709a46d9477b82e61dea14cc18b03120a623d7c00312a51e6e06a8dae8f2f01fc095809c853f223c408829f11011b3e07786ce8f2304c414487908eff21fc5b881d516bd1dee13182c08eef02fc6ff4769826a05823afc2ab055a081a3adcc010b7a2fda3a8c54f1b4d1cfe0ae80a0858b0aac0b582c48923183424847398c1a320a05ac0db01690a062eb812905460a02397cd3509611cae21785fd0dd305b424646e385b2337a370c43109151b6606a826b19511ad60bd8b5482171774098810b1c251a7e21785fd195d042e6398e7281cb0394123810a8cff2ff45ba81db174115062a084b08b33166425e85ca846308c41ee8cb306ce109c6be42df89760f3416f86478c8e163a195c00f000e01aa08cc119065601c233dc42119a919c602c879a8cdb0114705413382660582333c12b02cd031605980c48c7718ec65883c08c7b2a1c1888be88017006400580928997132c6be463b886610bc1e04635868a0e322fbc011002e027a05ac1430169174e25b817f05ba19bc32245cd822a01aa2dbcb270b43073c59a43e58102072a1f1c3e507c514be29781ca8b2b276c4ee845e82b319fc64f81588a0305cc12b8cec889704ac70e8d7702c1110e1c28389060a026a1f4c04103350596095816487cb07940f081e315b90f8e1f181e90b6d0f8e55981e716e10de629781c6831f144c2f7415986f2063c1f48d568147028c2fb86d50db20fbc31e844502b1028e2258443014605620aac69702a90f0e0bb848c85d30c4416e42d585d2254212fc5dd1b8d043e021815705aa043c1f1817305b2049c60c83e50a02054c65e825f0ce219ec2fd83c28a0324cc233894e87cb23e423388fe87c705cc0938c190cd90f0e729863a84bf1cbc07a85b104bd0b5634b8595021e05cc0a988a882af055c087839b074605cc16c88fd1252119c16a85a11931097e12f8bd682af043c0b9850105b2055c1e183e51b9a17341f1867112f10f8e09485d707c611fa2e6c91508ce049c48343e5821e05cc0ab869707ca16860a9894887cb0b64087817302ae23f21e1c8fd054625220abc10f02e614042d08dcd02ae0f0c15183db129d055e2d08dcd021e05cc28082d907b623fa0aac15702aa0f943ad45a1821e05cc34b8c4d0b2a174c454459585b2043c0b9888e8a03043c0b982d90086240c2808043021e05cc4a34501808605cc2ca85010d2e0f0a2cac2a312ad140662685d312ad004e0098019013513fe0988ebc80cb1ba4032411f8822047a07dc41301f5047621a811c89070cec6dd447d8bf613fa220c399088110f6181838c86ef0a8c09480990736367431a8376859b10641d1809908f9054628985ec821f140433386b5021e0b343de85010cce1ad408782cd0252038c1ed898918321a5c6268151012a0264618897e859b10cc0a7847502f632f464585d70546054c230869707860b3434f87c50bfe32ba166c43d0db217d42a487b70d3e25d2087c6b50cce14040a7847502f616543de8667029e11d40bd85010d6a16542d080e3083a11fc34b869b189a18bc748829d0bfe120c166810e8b430e8c4b34595997a322c0a984610d2e049c2d087e10f8210a42ca45a182a61a5c0938c8b08c232f40718cef11c6257c2d08259085217fc2e646b58cce0b6444b469f85c638fa2cac5ff0b2a330a333c14f08ea05ec28085431d5514060a7847502f60b6402186670d3e1a5c60c891d0eee1de44c582a30a020f0c301863b12ed199e02186670d3e1a5c09389650e721ff420e847f073625f234fc0430d3e23240a9c129193e31342eb81528d3f010c16c88988ccf053c23a817b0a86180c333468f8b06088221fc099116d083619f85dd189608321f0c4e518f908362a183a9041a1e5c2f884cb0f450f0e04c839b078611fc21f843b07c205546b2863885b30b640b98043114e177467b88a48cf71a5c60c894a8ce3035c67e466d929a119c498462381aa03022cfccdb0b3d11f617a837687870e6c23e83c30d2d17861cd83c28b870e6c04c84190d260bd434b83770cfe1ad22e0c50d0ba116de0f58aac8b3f1a5c23e45019832261a27ac0ab152d12662ee8e0086f70cfc1bd443d8d3e18f4704843f1a0d0fae20e80e3054a16ac6eb89e5087e308a16cc6e90bba010c23a814f02f637047008dc9131e1eec07183eb1c120b6434b43eb887e10f423088ed054a16ac611420d8bc2153c10643cf802a006c168809b070d0f0e33f8c4d01320d3e0ab815507d6328216cc88b193e313433688c8841b11c419f83a907863432066c4e10b6d019609880df0b3a1dfa021c0650072010c16c8d05019a118c20d847b079e1a5a066c8fb127e39bc49b40b18a0213d2032c2d901aa03042ee8131008600e40a7806503fa0944325825b0439019616c80d50182341406681310bba) (q (ReplayFast.packedGroup 6 0x1de4230841106ed00760b28087003a1c3a0ecc71902ee0594043871f0c1a086466b8739047e1d9a0b2c27b069e0b340b287190c06000c1cb800d002a07640bb873900da1d8c3d686ec872f1c8c13dc34f02ca1c6438f86030086106c5a9812904ee12ac00d81cb167e09ec612434f859a0d3c0b24391813a026457a434f8de6038c6928788859b1c9416687190b5e1e140b282cf1c6a04a438c871f08361d5c1a7829d0ef50d3e38f839b029e178434b8dcd0eca1daa166c71902ca04a40a7871f00360054151809d13d2026415185d70b5e05cc1678e35025209dc255801b0ee60b343b681cb0a861b8457942cd813211a419c83951d720d3a0b2c6f9003a05920b7cb9703c22d8200ec7190c06006c0b58ca5095609dc0e5801d095e081c0b742198e32005430682190dd10a86666821987f21ee20b2c70d0e32006c00a809f02d608640b2427d884e0f5a0ecc2cf001a0b4400a842d034a0edc0ec4273877e036207ac39105ea03d211fc2f50ede1c3c1c880f484272e840ea8bfc83b301ac19741a5859e0b4421683b708f103d609480e31959021e109871f034a0e6c07a8277010e06a4379408784261c7c0d2839b07ce03d40438277083a11fc34b8c9f02a634440ec81a90e1907660d481d88427069407a86eb083a1c7c1cd83e7010e0b3c00680151c7e165c3a984611b9a0ddc34b869b0e02327c33b8d110e62094c353843300da1d3402c839709da172c41186be83b3329444441a98c12099400684ab0036128475585971bea36cc2e581cb032a15a40ec41a58e3e0f9c07a8087095e007425087550dde099440f8eab0b2e17fc0d287090f0234e46d9875f0d2906962eb88390eda150c3c040878ec21bdc3c283db0efa17fc75585970bda14d42ea81a50ee220e434e80870e2106962a1878882df2d4c59f827d1685048e078816e81eb048c07a81a501aa05cc1388277003a12bc112820702363a3c10e41a5824605cc138827701ea089421b81a5081603c42e782b70b91069609181730db105be00d80150da9048e07a83e70e3e0b3c3aa839b0ec2175c2d582a11c6a1d4c2088e7e81eb10dc1f382770e3e006c00a80f50eaa1cc451086a70ec23a0c380809d0bae3a04166810f0e9d03d621b83e70e3e006c00a80f50ef605bc51085b10d4e048c04e81a9077e06941cd8780835301a42888e30834b22d44e2416f8e6e222438f839b053a09c4006801d003600543048e6d0e66055437d816f03522822091c60904e503d61388437001a0054412860902461c4c07a85b11b9e330c11f806f04260482091c8250c1209c41f3871f001a007400d8015053a069439b839b0246102c0788ca30df605543994123904a06941f38737053a1c7c006801d0036005439e85d7024601bc6f183b30e6a0b3437d816f0fbd0b362318339073611a40948099069e1d5c1ef861482470e6c1388437001a007400d8015024605bc37d81550e66142c71841a58c1209c421b800d094e005407a85b11b9e330c03781a5059a0482412c825111209c425584af094e128407a85b11c96090a412c271086e129c00a8825057a222407a8a210b62330c0d2824104222782412c88904e2129c00a80f5144216c464481a50482083c4f04707859e38fc38343e7990e0f9c305872b0e010f9e38f88250c161bac1678e3f0ea6119409483e70bae1d8241cc12908ca0f9e07183e6904b053c38f801b002a0274412860b0e9d20962fe800d002a30b40368825013217f4305874d1067016452f48258c161baa3bac3b71bc51d9638f801b002a0e6c04c815502ae02746e68af10eca0ecc3ba45eb885e181c2f548238bf60efa40fc2cf1c7e1dca183c5dd060d1f7e07887de860f11cc09b83068f8b11bc72f47b982ee38747058c3e82bf18140af46d5813e1f12353c5b108e603f4764441988aa113c206439788320e5a18cc0e3063110960b5821887a3029458342ad806e065210cc3d10daa086415582ad117e222444b88b90d4e109446246a788c21a9c46344258bfe109236ac6d5085a333236ac6d5043222aa36ac6d50432231a36ac219055a222440f82191a221b543178c8f07da23146bd87b8903f0aac10c8896848b0294527421982d6387409582ab0c06091410c82c8848b180c2f985430bf2091240ac46308c222ba3e3c2171c5a065234accc70d2919ee131833a884b099416443b58c0233fc2f583b5084a356a32bc45f06b235522e8c5910f8d11162d8825d088917062d8850d04ba17422d7c4310c1a0f0a222c42f0c0e1702220c0f10f89021e0438e1c87df11041f784450cad10862108aa88a2f02641cc82f501c635e433d43198842016418c44bf897e145a166c0f5042609020aac099059a17840aa41a984e636cc28685af043606a2174c02505d10cee06a833a90270eb46d3444b825638742258031028d057e0bb8e1e80ff057c03f8443888602823e0c3870ab108ce26a80410f81069e2068233034d200e26a84f11c9e313a35dc4d5062212e4728817e85bf009c16f461d8c861aea064c2e1004e0f340644113808e044c035405b8ce6187402d422f81be08ba400c2450ff71fec0f381d316691fee55281d1154509163fd880103a216da064c245019120063fd8b2503c22cd23fdc7fb0fee00cc264809313aa274c40085470bb63042400c7fb0066024c03b8aed0fee) (ReplayFast.packedGroup 6 0x163a177c2a513c60b3410884550be10b7e1838a03078a0bcc18d42cf94020c1c15289e3030a0f140838991040627041678a0b0c4a0c840548a0c859f2854501831b054a278c0c28307020e264410189c10152283408083651d1e351450883090b7a0b7a166c9cb13fe0ce4166831f14020c1c50182a513c60614083899113a6080c0d581b5138227dc508822905b6191432a82cf03f10b364e589ff01660c7c50082cd13ee08a4124865d0cbe190c30d862103f6031424a800103390b3619c89ff13960c7c18382a513c6115c1e283fd07fe0fc40d581ad132204841778a1100460b3431280c51416189c720814702d612dc33987e70f2a1ef416e4339863e0a944f18221099a3a4c183431f84c2280c18382a513c638a418dc1e914250b3e13c82cf140d0c1e50181e713490bbe1e283fb07e20ccc19a836305d90b6e26a83e8859b0f1416642198622086216cc45702950b3e15e8a16859b0c241888313141618b450642a583c2280a150c14313a5080e01483c7079601dc1014289939a041c4c9428787e20c6a13ec4d71cca1b042a6427b83a22b7203fc38500fe058a138c3a312b108fe1e2845e834b104c671416388e20fec1c0845e82af020404d41458022005c04d411f890e0f02072c6130d65022614482868037183c2e385f0802b1c6400d8725001a03941d6871b002a180c212816b0256058c0a28a6700b21b7a00dc01b0e4e0224391800d0e4a03941d4871d08c611c437c87290d5e055a00dc0890e46003439280e507521c7423183ad0e360b3c16982d10036005471f85fb0e420b5c3498699186a047c2c381a501360e342af85f2834b022439180e5071e0b3c71f87210e4a00341d6871b07521c7416b87190eee34b2072c7190e4a022439180e50742069438e40e58e4a03943018b5a81cb05ac0724089801a1c941d782cf1bca02243008cff0e3a1c84670871a845b0c445484219804a174a063c4bb018d006600d8018836f0d143a84119836e0462072c2d301c9021e07f8086841b021422341a59ca600320d1c24f090505e63e481a282cb394c1064155800a1cea078c31f058d006600c8dbc81cb0f3c006408780c21a0a02ac0df09a500e601a82f306ce3844177401d8a3e17d2006c0e50e4a0074043814f00aa1c7c00d8015013a03c4006875500860862006c00d00361264049876d0072384a078c00d00360d3404980f1001a006c1a680931cbe0304086821b134103c63aa80431c2503963e2801d803a03940bc86030e95039600e8741010e015400e80e502ca03c4043814f003a1c7c00d8015013a0fb43a18099001a0054372806d106503960728748824710b41e140e58072021c0a7871f003600541c84087803a048c3a08087003a0394091874902da00541504123860e021a072c087034a048c02a801d01ca05543728743194a385c39641a9841e08441ee40e582aa015400e80e5035234fc3a341a988361ddc69740e583521ddc00e874718321a6c31780550dca106c0728ca50e5906a62c382cf04f90696043830702f300743a040878e1a01540bc801d0dfe1c7c3848087071e0e4c6f28704810f06943018086834b1c2420d8e5f1ce6327451d85350e0a0ce423182db03ce376a0bcc01d0f8a1bfa078c42d059e00341688015092206941db832f02f201aa02ac05501e200740d486fe80ab0154393822d047e181c3ae423f845a0154393842f09120e3c11f871f01320054078801b013a015439382cf0eba17ac3ba874d0a0e2c2a11fc72700aa1c7c16783d9017e1994375875d0eea10843a6422d8e4e182c02a41a98f8a01520abce5f0e2d015602a87550e4e01542ff801d1a021d22078c7270e5601543aa816b00aa00740ab874880ab03c439381a9045a005400d809d08ea007438f82cf05a208fc1dc84330a160ccc02a827b04e20a9437f4271859e38fc13882a58bf6272472f427187361d143a38dcd0d46187c0468db4847f0b3c71f839b1bc608fc04c8b09138a397c3a2874705ae1d0a11fc2cf0e0a1bfc383870305ae290472f422d8e3e08b423a83bd002a006c04e871f073600744e28e5f0e9508b604c870c83531c9c183801d02ca1c7c1cd81a90e81059600e874a82af006c00a827082ab006c00a82ab02d608fa078c72702ae08b40aa82d901e21be20aac015003603c404e871f04f626fc51086f90e2a1ca41cd82a502aa1c6c0b2872484f7026437c40f182ae006c00a80f102d2027c756422d8e4e08b40ab871f05a60f1c00d80151cae397c04e86dd05b23a02116c727045a0b4c1e38e5702ad09c6155823f813e3812116c0150036027438f839b02ae11d4006822d00da08fc13883bf1b5a1c32138c2190e06016453386090e0108fe0ab82d90df108b60ab8165045a0b64386422d82ae059400a801b013a1c7c38682199d02397a0abc01d02ae1d2a0ecc697024d055e00e800d0956006c00a81650e86072c3a081d90dca01b402c815702d61b842a18a6482af007438f801b002a027437f809902ae296a0ecc71f003a0e6c167801b002a09c40918e3502e6027437f87471d0202640aa846114422bbc2e1822d0e5905961d98de2810f077472f401d810e05943c38165010e1c7c38c801d04321bd40ec87830f16107416782d305463604626869705b61dbc6f2805f071e05543b34219859e0fb43c1878b1c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x341b1831d17d212e4543800d069a09bc5fb863d05d20a063e18e6684df147425c800d069a3a540d68b87007e19143488536834f2a1c0d382a884b3334c17641db9c8e0f1a04fc56305010076027809e801b007400681db04b20dcc7478bf71c5206ac5c3802908ea0e740498ba100ee2c1c16d864d0cd609bc0548bf084df3a3c5fb84c91c8a0eb45f48bff096e3084401837104dd0dce12c8029073a0b4a15ac37304f9096615a8258875b157c6c442b580662a1c049807705690c7663f8bfe84b32a1c0d3c0a704b20b4a089c11300de0c7419381a6855700a474242a997fa07945ba4271874209c20edc00d03b600cc1ce821283b700345ba8bfd147228ec0ed8ba104bf01ec148400d801a2fa41ea8ae104be0c84154400d87aa0c24570825f1c4a061401681eb17fa1324155832917ee12dc1e381951c7201840d581b1075a157c5c38bcd001a2ffc62d8e67041e1aa45e1864303310f5612f83d516de00b41e3852715c202945838d690c46071a1eacae103d62ff2140c4d9036a346a12fc58f15c103c62638d7c803b03c400e828119ae0b5c12f85771c520b4a12fc66504bd0b5e51c8a3b17fa084c0f5829100f62b8215ac0a7160d0a0629d886884bf16ac57040e181562b8200ec0f1003a0a0451c8a3b188e097c51c8a3b0f22084c1e380e105690b160568ae0857702bc5f842ab95c20aa60568bf084df0c241dc40f181e2007445182ab02d60b146a6820b19b909667238b0681e303c400e40f58052052a078c8a3102e03c415482c304b203d2078c81701e20b0c07a826f109503d64588003118103c640b8b5302e60a7415d8d0101e2145412388c0803b007414080f500390b1e31e8bf6850305b45a940f5914605ac5a9401d87aa007428385411022335c33280f5088a0a043cf40f599ae19942db80e30b9224f4481893101ea0e7c1d78bf08507398c40840f5927a24c407a8946850301c42818a8684bb1a8443a40f191ce000c479401d87aa14c4078860b0b7207dc5ef82b71b9e09645a9817309da097427f850d0b0e10a45fb82c717d222c42c58129096e0b2c16b828102a6175c0c186870932360476986370c7e169c2d486630db618a400e828289331f8c0d287ee85af261416b896281e3182c41a81f717be0adc6e78259105e2d4c0b984ed073e13fc5f8842901e21262298c53b102e2d4c0b985af118113b60388a870f4a0164436449989da20ea1eac4990b6214c42e585c30d3e0ac41ea8bde8b871a7c2e145cb8b62170440845c9800618c22e1c82d056220844138bde8b831ebc49d45b78faa000c3ee45158a2a1fa22d8c53b117d16be3de896f121e0c5c3f444998cca1264283458b8b16246a2d5c0710b1f02ac543454d9056255415189008a830acc14f8bde8a7705dc5a9453598aa18ca298c17b16a5145600187f88a0f0acc283450b83c62c9a25ac3651d0d0d4663585468577142c25a82bb06a1142e5a28bcd057a2f1a283c1f717bd140e02c8860896b12d45ef44ff8c12170227ac1e316d10c7e2da831e89e7084424844a1890e0cba1ebc5fb07ad00660078018836f0eb40db444b82d6112a235c3090ce1097e098825e814711ac051426984d21f2a202c4050d9d0c661cc8318848b2a4c05382448213042419a443f814a297a1ecc43f10350a6614c84a10a060f6207fc0ff033e0902277c5fb0f690cde19b872e89db0b5c5f444e78bf6165c0fe8d1d0d29097612e8db2877718d41dd43bd90f60ef2269c4590bd912d615f8b48895f14ec2a044ab96de129e2bb82d288fb17ec23e85ca894306f473b81ba893305cc5a944839d2e0f8a23fc47f03c2078c56f447f96e6079c55a416f82de120c0eb847e8907120c5b6449584c238a2248c5dd052d0f1e1e38ba103ce2b2a241c1d102dd11fe0e78b9688f316dc224c1e103a22c92169c44903a21eaa168c2d105a60e1400644658efe21fc0e881e916c9111e0d98e94886f10dc0f381e915a510de56881eb179510be03d81cd084314bc2f744178d86205a209c5dd06f110461c2840b9a9237141c343e784ca35aa1efc1c9010605221ecc4f70961069623281a483ef07dc40b43d78b2e13ca1e7c3cf15be074c5cf43cf83ce074456443c783a6074457043c3878628140f389a68787074c0e889ae84f70f0c1e381d304f50f1e1e18b9b03ce2b1a1e1c1e903d6075455e43b7815e029c27a43978986145214ac13105290e4e2738e748723087437e8147002213fa136c26d1c42046a1c6c1c91b8a071c09d845e8703022c69e4377886e09ac68c409f8102027a1a7c79f10a6091c435434589363a2219cc7f31bee104420b87f8863f0684121431b8bd2088a183c0410c2d0bbe22b8db885bf07ac51742cf84522222166c18907920f1c29384c9096100be1e283fb07e214c4073802f06690a9626884b50b7a13ba0ccc22909ae0662150c0a51385082601681b10b99031e06382a1060d031e501831b13960c1c15289e3078a0bcc50582cd0412085c4ff80c714290b3616685e9142d0b365008307078a0bcc50582a513c638a416689cb07fe0fc450a82cf079a12ec3ec833902410b364e582a513c60c1c22a83c507fe0fc418f8a01059a084450a82cf05be282c1e684bb05de38a419c81210bda180c3f84339860e0a944f1818504063a3c0d589c1142227dc2de82db0c3a) (ReplayFast.packedGroup 6 0x9260a8818f0bd21334749821104922b3c0f48acc8493162c0a8818f0bd213347498437032a0084746821b09be2a9454e8a53057a041c56a8227844e092432f85ad8c42031226fc4370b5a0af42fa439789be0e5a2fac1e914ae2a7c571810704f2089c0fc8c63049116b60f48aa6831f05442668e9304360654003818f018219041e344218bea1f321eec1e703a22942151c641084105462d684c91c52065401b81510c0a180c2ff8c570b5a13240ca803707ba001c71482a31bfe0304320830b130e201402189808b5b16b4749849d0be618143018eab185631d43fb81431bfe21cc43c804310111a564c38923131e39bc4204693979616f45f9461383a207a45d945ad98563a9413d458b842a085c2d680330c260542185c3cf0616162c0e98b11079a2e52309c215057e0a8a2d6c215042e06543e384c9057e365a185c1e70c250a8e0a681471c523a4c2668d14825304a4151411d861616b200ac0150239037600a80dc80cf00540334139802a04e2296c0150a59034e00a80d288db00542364507802a141a281c0150a050cde00a83368533005414c44af802a12ba23ec01508f90e0600a83808d17005465a426d802a09b2343c0151a2509a600a8268811700540454683802a34aa202c015080902c600a80b08cff00543d14679802a1a2a05ac015016919de00a86b68a53005429444fb802a13ea339c0151ac519c600a8c6e834700540d14509802a1422332c0151b29198e00a8d168a0b005428240d1802a034232ec0150d6105e600a81788c7f005462d463d802a30e231bc015183d12c600a84b0803f005400f4635809e06f223bc1d108ed18ce24882b68c63074453445c98b9222a20f9c08f012207ca317cbbb162a0f345d441f3802a34ac60b41a7834e2dd455b81f316f1069e0d381ef03da2baa316c9eb13da117a2f5c5eb108118a63148395073625b2314c97b074225a2313cac503ce2e6230fc189030a203a30ec16d1bf90e4600a81891bbd098e30182c8825b00541318679192e334406a867b08ba04bc0968029072209b40ca8e2919f1186e095816d0291186630a821b0be5167e2cf88888b970c34546441d8bca0f1a15cc175057104760a6811d083907660a981d88837106c74e441d8122034a151c2a30b96350a0acc39b083a056436644e78c323142129c1310bba139c0fe82530b2e192c7688c2a8c2f07a40ea8b99173e16f45c64213842607440f48bb88c2b19fc30a8b7903be2d9a30ac1d703de2ee21ccc399125d184e0e88a9b079a2b02306cb33161a041c5304609954a078455045ad842216b2241c48308c917862f087fc80cf14240df815500cd09c61388961073e25b206ec0dd19290c6618c80a701562a6229ac535039505f6030817c8c0f0c0c61945eb818620da06ec0d701ba17aa2fac7d100861e4a2f5c11d1871097612e88068bc3030c3f545ad841e32ca1bbcc910b2e0ddc2d6878f19f63a3c3e945d7873625122ddc18b198d145e1e688b889df0b4c2178b6e87df1d6c5e641af87e60fba024c1af0091139e12984e687cf17fc1f3449983561262078c36701e10e4666e839080ff01fc1c4446b820211aa273c4ef09cd11a61cd8934887f18243d9442387460e8449343ef87e20a441bc8c488577008c15d4319887e2962071c2f5073211a421180e30132145c18c8d470b760fba2eacd6d1a4d174e0258c408b9b024c6aa807707fe30fa123c7db048e22222e5c5d70d79172615188108b8725c441b8153122116de3fe879900061faa2d8c0a9015a29322d4c16d1a52122a286c50d0b5116be2a18d548b570e541d089428b532fac53f831117c1169e2d385a88267074c56c40f781ee04ca2d4c5a915290ad629382b48b5302a456c437d801e3782106c37d0419169e05680a51601078e4f381e31359163e03b8d5e8a7714ec0a6458b953a2b5c1e68ade8ac700cc3f0455782d60532090c3ff024115063db809c81a7023c0698d948a77052c095817a865306b4194802d186d14c658281d515f10dee02386b8813f0754539406f805a027c19483bf00de09bc1bd4429885210cc312428985122872296c50718f114560a5801908ae0a42286c50d17c60c4c53e450d861a0c3c540407380e6382a206ca25058a2d3208bc13f0a560d2a088c117022210321eac4ff07a9141e23987f48a0734ac0b3434b86960b1227fc0af01562b62276c4d90986146225cc5570a5a31543e042d185a229fc0548a5c893300b473c446d8d6e0902222c2ef13590f5652980ad0ca50f461e88a53014a29721e8c0a701562a521b9c04d01390dc60578b4c85af28dc51183cd1399044e281879e809301240148112826f388c63b846d026e18ca168c0af014e2c02162c13f08bd0aee08380c4856b17e40f8c5dd0719069e57081f117f9003615d8bf1056a2fdc16882d7034e0034162834d06ce38a45f481ab096e0c345c3831d89aa13c435486ab0c8619bc0cd800180020b72168c4ab05ad0ad616b8c6d05762fc416b81a7001a0d345ff82d10956061401684c91d1e06545fb81ab170e0c745d083c70a3e0d9c15a8be9160e12dc186804500ee399c00f80cf0d561e74591431d8aee0b1215dc2d7001a0d9457083d105ae00341b281da84df0114037409f8652027a0d3c1a7150e0aec006836501c1069e54380e117fa069c1098a870576)) (q (ReplayFast.packedGroup 6 0x16ec1a284c90cc6050424f84b10a4a362401986c70aee117c2928d77077a0e3c2808a24846b15dc06e84bf05a5069608b80dd0b760d1424f82c30d8e0b0409f814304620bcc2bb84bf099200cc2588d891aee14941c783bd0a022c745f7851717c1045e3018577022e05dc164411781ba045c11181430591045e06e85ed0bb210ec22784550b761094653899d0066158c11782ed1c52024c713826309ee005c0b9816b028608841038237046a0c0c0de806d01d20c9c08b8b0707de0f6208bc1d1176218bc0d240dd898a17a42f382c90d8e05cc0b5813f133a002c2bb848d0a720c5c2af855b0a0a045c1f98401136200cc12c8e2907020cb403680dc8a0b156c2af800b133a0fc41fd83c9005e073c196865d006638a403683e6822f0c5c26285e90bce0b2400581170b22197218bc5e9058615dc164816b027e002c26285e70d8e123428283171aaa00cc16943178a7217a42628401136208447148317070114161fd83c9039e1a1c1088e29062f0c5c319448d933a36242a3848d0a0a396c6bb84710066073c22f4505891a0ef41c78bf10a03139c63581d1141d139e0e880c689bf11446aa44db83ce074455f44d388ca17a425fc4b508ca203c0e789b1097e088a265cc6b0a8e179463944bf8bca054225ac2610c062132048c67b012111f62e8817880b70c44174802500b507160a48e13025e07121c7c38f0c5230bc138447596722d340eb8b28800711d4001405387fe0fec1e580528123024423e42ad89920ab2246c52509a613142a3447d8c7a0522044cdc5011211aa236cabb03a22b42143c287091111ae6e2837914da0712004c0170012024a233c2bd0299118e014803102351186739842f07c510962f684250be5112e5a98b5d03de2caa075c49d01d5042e2dd810a8133354c04c42278b76089a21dc5bb08f9071e0e3846484cb099470e426b830e09aa21bc0330b1d10ae0c5857f09610f5e31e845e83e7165c2fd85f307ae16ec0f94137810204da037c1b500dd0c0e2a88302884b1764343441b8d0e198c2f744158b2612c2208c601081f187430d803102da0ed424683f908550fb600c846c87cf03742ac43db818e0f560e881d5145d0b8e019802d07a908f619f823c81a30b8c0688c8087a739a4354405380a6007a1dbc3b713de07a44f343b783c20794517439f81020ebc2378dc505220fec20840f5805603d403640db81b6033c00f4395872a07940f48a6a872b29bc0f08a8286ef21841cf886286a718240f3850a8683033c06d839086070c0c18bc4f71add0ae66f3838a8387147c03a81c284d701dc027801e84af19c414b425384a60edc329412187e20482129c3b70b6108f611e85d500d908f602285d283b32cc41148b32835f1134050834710260df20d2c8af07420e544b940d19a9603420a9c15f02a60b520afc3a1117d054e45f85d70f6e24ea05ec0bd003d04b62ee8294824f049c0f481d11745049e5ed81d51725048e51c81e71375042e1f883c9047903ae25183410ce5038e27584b081bb13dc26d40d795aa074c5c940d38992061409f8c6b1c6e198c63940a3826219fa032c7ff0fb6000c06980d700ca22243fe80a31bd21e62032cca500ca1e6206bc6f10bfe09a43d340d38de2034c2ff825281a7000c23a85e081471bc4096406580ca1f6c00184611b82322c3e74065802a1fc40328d53117d019600a80a30f32019406f8c590f9e07643f240a388ea329404cc6e707b6183a00ac01502e6337c00a80dd013200540b9867b04ae035464b8cc5020604bc0d7826d00420c6c2324099821600564aa8015117e028c0b4882b021e0264061893b1202048c069846302bd028e0518cdf1201028e00a88bf12aa0c544158099991611842318153129624ec34b8467024e24ba00ac9550eb211d46438681086200540ba8953029e035c2d185c112960ae41d88415128a24bc04c82f506a6153405180eb01c5057e1d0859e818724ec06189528247340406a8d0f04d60dda085c173199d005641580151a1103ee0e88a6081c733a44444003917e05dc30583ed0c0a048c00187fd12ca11ac05fc2610d8d000e45f81770c0a1f5c66683f908de0fc407d831702460fb405f87cf121620a400180e312220e9c48b40bf917e182c0bb860502be1f5c66683f908de0fc407d8317071e103c1f6810b034a16dc3ff87f10f320e9c2e287ed0da61b5c17a8c350d0a18e421d80be862f37fc706844b085e0d9430c41a5917e042c0bb87d707ce000c071831712e20e9c4bf410b8c0a048c1f687e512ce168c76983e681f7042c6b040bf834a161c2f98cbb0292051c1b280bf01f61faa0d2c1a507a61fac05f8147096a05321f3c177199a0fe440c8425182d099605a8dfe84a709a475583e704ca14141a284be83e716642cb86630bd904b60b58e1d084a07ca06ec1730259034e2ff8015029e1b8c1294015862a20ac00a8605107d024604880d2802b20ac0b984750bfe210c42085eb025a05cc06a8cdd1052140441e846104ae05cc385801510620b041d1829d0835035e66c8e3501ae03740a684e7099509263b4801e847b13ec113c68b0b9d073e06381d1039e279a0c7c25d1016205443e8c8b10b905460188141047900862c581510436133410881951d1a3a4c010818f0bd210dc12481e703d62d445e08b2115060af4083822717b5) (q (ReplayFast.packedGroup 6 0xc1403f83870a42154c26c80450379021e05080870aaa17fc33c8439067a0baa0d1c5670aba1e84257417985f2053424a80f3027e0b040958131056d03ce0a682f900ce08441078e2901e6068c17c8067041e053424a80f303fe080401984c9001e051c15e853d02f103ce033853d029a0be42648603041e051c15e82bf099603cc096c57702590afe033808f089e072414a8e5d147d0a2e06381d105ad053617c820f029a0a2c0a5414d860e019c29e85e505f200842ff8605041e13240a682bf0aae0a540a580bb0032035c0c8847d065f105c6fc880d00862072183c2f9041e119a17dc5e907c50be626982fb02ea149c2bb82f885f70a341bc42f9934204e41c6428b88ba114422b828b0f750bbe03d8d3a85bf01ec13c40e387f60f2407142d98b5624e2167c5d7117d0b362a18066854704c419b42a18a221a22149c1ad072d0a2614481eb03ce2ff2144caeb03d22b8213cc92d076e0a420bac3b708ca24b412f83e2823701ec62a852f058903562e4888e80eb01d421881750da2099c4344075867603540ba843108de05340a38da117ba046c231807484eb06140c4846484bb06ac73d42418732251211fc38f068908de13a8220846b00cc6bb421998d631cc1a541ef947227cc0f78a4883c72e14582823317e5078673982a2837330ac0c0c21b018105f6211840282ab2fcc10c8be4827306e40f381e28243011400f407586f618f2037c173078a2282029c0750242014c1e28325042e086c62b81390422143c0df81e900dd048603a805300760f1417681850436055203ac05300ea04840d98c568243014c01d8075078a0bb40c28c57042a048209cc05318ae02e427e82cc80eb014c1e2807507920bb40c2845518ae13f409c40b9878a031c1ed82f3017101d603a820f00a600ec1e282ed030a055662b812188ae0f2c1f8814b00320d8c0be801e81ff0354110407580a600ec1e282ed030a0f2c1fe83f118ae01d41ed815500de07a450e8a19135a0d8c03d801f01fe05f428781ad111208a44fc407580a60ff462b803b078a0bb40c283cb07f60ffc1f882f306c202e406382cd09fa0cd40be81ab003e090403a812118ba22241148a1903ce26a2090ca1d03ce26aa03ac9a303ce27e2037c05318ae00ec1e282ed030a0f2c1fe83f1143e286c1ed8155136e0d8c03d801f01fe05f428781ad059e27ea029c07500de014c15680dd82aa07844d6405387fa0fc40378215043604841fd832d066601d405c80c7006e014c1e58193060206ac1c880dd02aa08d4166415583ce0b7a090c0750172031c037821b00a611541fd83f11d1e0cbc0aa85f0811b06b474a407580de014c0a1825b100101be0468211024201bc06382d907aa061410181811c52074474781ab139a288c5148a19138627e401382cb016601d418382da80df115c037814a846b0eb4275412185de014c1fd83f106660cbc090806f088a05540f0c1e9136d05562b48e388243023410b83ff1876014c273828907b6019c3d8408d85b2023416b83c500de014c1ed80671141023616c84e700df096c029c45700de052c037808d07620ecc1d2818508ae1154019836502aa3a3c2238e95035a144409083db00f6051c029873f0be217bc108801b052637fc0df81e9143e265c50d89cf147a041c13c8420837f0484144806482ab02341b28033030a0f2c1f883db00f6055400f406f8436115403785f0831f29240f48a3882ab0c04315406f811a06141e483fb07e20d94156806f06661424293810d8172031a037c21b042a0ab4046836501aa0ec41d9806f0932018405c80c7068203740f382a081bb26e44d989ab134626d44cd84bb0b7a08ca05cc1d303a226b2046c3fb07e20cbc747832c80cf02340c480dd00ce38e4633800f000e18fc10d810d0bf1019e06e8b6f06a6023429382370a8e0e0406e83df097a131411a849f134208bc09e81730d8e38740c485e5057a063c0e58dfb017207840df815500ce00aa0f0c6c71c3a32ac12e41b983c2078a0c7c00701020214624823f08be0fec0dc825d1956063a0dcc4bd03720be41f083bd05f50e062ff8598846f180c11b425d8f5221f412e880b07d621521a9c261004203745b780dd00420afc1a9422f8a2603040a584570f75023606e808d0bd20f1a046c38103a60374407808d099208bc1c08547078607444d68c6b027a2a921c0c22f01ba023440784c90a8e0f0c0638c6b027a2a8c06e880f011a08bc26485470786031c635813d03ce2cd2161c1d30c4d08be06e8380811b03740a682c301ba0f3c407822f05da0c2c457814d011a155c28984c908da0f640ca83f3087e22ec2de83c70ace0c5a1f9c177117e20f42f680430bfe261a1ecc0dd101e08bc176830b032221221c7c1d303ce2e521c0c603078d0d160e88ac0862f2b140e88ada85870afc1e340d789b6035a131c9bb056909664f989f508bd08de06e8b6e83c307844cf423588fe2ac42de8b6f057e08d40f384f4846b2b440f08aaa826704cc5cb40b7817602dc11041a58a02289c5128c6a82830984010411783c218c206ec57701ba125408b80dd057e0b4a08bc0dd04c238a423c40dd81ba16ec08b8345034a08d426480330cc617b415e8141028e115c26f4141846a037408b85bb068a132424f84b10d8e15dc0a0823708e238ac3148501144d08de11a80dd022e) (ReplayFast.packedGroup 6 0x69422f4091955e319c04185f91b8a177412c81ed137a098a024c00d0086012418781d114f1016e0218049061a07445da404983a22ea2021c1d117610106021804117f201245fe8565114901265f680ad015202bc56e8b0515062d44024816d0cb101260208bf917da02a458280af15062d44022804904123524232404997da2d440568add17fa02a45828275015e2a0c021804117f228bc51980490cda04fc295814304ea0484022802900ee0e0c2a882c50f1a31a4199858308ca12c426783690125012609f852b008a0b3c16a815f070624ec1b482c501a20c9419182e50c1e178c113404380822fe40218d4904f62d440b5804917da02bc32c8a82809301045fc837f00ee032c0b58bfd1c9a159425a8a8300ca09745e5404380822fe458280a916a22fb45fe856502ee22fc0b58819008617fc462404180822fb40ba8549015a02a405782e315ba2c145418b5100ee08d40228e8f009215c40a9868102da15046b4404182ea016c0488b85035a2fcc0208a83014e2c140558add046a0c7c1a68be505d212dc18882808123016c0208a8301562b740538b0502ea2d4401f86450c4219bc11a831f02860d345f28b2102aa0b840d98bfb1796084415d8bc080b7211c5a880cb00822a0c0ba816b17fa12d45e5809101562b7403b831f046a09745f2834d00ca15b41d48bf3013a00f402d409180820c5c541404182ea01047478bf309a2024458280cb09322e141f486450c9a193c33a8b5117fa12d415e8bcb014a0a940e081c3054e2fea065c17300022ff2048c54902ea0104022804904f62ff4000816b02ad01260168185024208d402487b70bed01267618d6902e60242020c175030a041413d8041024200b40248d6901963abc0a2404982ea03bc0da8bf300922e14020810504f60c2419080ec81df01245c28041008a041413d8175005a09bc155830906422fcc076cbe5096e0c741a68234809305d40c2810504f60104090802d145e28cc0d58499186e10d40774041820a09ec0ba802d145e28cc0208b850356126461b832900920404184832117e62f2c5f284b71cce1ab43308219034608941254041960a2e6c28f8175145a28c40cb84d707d2010432286490c9a211c74786550c9e19d433581b117e6070c6108bcb0a9609dc1ba82a517f6086c1088b2117822e2c11480b304fe0acc0fd814f092615e4076880303c6107c6d88d4281df03bc1c94105838205d47478bf309a2211c0d881ab17962e140528b05020a2fec15286a90c8608ac0cc8bdb17820a14711410582ea00b40e08e8f17e606c45e581ab170a029458280450722086c1088c6902ad02962688175031a28b451882db00821914324864d0caa19d433582a517f6086c5908211178208a405981f903f6124c24b85790466399c13e854b0b7e0bd409480ed0d1a194405281f481db0414076411b858a0a3408d43338bbe0b1218fc363006a35da18bc0a7160909760838b2102862d4210cc02d04ba06ac24d819483af086c0eb85e916dd075e2f4821b094d06961fe80e282c7157c21e83b881a7149c069853d1001034e069853d0a4e14e409f8e2b18d6073c1fd8521086e014c1dd40d38a7a149429085270a72148c25181d708de058c10c8317027e034c029895b03490c5e019846f09160fc46aa4287891e04fc1434219862e148c290852503ae058c237853d0a4e14e44ad8cc1027e073c10c43178a4e05ba0ebc5250a42075c6d3853d00ce149c29181dd062e04fc10c8053039d0c5e292852103ae369c29e85270a72148c256899d0c52165423a80330c790c1e0e8860c83af14f403385250a72148c0ee8271081a148c29c853d00ce075c0ee8271060e00cc22b8d54860f149c28041d7863e14f429c85230a4a1274033852703ba09c41838317099618b40eb80c6863f14f429c85230a4a019c29381dd04e22894162847482c70e241c2816307ea04fc2454317827e11d2183cb7717e2075c5d842eb8062024a0f7c07b0bbe37140f78ea3058a112a16fc457026211aa16bc2df08c90486014807702410b0e1fb8da8857f2c6c5878b1f0d762c8215bc363006a0e72136c177000108e65e481d1171d08c611882391515095611886530473300c1888c06846308c45448313180908c618785ca840306c4746409180ba02420ffc99703d2264a0fbca4503d228a20ecca4303d2288a0e2c56d077d068e232827b1d263a542668178833b074453b418b83a22c4a0bcc14d0c2e11dc349414d849a07a40e88bb681430b0c18b400181420004079c07b18ce02ec75382908177277c0f489d6800302843fb806700fe0d9c1b280010b422c9c5a68b41169638a424a8b4506e2298c0da81ab169e2cbc25b830d09aa08a41e984f080031fdc033834d01420d941b3807f089238a424a81d116722cdc00080af14c100060da81ab16762cb425b830d09aa076427886a90d56190c3378001033902860e287fa810f01b41294003800601fc17c85ff042230ac2f88d150826083c0a382bd02e6049c0fb80870672205423d86970bd6170c3de8694810f0be4010825500fe08442f8820f082609ec0198d15028e0af40c580190cee0c7c0c9866280ff181417c814d092a03cc09f82c1041e02ec0c580791c5209b409580670066007c22e845108ae0844118836506be13240bc82010cee067c11c81a3010e)))) (q (q (ReplayFast.packedGroup 6 0x443241998002183a0b8c001056505760008846823300044524113800220aa073c00112a50356000894a819700044aa40b180022402051c0a300020ebc1da807502260ddc32940a3800201d40384087800200ac1d78013076a15c42a78551016209ec25c81cb07ea0c1417e800709160504630808700ea01b40514087875e05c404340b180260ebc74b80010b52035415981268137061417e842d065a0bb426784151ce100ae1d78d33076a11bc01580950136114c22c80b1036a094c0198d548163130c28c84ed09ba0e2a04dc3af07120e1c2b08de6812b0e7c04a801304f502561da82348057335c2b083af05fa0e146998053036e0614058850f085a3acc1c583470056116c0008cd70ac210b41da80750c36052c0d78ecf04363ac4762402b800206142378033028614b42d985810af601d411b401380020ebc00985670ab6123c15c802b02ba0acc2ee84891c8e0fd41c2845b0c9500ae1d780130ace156c1d582b9097a12241fa84311a9e026c0228071023200ac27b81b50129026e00080130ab60ebc2b3848907ea0e141a3845b08b2353c2188d3307560ae4207809b009e039c2bb83e50296319410281fd04160a6408980ca81cf0004009855b075e159c24483f5070a116414a84310756050407380590f61039e000840f01aa2a3a04ac22308560872009c01308b2116c1da83af012a32340a086011aa2039c20780a309120fd46a783f108de0e34000864a8147000415980d50461004e1d7860109120fd46a7840f076a02546468d5101ce05041c283870026352408b84c90146000415980d504a904860908388812b06640ce855d075e00a41da80951aee33d20cec199075e0eac04a41998c020ebc1da81a3033206142b985210aa2067432e4199901e04e40cc41a3899212aa0d0ce47101d06760c285d9011617b20ccc46f056902561da86811a8900ee2a1809508ba01e46cf83e30766133c01d867d05e101e604a807908a2115c148818f827e1fda04ac54301290566000819103ba0d6a04ac00102b2063c04a819103ba0d5422f841304f5063e04a858d02aa05661f18095831e06640c284cf0cc60d9c0c7819902b202541ae8035033a138c2708419030a113c22a808f0a0e19dc72c8188833b066462b84f706c60d9c2b84159889e115412f4095831e113c22a825f0332315c2678185031e025427b8662812b00040cc83f918ae133c0c2818f06ce0d741b183b50aea15c433185491c7a17742f1819d049e099c15781890cce228c3d880950342056445441a18002227a0cfc001114d0676000842902f2229a0ccc367031e065e227845504be11920c7c367031e0edc0c8c3c500a618920c7c00106ba077422f41138002044a0c6c57d0d1d045e08b818b866205020c4c001053e0ac409341878ae217a42b94181811610920b9c2c70ad61432031cc970f36018c0b9417781a638da0b9c05d0c790266000809882df0004157416b83aa01020a0c0011139040e2b38569020504b6014802d07c504a6000823d0481045e0b78b630626045c286410397d22a1c1878bf0817b04ac28140918c7a02f203fc0010d69019e00082d9074211a2010c02105f62dba010c02100ce17a413d40678002077410d8514804300040ee83c70512149c2f38123071900660c281890201000e25581288003008400182f9000212d408140038042000c30a80190042000c0f7401980fe000e0018067004200642378101056a024451c400380060064098814b03ae329a00cc57700420062094c2a903d215ba081c21d043e050c0eb83e280ff069c010c07f004102fe71487f680ff040c0948c4500fe040c09480bf025a063c044412d947607a452540bf80fe05cc081407f820602fc001807f025215dc09f84910422329a03fc0bf00fd04860408442821f179c22f4103821e01fc090812d020639ca090c003021f09840bb82c08207000408181770005040e08185dd052a31942bb82111855040e136807f80fe000c2ee810302523192081c0030302329a03fc003041e030200cc10100cd000e00c8141000604840b582cd00ce22fc087881880330064407810305a5006600180670c8200640eb8187096a01fc10f4187800607345b7415382a601040ea8b1082eb07545c641738252084a0b6c1e90339054e0f4818a8007000c1bc800302a60f8c0aa815f88a20b7a0a9ce970005040e0008143096a0be410e400382ae00043018129096a09d4755846507b609ec0938021006604fc0af85f10422054c0018103047633cc045819f04d61a9400f855500fa14ca0afc4650042064c0ab84b504ea000c3314157842617cc743842f1caa11820aace550be104760f58ada8223329c09884f28007084c232819107b63aac13d8603000204a4093811d09ca044432d826502a6000c11d411d8252049c000860308ca3aac0aa829304ca054c11d811d00050556094812700023aac0aa8409080e13a4121815282ab04a409380011d5635bc0a941118aaa13642728e6b09c613840de811102aa30c4132808f089905560368c3d02a70a74132832e828b198c0a285910bd9053e0c2821b04220fb20a2c6630c6e17ba094c2bd0001048600082c8820b0d0c362410185a611942f289e1101e073c1af82c508f103be1b2835f050d03b614e828f053d032e1a78a7a8153061c0d0808a814b) (ReplayFast.packedGroup 6 0x3ac07b83e7030d03b62ee8c2b04220322051c07f00661804000827500f60e7474b8dc50262040c0e4807902ca017c26684a309520da40a081c5034a0a8c0fb81d9062207fa03fc0dd0003000400185670ad6026c6db80f1002715dc08b4001823e150c00986010ad601fc02b800d0662079c00080a280ff004c2f281a50a860034019825b09ce16ba009c11f030a14fc2a1800d02461a1c09b899d001200cc12d82351c52015c00f811100fa004c02d814105fe36dc17b8e03075a35bc0b782070cce03b403f405b8612058c02d4013801a104400980bb02e2074457d4137834a02d208fc1850ace15a408f8e2903b6094a091c4a50b221092090ce8f0135047e29c856709ee060208ec4c706c2151a08dc30d047d029626485271c7202142ae80a48037006c0cc84f90cc5037606e83e304f606e40d2846a822b130c284819481ef130c07b8e9481b30f2c2f480b70995030e4d881cf1822179416940b582460ad41e340ad81860032018c12b08e638340a3800b006202d404985cd01b2177405640a395ca295457383310145035e15a80bb02e2035a084ce1305d63372083c1b11c5103fe0b884c081c301ec0d2829081bf0c440e881e9174d0326098829681871efc0ef822d181102ee0db81b4815b03f40b740ab84a203fa053c3110141027e06d863e811b06142e384fb041e161203bc4d90cc617c42f785c7007f121c0cc40238bca008a01ccd5301be34140d740239cb21eea006c039004600340788d3f05e500762bb8100801b00740908023097a00fc00680230072023401180391326265403b8a62811b02bc1b88a27144a01de09f84ca807f008c2b38bf1015e2a1a00ec023007200741b284bd0ad200be0698546804700e405681a5007e008c0468077003a0c7c1b182b70a62029c017403f815a01dc13a80390792064400e80bb1d2a111c2618143037e13dc2b6841a8047030c3fb80c3007202b40198077028604fc32b8041013e054c01180ad00ee09d401c81d5014e2dec298831f046a2e5400e834d088e130c055818d0a5203245ce824d007e084432285ad1711030e12f8038815b0b5c01c407780720b4403b804103aa02b45138a2505222e5a056c04103aa00e41688077015e264c4ca829114e502ae020809f02a6041c0ba405798c234fc1764055834a1eea01cc05701c202b401c810900aa0d8402b80c307a202ac0108e4707861fec2f286c902b605ec09e8d0506160352055c48701562a92084c03907a209ec04080210207177c2f8403987a200e413d80f39c4606e41f1403987a2068402b8039018702ac4d64039815a132402b83d102060f0c0798547021231ac05580c3154a17f40ad8038818702ac55284870185042608183c681e7015c07980ac820702b402b8e3901e715ac07040c5834a396202bc3d1015a264c4ca8a530206074c0208a730a4e02040e58057041a396202bc3571cb101561b085690ad6015200ec01d023100be020839503aa096c539401d824200744c98995150e15ac02081d50189007609080a7001a00bc2b5804103ca075402b801d046a11941db892d041a04da00ec3a90766007408a814080af2bfc581853115ee0c4412d83b3028101561d982c7028100be017805700aa15ac16b405780aa00bc02b80f306c60ecc0a08a63169e0c445a54057805e159402a80f306c60ecc0a0818f02fa0d641a6856b0212015c4c98995018b097c53940578082147402c8057007e19143488621022a050c15f811d145628a408d80c5177d04762598536822b2e641888b94821300bc2b5816a81e70154019802f0ad6010412d809f03aa029c6bb8af880ab00bc2b5804101e60504081856b0082047418880ab15ae00ec02a40f380820474259830901e6135427886a90c8605fc081c1eb14a503ce53880ab157102760b484350602027202ac3e305da315c02a81bc805f048416880ad006a01dc017818501e6318417682e7084e17dc08440f380760482017c2d1015a01dc0dd802f0ae2314c23240ad89fe29fc0568a528027004c0d640bf890a1282039c683080a05ea017c02f0ace070201cc01502f500be017846f08e207042b581a3033a0e6c513402f8382040c2b580bf01e6062c16882c306ce00e401783f505fa01ca081c0bf028638a408181150635040e014832b1be903ce0a080f1020604841b2811e817f03cc05f847881b3003c03b80d88317040c0c54173969a2d2c1868b4e8207040c0b9418f950a2f9c1888bf482fb29c45bf8311170504e60c7827a82430cc4286814081ef13dc25840d981ee092205cc1cf0172083c14540a38622050204dc80f134204e415a4095842e085428985f0810f00cc7148195093a166c6158c75029900ae1e2845308ae014c06c8149090e09ca009c095010e00ac0098c7f07c5025604383af0822371409040878056004c232402b812a00ac1d7818500260ed404385710a9e026c0518033133a024c3388347032619fa051c02b00260ebc2b8854f04f6094c20581c905fa01d41be409b8056004c1d785710aa2153c1da809b01450006000817c81db000407641d780020a820e1c001048101d600080748187000406141c1800221a20dbc0010b9106d6000888e8367000412341af800214ea0d6c0010505006e000801a834f000416a41a5800207720d1c00110cd05ee000817a833b)) (q (ReplayFast.packedGroup 6 0xf5c1a380668013000c4078001005a187c0048011002e027a004c5e5000604341e180070012186c06b40098006203c2648001005a04341e1861f0012007c082863d06a10026001800b001a203c2648001005a0654030800904e1002e001880f09920004100802d032a04341e1861f0016004c00c85e90ad6006c05b801f00ba018c095807e803731ac3648e368033000c1e3401380061072005c003083a000c08683c3020a002c001880f021a0f0c0038e3718d604d406b400b800615ac1e340078006187c00085dd000e00b426481a50016004c0078019021a095c60a8349042219a42a3401982760694042845f00a6188c1be401398ce001c2ee80030025002e00385dd0006002c009c0c1041e0322005c00b0a86000400381a5099200b40ca81ab0bba0014001861f18ce020c05280b4801b04cc0f381d11585002e00385dd0006002c0608131041e056406482ef18cd002e00384c9000638e42a3810d0a4a0312003c0030135001600181210001000e2bb8001000600642a1810106ca0d9c1af8005005206940838e290a8a023c003806101a201a400f863d01b6036407c810f04d2035407381b3162d00260a080010746002c45f40078282000400180190a8604041b2836706be001471481ab034a041c74785450012001c0d3800b80ea04a2004c001005200546b440078472001c0e88ba515fa2df45d584b704662ce42de813f021e2eba003c17317d62f845808b81027e12dc119810f09960fba002c3fb00a6031c101838703a2070c5124003800200a44ce800b012618f403e8801000617740648005018a084402980b900de03d2002c9b1039e3962001c0010052024c06180010052024c0bb800300ea33fc1be4003800238a40d581a500ae05dc264899d1002082474781430052024c03e800b01a635dc00480031aaa0ff41e4805301c612c40a0855d00b628e2001c1f3034a000422a85d90bca179c3318221040e0c0c2da800302d203f41be80e9064e067c033804307dd000e07f817a8003000400280070006003400d801d005e12f42638013090e2004001800d000a001c00d8001003a00bc25e84c70026121c03d81090399007600d8007000a007200dc007000a119403d83b7000611bc148400d800e001400681970bdd003600284ef0006001c00085dd0bda1314077802e800700140018007000a000400d801d0aee00bc26384bd0019006e00d8005076e11944968125000a119449683b703e2006e002801b0bb617940e3401b800e00140008483039a006c08084bd005d006e0038005000207344d88101039e355401a800d80b2045a003c00501360f8a002c0330036001419f800706da0dbc1d280390c49001e00d8005067e11c401980490002132429e85e9000e08bc01182ad042a0644085836b074e0662003c01b000a0cfc23880490bca00cc086829b018a00da002c01b069a00cc0248001001a00ac0028245090e00840cc83bf0b720c2402980070a7a179408e8357018a01541e183dd079e08fc22f8025097604f416e830b0c8d001e219818504f617c408185db0bb235c404a8007022a133c11340058066012400285e50bc609ec0408102800b00ac00d803300920004026853d0bd2047400281490296121c156821503321b2c1df404d804217c2002c797000a04bc095837308b6114422b802b003600cc0248001001a132429e811d004606541ee823f009a0efc0eb807f013a2f12026c5fd0762120419e80a7028100ae00d80330056115c22880771b3d00de09580d680570124019801b011a094c0c280010292052c0aa821b006e13240ac82ad0056069406782151a96022400f819900a201340278485017e0cf40de408d8bca1632044c185003603ac02485f1020a1324156821501b61a2c046863480ff05ec3fd401b803600cc0008e3907860434264854718d601de095813101ad018e24387fa803700cc13d80f3006601240008253048a121c00d84c3099e016631d8198803700cc12980010092091424383c1030a066400d80570c7500ce02c825b1002003402c825b046a00040bb816d013200cc049807d030a015c0248487077a066431d84c300ed01660d280890092179403f836506be028c05481511c520614031800100b205046db844700ca0c1c0064059801a019402c80fa8153139c00640a3801a139c1624089834a01fc0198049001a0f6c0b680890bc604e432b809983d202bc5d6408b830a022c10b80a90b6a053a044c07f001a05b4000814d03a207a40578bad0fee02641b1814301aa2e9c1e6815280ff01ec2ef8049000215dc2f88597033201ec2ef85770be2086c0af814704220694024848700fe3194044805f88a6017a03fcc550a6a017e0c883688093012403f807b00bd01fe02483190102017e63381e080930f1c1098e29006606140008193042600bc1b283670a7a051402484a5028204541984001800201fc02f85ef0bb6177463a8212807700ec02b405f80fe000416b81a500be064c0ae405f80fe3a4c00080a301da00340b680330c0209d409c80f10be2176c2ec866301ee184c02f82350126015c05681410662380c17f85651ade06240b78166815b0c2418980ad0aca181c1dc405f84ea17642ed80f70c26116403c805f01be0502078c07f1d260004051813907b600cc13a85e30b22085c6aa86570536) (q (ReplayFast.packedGroup 4 0x169403d81030b0e04b404381ab0422133410d8e8f0bbe0d3400282750c0201e4004803d008a03841fe81d900be07dc25b856501c6146c00584d509a227f2005c00b059607a450d89cf13f6271c523819b030602cc013827d0c8a025c308400b808227e451a853701ca3982003c1a5000a001c300800308ca03b400685e3001e004400580050bc6000c232803b000204b418a806b00da06c46c28221028600c2005c1890156002a008c005001a178c000800308ca3a3c007820f1d3608240bc819e801f001400685e308ba001c00184650076180407683db000204b413a800f133a011c02580451b0a004c05e8441002205bc0d484390b11004e05d8171024d0046232844102c201c40a181b10441003600280070c02000c23280011d1e0f6c09682750be235546088587043608442ce80870b220024030805d08720dec005812b0cae03ac0c3808b0199002e0bd87f6801302440398664800f000c2328001000e06c40e040078006119407680050332000400184651d1e039c05880cb002a01940bc85a304363b4c30e8112800b000c2f785dd02ad000e00180070bf1000e00183c70006002c006880f099200040168195000a0284004803b0022011403085a702360502008c0090006203c000802d001600342a186010c3e179408683c3013e) (ReplayFast.packedGroup 1 0x603740d28001000a17ec08c4001800e01ec0018279000e000c00085a500f6040c002821b0012097c22b805f007e051a004c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19648 : (runProg 6 (evenMask 217) (s19648,get4 s19648 0) p19648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h64 h78 h87 h90 h94 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u24 (R u22 (R u8 Z1204 8) 22) 24)
  have u20 := (R u24 (R u22 (R u8 Z1213 8) 22) 24)
  have u32 := (R u24 (R u22 (R u8 Z1215 8) 22) 24)
  have u56 := (R u24 (R u22 (R u8 Z1217 8) 22) 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s19648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5196 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1284 90),Z6410,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2235 107),(R (R Z7796 u64 64) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5522 u23 23) u32 32) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1489,(R Z6851 u94 94),Z1489,Z1489⟩,Z2478,Z3682⟩,⟨⟨Z565,(R (R Z5713 u32 32) u56 56),Z565,Z565⟩,⟨(R u107 Z1819 107),(R Z7139 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2666,(R Z4216 u32 32)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5853 u56 56),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2035,(R Z7533 u94 94),Z2035,Z2035⟩,(R u113 Z2934 113),(R Z4696 u56 56)⟩⟩,⟨⟨⟨Z35,(R Z5248 u32 32),Z35,Z35⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z6572 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u43 Z2251 43),Z3413⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z5545 u23 23) u32 32) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1585,(R Z6917 u16 16),Z1585,Z1585⟩,(R u113 Z2509 113),Z3763⟩,⟨⟨Z615,(R Z5746 u127 127),Z615,Z615⟩,⟨Z1876,(R Z7261 u94 94),Z1876,Z1876⟩,(R u113 Z2708 113),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z971,Z6044,Z971,Z971⟩,⟨(R u8 Z2064 8),(R (R Z7604 u64 64) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2999,(R Z4945 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5307 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1410,Z6632,Z1410,Z1410⟩,(R u45 Z2306 45),Z3489⟩,⟨⟨Z463,(R (R Z5578 u23 23) u87 87),Z463,Z463⟩,⟨(R (R Z1672 u88 88) u94 94),Z6964,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u113 Z2551 113),Z3858⟩,⟨⟨(R u78 Z702 78),(R Z5768 u32 32),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u109 Z1924 109),(R (R Z7344 u16 16) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2772,(R Z4516 u32 32)⟩,⟨⟨Z1042,Z6118,Z1042,Z1042⟩,⟨(R Z2101 u72 72),(R Z7701 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z3073 u64 64),Z4993⟩⟩,⟨⟨⟨Z177,(R (R Z5373 u20 20) u32 32),Z177,Z177⟩,⟨(R u90 Z1450 90),(R Z6766 u16 16),(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u45 Z2330 45),Z3585⟩,⟨⟨(R u90 Z505 90),(R (R Z5671 u32 32) u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1756,(R (R Z7008 u64 64) u94 94),Z1756,Z1756⟩,(R u113 Z2612 113),Z4074⟩,⟨⟨Z772,(R Z5807 u56 56),Z772,Z772⟩,⟨Z1981,Z7417,Z1981,Z1981⟩,Z2871,(R (R Z4588 u32 32) u127 127)⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),(R Z6280 u16 16),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u43 Z2212 43),(R Z7776 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3151 109),Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5204 u20 20) u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1335 90),Z6420,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2239 107),Z7819,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3308⟩,⟨⟨(R u8 Z251 8),(R (R (R Z5528 u23 23) u56 56) u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1507,Z6856,Z1507,Z1507⟩,(R Z2482 u110 110),Z3708⟩,⟨⟨(R Z587 u16 16),Z5720,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1837,Z7152,Z1837,Z1837⟩,Z2670,Z4236⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5859 u56 56) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2046,(R Z7579 u94 94),Z2046,Z2046⟩,Z2949,(R (R Z4720 u56 56) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5264 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1362,(R Z6582 u94 94),Z1362,Z1362⟩,(R u107 Z2271 107),Z3427⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R (R (R Z5550 u23 23) u32 32) u87 87) u127 127),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1599,Z6933,Z1599,Z1599⟩,(R u113 Z2515 113),Z3793⟩,⟨⟨(R u45 Z634 45),(R Z5754 u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1882,(R Z7301 u16 16),Z1882,Z1882⟩,(R u113 Z2718 113),(R (R (R Z4420 u23 23) u87 87) u127 127)⟩,⟨⟨(R Z988 u87 87),Z6058,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2078,(R Z7617 u64 64),Z2078,Z2078⟩,(R u43 Z3016 43),(R Z4949 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5334 u20 20) u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z6698 u64 64),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,(R u45 Z2310 45),Z3503⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z5585 u23 23) u87 87) u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6969,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R Z5773 u32 32) u127 127),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u109 Z1936 109),(R (R Z7362 u16 16) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2787,Z4536⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z6168 u64 64),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7735 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3091,(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z187,(R (R (R Z5378 u20 20) u32 32) u56 56),Z187,Z187⟩,⟨(R u90 Z1454 90),Z6780,(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3606⟩,⟨⟨(R u43 Z530 43),(R Z5692 u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1774,(R Z7026 u64 64),Z1774,Z1774⟩,(R u113 Z2617 113),(R Z4083 u32 32)⟩,⟨⟨(R u78 Z804 78),(R Z5819 u56 56),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1990 u110 110),(R Z7444 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2878,(R Z4618 u127 127)⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),(R Z6316 u94 94),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u43 Z2222 43),(R (R Z7781 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3195 126),Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5225 u23 23) u32 32) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1342 90),Z6430,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u43 Z2243 43),Z3319⟩,⟨⟨(R u78 Z291 78),(R (R Z5534 u23 23) u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1514 u94 94),Z6870,(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2486,Z3735⟩,⟨⟨Z596,(R Z5728 u56 56),Z596,Z596⟩,⟨Z1853,(R Z7218 u94 94),Z1853,Z1853⟩,Z2674,(R Z4252 u127 127)⟩,⟨⟨(R u90 Z923 90),Z5978,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2050,Z7593,Z2050,Z2050⟩,(R u126 (R u90 Z2979 90) 126),Z4925⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5281 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1384,(R Z6587 u94 94),Z1384,Z1384⟩,(R u107 Z2275 107),Z3437⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5561 u23 23) u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1621 u127 127),Z6941,(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2521 113),Z3811⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5758 u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1886,(R Z7321 u16 16),Z1886,Z1886⟩,(R u113 Z2726 113),(R Z4476 u32 32)⟩,⟨⟨Z1029,Z6072,Z1029,Z1029⟩,⟨Z2086,(R Z7622 u64 64),Z2086,Z2086⟩,(R u107 Z3035 107),(R (R (R Z4969 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5352 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1442 90),Z6718,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 Z2321 109),Z3527⟩,⟨⟨(R u78 Z492 78),Z5658,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6992 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2576 49),Z3881⟩,⟨⟨(R Z746 u16 16),(R (R Z5779 u32 32) u56 56),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1967,(R (R Z7366 u16 16) u94 94),Z1967,Z1967⟩,Z2819,(R Z4566 u32 32)⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),(R Z6230 u64 64),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z2177,Z7748,Z2177,Z2177⟩,Z3103,Z5009⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5392 u20 20),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1458,(R Z6797 u94 94),Z1458,Z1458⟩,(R u109 (R u107 Z2419 107) 109),Z3637⟩,⟨⟨(R u107 Z545 107),(R Z5698 u56 56),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1781,(R Z7062 u16 16),Z1781,Z1781⟩,(R (R Z2651 u20 20) u56 56),(R Z4106 u56 56)⟩,⟨⟨Z810,(R (R Z5834 u56 56) u127 127),Z810,Z810⟩,⟨Z1996,(R Z7457 u94 94),Z1996,Z1996⟩,(R Z2889 u88 88),(R Z4648 u127 127)⟩,⟨⟨(R u22 Z1114 22),Z6336,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2226 107),(R (R Z7786 u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z5043 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5231 u23 23) u56 56) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1349 90),(R Z6498 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u43 Z2247 43),Z3326⟩,⟨⟨(R u8 Z309 8),(R (R Z5539 u23 23) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1518,(R Z6900 u64 64),Z1518,Z1518⟩,(R u49 Z2505 49),Z3759⟩,⟨⟨Z611,(R Z5737 u127 127),Z611,Z611⟩,⟨Z1862,(R Z7257 u94 94),Z1862,Z1862⟩,Z2678,(R (R (R Z4384 u23 23) u32 32) u87 87)⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z6026 u64 64),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u8 Z2056 8),(R Z7600 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u90 Z2987 90),(R Z4933 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1399,(R (R Z6598 u64 64) u94 94),Z1399,Z1399⟩,Z2294,Z3463⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5573 u23 23) u56 56) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1657,(R Z6950 u94 94),Z1657,Z1657⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨(R u109 Z663 109),(R Z5763 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u45 Z1892 45),(R Z7326 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u126 Z2762 126),(R Z4498 u56 56)⟩,⟨⟨(R Z1037 u88 88),Z6094,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2097 u72 72),(R Z7629 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z3052,(R (R (R Z4975 u23 23) u56 56) u87 87)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5364 u20 20),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1446,(R Z6730 u64 64),Z1446,Z1446⟩,(R u109 Z2325 109),Z3575⟩,⟨⟨(R u90 Z499 90),(R Z5664 u32 32),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1748,(R Z7003 u94 94),Z1748,Z1748⟩,(R u113 Z2602 113),Z3885⟩,⟨⟨Z750,(R Z5792 u56 56),Z750,Z750⟩,⟨Z1973,(R Z7383 u16 16),Z1973,Z1973⟩,(R (R Z2839 u87 87) u127 127),(R (R Z4574 u32 32) u56 56)⟩,⟨⟨(R u22 Z1101 22),(R (R Z6260 u16 16) u94 94),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2203 u110 110),(R Z7769 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u126 (R u109 Z3137 109) 126),(R Z5015 u32 32)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5412 u20 20) u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1467,(R Z6817 u64 64),Z1467,Z1467⟩,(R Z2457 u16 16),Z3672⟩,⟨⟨(R u107 Z554 107),(R Z5708 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u43 Z1793 43),(R Z7098 u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2662,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z822,(R Z5842 u127 127),Z822,Z822⟩,⟨Z2020,(R Z7485 u64 64),Z2020,Z2020⟩,(R u49 Z2908 49),Z4684⟩,⟨⟨(R Z1275 u26 26),(R Z6366 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2230 107),(R Z7791 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3235 u64 64),Z5048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5199 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1286 90),(R Z6414 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2236 107),Z7797,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z237 65),(R (R Z5524 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,(R Z6852 u94 94),Z1490,Z1490⟩,Z2479,Z3683⟩,⟨⟨Z567,(R Z5714 u32 32),Z567,Z567⟩,⟨(R u107 Z1827 107),(R Z7140 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2667,Z4220⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2038,(R Z7534 u94 94),Z2038,Z2038⟩,(R u113 Z2937 113),Z4700⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5252,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6574 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u43 Z2252 43),Z3417⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z5546 u23 23) u32 32) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1588,(R Z6919 u16 16),Z1588,Z1588⟩,(R u113 Z2511 113),Z3764⟩,⟨⟨Z616,(R Z5747 u56 56),Z616,Z616⟩,⟨Z1878,(R (R Z7264 u64 64) u94 94),Z1878,Z1878⟩,(R u113 Z2712 113),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z982,Z6046,Z982,Z982⟩,⟨(R u8 Z2067 8),Z7608,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u43 Z3005 43),(R Z4946 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5309 u56 56) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1411,Z6638,Z1411,Z1411⟩,(R u45 Z2307 45),Z3498⟩,⟨⟨Z474,(R (R (R Z5580 u23 23) u87 87) u127 127),Z474,Z474⟩,⟨(R (R Z1673 u88 88) u94 94),Z6965,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,(R u113 Z2552 113),Z3860⟩,⟨⟨(R u78 Z708 78),(R Z5769 u32 32),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u109 Z1925 109),(R (R Z7352 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u126 Z2774 126),Z4520⟩,⟨⟨(R Z1068 u23 23),(R Z6134 u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7704 u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3075 u64 64),Z4995⟩⟩,⟨⟨⟨Z181,(R (R Z5374 u20 20) u32 32),Z181,Z181⟩,⟨(R u90 Z1451 90),(R (R Z6770 u16 16) u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u45 Z2331 45),Z3591⟩,⟨⟨(R u43 Z519 43),(R Z5676 u56 56),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1768,Z7012,Z1768,Z1768⟩,(R u113 Z2613 113),Z4076⟩,⟨⟨Z773,(R Z5810 u127 127),Z773,Z773⟩,⟨Z1982,Z7418,Z1982,Z1982⟩,Z2872,Z4592⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),Z6298,(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u43 Z2213 43),(R Z7777 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 Z3185 126),Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5205 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1336 90),Z6422,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2240 107),(R Z7822 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3309⟩,⟨⟨(R u8 Z260 8),(R (R Z5529 u23 23) u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1509,Z6857,Z1509,Z1509⟩,(R Z2483 u110 110),Z3715⟩,⟨⟨(R Z588 u16 16),(R Z5721 u56 56),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1847,(R Z7157 u64 64),Z1847,Z1847⟩,Z2671,(R Z4238 u56 56)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5861 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2047,Z7584,Z2047,Z2047⟩,Z2960,(R Z4728 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5273 u32 32) u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1365,(R Z6584 u94 94),Z1365,Z1365⟩,(R u107 Z2272 107),Z3432⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z5555 u23 23) u56 56) u87 87),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1601,Z6936,Z1601,Z1601⟩,(R u113 Z2516 113),Z3794⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5755 u32 32),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1883,(R (R Z7306 u16 16) u64 64),Z1883,Z1883⟩,(R u113 Z2719 113),Z4470⟩,⟨⟨Z1018,Z6062,Z1018,Z1018⟩,⟨Z2080,Z7618,Z2080,Z2080⟩,(R u43 Z3018 43),(R (R Z4951 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5335 u20 20) u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z6700 u64 64),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,(R u45 Z2311 45),Z3505⟩,⟨⟨(R u78 Z486 78),(R Z5653 u32 32),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6970 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (R Z5775 u32 32) u56 56),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1939,(R (R Z7363 u16 16) u94 94),Z1939,Z1939⟩,(R (R Z2809 u23 23) u56 56),(R Z4540 u56 56)⟩,⟨⟨(R Z1093 u86 86),Z6182,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7737 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3100,(R Z5002 u32 32)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5379 u20 20) u32 32),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1455 90),(R Z6784 u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3613⟩,⟨⟨(R u43 Z531 43),(R Z5694 u56 56),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1778,(R Z7033 u64 64),Z1778,Z1778⟩,Z2626,(R Z4084 u32 32)⟩,⟨⟨(R u78 Z806 78),(R Z5827 u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1991 u110 110),(R Z7453 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2880,Z4628⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),Z6326,(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u43 Z2223 43),(R Z7782 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 (R Z3205 u110 110) 126),(R Z5032 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5226 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1343 90),Z6434,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u43 Z2244 43),Z3322⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z5536 u23 23) u87 87),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1515 u94 94),(R Z6885 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2492 49),Z3739⟩,⟨⟨Z599,(R Z5731 u127 127),Z599,Z599⟩,⟨Z1856,Z7223,Z1856,Z1856⟩,Z2675,(R Z4268 u20 20)⟩,⟨⟨(R u90 Z924 90),(R Z5994 u94 94),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2051,(R Z7597 u94 94),Z2051,Z2051⟩,(R u90 Z2982 90),Z4926⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5284 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1395,(R Z6588 u94 94),Z1395,Z1395⟩,(R u107 Z2276 107),Z3439⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5565 u23 23) u87 87) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6942,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u49 Z2523 49),Z3813⟩,⟨⟨(R u109 Z657 109),(R (R Z5760 u32 32) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1887,(R Z7322 u16 16),Z1887,Z1887⟩,Z2731,Z4480⟩,⟨⟨Z1030,Z6074,Z1030,Z1030⟩,⟨Z2087,Z7623,Z2087,Z2087⟩,(R u107 Z3041 107),(R (R Z4971 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R Z5353 u20 20) u32 32),Z139,Z139⟩,⟨(R u90 Z1443 90),(R Z6722 u94 94),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u109 Z2322 109),Z3553⟩,⟨⟨(R u78 Z496 78),(R Z5659 u56 56),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6997,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2578 49),Z3882⟩,⟨⟨(R Z747 u16 16),(R (R Z5783 u32 32) u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1969,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1969,Z1969⟩,(R (R Z2835 u87 87) u127 127),(R Z4568 u32 32)⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R Z6242 u16 16),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2178,(R Z7753 u64 64),Z2178,Z2178⟩,Z3104,(R Z5012 u32 32)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5408 u20 20) u56 56),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1459,(R Z6809 u94 94),Z1459,Z1459⟩,(R u109 (R u107 Z2421 107) 109),Z3641⟩,⟨⟨(R u107 Z547 107),Z5699,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1782,(R Z7064 u16 16),Z1782,Z1782⟩,Z2659,(R Z4108 u56 56)⟩,⟨⟨(R u78 Z815 78),Z5838,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z2006,(R Z7459 u94 94),Z2006,Z2006⟩,(R Z2891 u88 88),Z4676⟩,⟨⟨(R u22 Z1115 22),(R Z6346 u64 64),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u107 Z2227 107),(R Z7787 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5232 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1353 90),Z6518,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u43 Z2248 43),Z3339⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z5541 u23 23) u87 87) u127 127),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62),Z6904,(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u32 32) u62 62)⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨Z612,Z5738,Z612,Z612⟩,⟨Z1863,(R Z7258 u94 94),Z1863,Z1863⟩,Z2681,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z6030,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u8 Z2058 8),(R Z7601 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u126 (R u90 Z2990 90) 126),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5298,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1407,(R (R Z6600 u64 64) u94 94),Z1407,Z1407⟩,(R u45 Z2299 45),Z3464⟩,⟨⟨(R u65 Z449 65),(R (R Z5574 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1658,Z6961,Z1658,Z1658⟩,(R u49 Z2530 49),Z3842⟩,⟨⟨(R u109 Z664 109),(R (R Z5764 u32 32) u56 56),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u45 Z1898 45),(R Z7327 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2763,(R Z4500 u56 56)⟩,⟨⟨(R Z1038 u88 88),(R Z6098 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2098 u72 72),(R Z7632 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z3061,(R (R Z4976 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5368 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1447,(R Z6732 u16 16),Z1447,Z1447⟩,(R u109 Z2326 109),Z3578⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5665 u32 32),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1749,(R Z7004 u94 94),Z1749,Z1749⟩,(R u113 Z2603 113),Z3886⟩,⟨⟨Z752,(R Z5798 u56 56),Z752,Z752⟩,⟨Z1975,(R (R Z7387 u16 16) u64 64),Z1975,Z1975⟩,Z2867,(R (R Z4575 u32 32) u56 56)⟩,⟨⟨(R u22 Z1102 22),(R Z6270 u16 16),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2204 u110 110),(R Z7772 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u126 (R u109 Z3139 109) 126),(R (R Z5017 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5414 u20 20) u56 56) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1468,(R Z6847 u64 64),Z1468,Z1468⟩,(R (R Z2458 u16 16) u64 64),Z3675⟩,⟨⟨(R u107 Z556 107),(R Z5709 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1807,Z7099,Z1807,Z1807⟩,Z2663,Z4206⟩,⟨⟨(R Z828 u72 72),(R Z5843 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z2021,(R Z7492 u94 94),Z2021,Z2021⟩,(R u113 Z2921 113),(R Z4690 u127 127)⟩,⟨⟨(R Z1278 u26 26),Z6386,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2232 107),(R Z7792 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3301 126),(R Z5050 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5202 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1287 90),(R Z6416 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2237 107),Z7798,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z5526 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1503,(R Z6853 u94 94),Z1503,Z1503⟩,Z2480,Z3684⟩,⟨⟨Z568,(R (R Z5716 u32 32) u127 127),Z568,Z568⟩,⟨(R u107 Z1828 107),(R Z7141 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2668,Z4224⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5856 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2043,(R Z7535 u94 94),Z2043,Z2043⟩,Z2942,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5257 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z6578 u94 94),Z1360,Z1360⟩,(R u107 Z2269 107),Z3418⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R (R (R Z5547 u23 23) u32 32) u56 56) u87 87),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1591,(R (R Z6923 u16 16) u94 94),Z1591,Z1591⟩,(R u113 Z2512 113),Z3767⟩,⟨⟨Z617,(R (R Z5749 u56 56) u127 127),Z617,Z617⟩,⟨Z1879,(R Z7294 u16 16),Z1879,Z1879⟩,(R u113 Z2713 113),(R (R (R Z4408 u23 23) u56 56) u87 87)⟩,⟨⟨(R Z985 u87 87),Z6050,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2076,Z7612,Z2076,Z2076⟩,(R u43 Z3009 43),(R Z4947 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5329 u20 20) u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,Z6674,Z1413,Z1413⟩,(R u45 Z2308 45),Z3500⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z5581 u23 23) u56 56) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1674 u94 94),Z6966,(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u113 Z2553 113),Z3861⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (R Z5770 u32 32) u56 56),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u109 Z1930 109),(R (R Z7353 u16 16) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 Z2777 126),Z4524⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z6148,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7708,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3077 u64 64),Z4996⟩⟩,⟨⟨⟨Z182,(R (R Z5375 u20 20) u32 32),Z182,Z182⟩,⟨(R u90 Z1452 90),(R Z6775 u16 16),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u45 Z2334 45),Z3595⟩,⟨⟨(R u43 Z522 43),(R Z5679 u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1769,Z7016,Z1769,Z1769⟩,(R u113 Z2614 113),Z4080⟩,⟨⟨Z774,(R Z5811 u56 56),Z774,Z774⟩,⟨Z1985,Z7419,Z1985,Z1985⟩,Z2874,Z4600⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),Z6300,(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u43 Z2214 43),(R Z7778 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3186 126),(R Z5025 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5223 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1337 90),Z6426,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2241 107),(R Z7836 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3310⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R (R Z5531 u23 23) u87 87) u127 127),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1510,Z6858,Z1510,Z1510⟩,(R Z2484 u110 110),Z3716⟩,⟨⟨Z589,(R Z5724 u127 127),Z589,Z589⟩,⟨Z1849,(R Z7175 u16 16),Z1849,Z1849⟩,Z2672,(R Z4240 u56 56)⟩,⟨⟨Z883,(R (R Z5865 u56 56) u127 127),Z883,Z883⟩,⟨Z2048,(R Z7588 u94 94),Z2048,Z2048⟩,(R (R Z2971 u26 26) u62 62),(R Z4921 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5276 u32 32) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1366,(R Z6585 u94 94),Z1366,Z1366⟩,(R u107 Z2273 107),Z3433⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R (R Z5558 u23 23) u87 87) u127 127),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1604,(R Z6937 u94 94),Z1604,Z1604⟩,(R u113 Z2517 113),Z3797⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5756 u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1884,(R Z7307 u16 16),Z1884,Z1884⟩,(R u113 Z2720 113),Z4472⟩,⟨⟨Z1019,(R Z6066 u94 94),Z1019,Z1019⟩,⟨Z2081,Z7619,Z2081,Z2081⟩,(R u107 Z3028 107),(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5336 u20 20) u23 23) u56 56) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1440 90),Z6713,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u45 Z2312 45),Z3506⟩,⟨⟨(R u90 Z488 90),Z5656,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6983 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z5776 u32 32),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1943,(R (R Z7364 u16 16) u94 94),Z1943,Z1943⟩,(R (R Z2810 u23 23) u56 56),(R Z4556 u32 32)⟩,⟨⟨(R Z1094 u87 87),(R Z6198 u94 94),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2175,(R (R Z7740 u64 64) u94 94),Z2175,Z2175⟩,Z3101,Z5007⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5385 u20 20),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1456,Z6787,Z1456,Z1456⟩,(R u45 (R u43 Z2395 43) 45),Z3620⟩,⟨⟨Z533,Z5695,Z533,Z533⟩,⟨Z1779,(R Z7055 u16 16),Z1779,Z1779⟩,Z2628,Z4092⟩,⟨⟨(R u78 Z807 78),(R Z5828 u56 56),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1993 u110 110),(R Z7455 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2883,Z4632⟩,⟨⟨(R u22 Z1112 22),Z6328,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u43 Z2224 43),(R Z7783 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z5038 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5229 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1347 90),Z6442,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u43 Z2245 43),Z3323⟩,⟨⟨Z300,(R (R Z5537 u23 23) u87 87),Z300,Z300⟩,⟨(R Z1516 u94 94),(R Z6892 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2496 49),Z3756⟩,⟨⟨Z608,Z5732,Z608,Z608⟩,⟨Z1858,(R Z7226 u64 64),Z1858,Z1858⟩,Z2676,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R Z932 u86 86),(R Z5996 u94 94),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u8 Z2053 8),(R Z7598 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u126 Z2984 126),Z4928⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5287,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1397,(R Z6590 u94 94),Z1397,Z1397⟩,(R u107 Z2277 107),Z3460⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5568 u23 23) u56 56) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6944,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u49 Z2524 49),Z3823⟩,⟨⟨(R u109 Z659 109),(R Z5761 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1888,(R (R Z7323 u16 16) u94 94),Z1888,Z1888⟩,Z2734,Z4484⟩,⟨⟨Z1031,Z6082,Z1031,Z1031⟩,⟨Z2089,(R Z7626 u64 64),Z2089,Z2089⟩,(R u107 Z3045 107),(R (R Z4973 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R Z5360 u20 20),Z141,Z141⟩,⟨Z1444,Z6725,Z1444,Z1444⟩,(R u109 Z2323 109),Z3555⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z5662 u127 127),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1731,(R Z7001 u94 94),Z1731,Z1731⟩,(R u49 Z2579 49),Z3883⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5785 u32 32) u56 56) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1970,(R (R Z7376 u16 16) u64 64),Z1970,Z1970⟩,(R (R Z2837 u87 87) u127 127),(R Z4572 u32 32)⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R Z6244 u16 16),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z2201,(R Z7758 u64 64),Z2201,Z2201⟩,Z3105,(R Z5013 u32 32)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5409 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1464,Z6812,Z1464,Z1464⟩,Z2435,Z3642⟩,⟨⟨(R u107 Z548 107),(R Z5701 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u43 Z1789 43),(R (R Z7067 u16 16) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2660,Z4112⟩,⟨⟨(R u78 Z816 78),(R Z5839 u56 56),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z2015,(R (R Z7460 u64 64) u94 94),Z2015,Z2015⟩,(R Z2892 u88 88),(R Z4680 u56 56)⟩,⟨⟨(R u22 Z1120 22),(R Z6348 u64 64),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u107 Z2228 107),(R Z7788 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3232 u64 64),(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5234 u23 23) u87 87) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z6534 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u43 Z2249 43),Z3359⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5542 u23 23) u32 32) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1572,(R Z6908 u94 94),Z1572,Z1572⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨Z613,Z5740,Z613,Z613⟩,⟨Z1870,(R Z7259 u94 94),Z1870,Z1870⟩,(R u49 Z2682 49),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨(R Z960 u20 20),(R Z6040 u16 16),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2060,(R Z7602 u94 94),Z2060,Z2060⟩,(R u126 (R u90 Z2991 90) 126),(R Z4941 u20 20)⟩⟩,⟨⟨⟨Z88,(R Z5299 u56 56),Z88,Z88⟩,⟨Z1408,Z6614,Z1408,Z1408⟩,(R u45 Z2300 45),Z3465⟩,⟨⟨Z455,(R (R (R Z5576 u23 23) u87 87) u127 127),Z455,Z455⟩,⟨Z1661,(R Z6962 u94 94),Z1661,Z1661⟩,(R u113 Z2549 113),Z3847⟩,⟨⟨(R u78 Z698 78),(R Z5765 u32 32),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u45 Z1899 45),(R Z7328 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u126 Z2768 126),(R Z4512 u127 127)⟩,⟨⟨(R Z1040 u88 88),(R Z6100 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2099 u72 72),(R Z7697 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z3067,(R (R (R Z4978 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨Z175,(R Z5370 u20 20),Z175,Z175⟩,⟨Z1448,(R Z6739 u94 94),Z1448,Z1448⟩,(R u109 Z2327 109),Z3581⟩,⟨⟨(R u78 Z503 78),(R Z5666 u32 32),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1754,(R Z7005 u94 94),Z1754,Z1754⟩,(R u113 Z2604 113),Z4056⟩,⟨⟨Z758,(R Z5801 u127 127),Z758,Z758⟩,⟨Z1976,(R (R Z7394 u16 16) u64 64),Z1976,Z1976⟩,Z2868,(R (R Z4576 u32 32) u56 56)⟩,⟨⟨(R u22 Z1103 22),(R Z6272 u16 16),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z2206 u110 110),(R Z7774 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u126 (R u109 Z3141 109) 126),(R Z5018 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5416 u20 20) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1471,(R Z6849 u94 94),Z1471,Z1471⟩,(R (R Z2459 u16 16) u64 64),Z3679⟩,⟨⟨(R u107 Z557 107),(R Z5710 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1815 107),Z7101,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2664,Z4208⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5847 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2026,Z7495,Z2026,Z2026⟩,(R u113 Z2924 113),(R Z4692 u127 127)⟩,⟨⟨(R u90 Z1281 90),Z6390,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2233 107),(R (R Z7793 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3302 126),(R Z5051 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5203 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1306,Z6418,Z1306,Z1306⟩,⟨(R u107 Z2238 107),Z7803,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3307⟩,⟨⟨Z247,(R (R Z5527 u23 23) u87 87),Z247,Z247⟩,⟨Z1506,(R (R Z6855 u64 64) u94 94),Z1506,Z1506⟩,Z2481,Z3707⟩,⟨⟨Z579,Z5718,Z579,Z579⟩,⟨(R u107 Z1830 107),(R (R Z7144 u64 64) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2669,Z4232⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5857 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2044,(R (R Z7538 u64 64) u94 94),Z2044,Z2044⟩,Z2946,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5258 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1361,(R Z6580 u94 94),Z1361,Z1361⟩,(R u107 Z2270 107),Z3420⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R (R Z5548 u23 23) u32 32) u87 87),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R Z1593 u23 23) u32 32),(R Z6928 u16 16),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,(R u113 Z2513 113),Z3773⟩,⟨⟨Z618,(R Z5753 u32 32),Z618,Z618⟩,⟨Z1881,(R (R Z7298 u16 16) u94 94),Z1881,Z1881⟩,(R u113 Z2714 113),(R (R Z4412 u23 23) u87 87)⟩,⟨⟨Z986,Z6052,Z986,Z986⟩,⟨Z2077,Z7614,Z2077,Z2077⟩,(R u43 Z3011 43),(R (R Z4948 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5330 u20 20) u23 23) u32 32) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1423,Z6690,Z1423,Z1423⟩,(R u45 Z2309 45),Z3501⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (R Z5583 u23 23) u56 56) u87 87) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6967,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,(R u113 Z2554 113),Z3863⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z5771 u32 32),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u109 Z1931 109),(R Z7356 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2783 u86 86),Z4532⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z6154,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7733 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3089,(R Z4998 u56 56)⟩⟩,⟨⟨⟨Z183,(R (R Z5377 u20 20) u32 32),Z183,Z183⟩,⟨(R u90 Z1453 90),(R (R Z6778 u16 16) u64 64),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3599⟩,⟨⟨(R u43 Z525 43),Z5682,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1772,Z7022,Z1772,Z1772⟩,(R u113 Z2616 113),(R Z4081 u32 32)⟩,⟨⟨Z776,(R (R Z5813 u56 56) u127 127),Z776,Z776⟩,⟨Z1988,(R Z7422 u64 64),Z1988,Z1988⟩,Z2877,Z4612⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R Z6314 u94 94),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨(R u43 Z2216 43),(R Z7779 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z3189 126),Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5224 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1341 90),Z6428,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,(R Z7839 u64 64),Z2242,Z2242⟩,(R Z3315 u127 127)⟩,⟨⟨(R u78 Z282 78),(R (R (R Z5532 u23 23) u32 32) u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1513 u94 94),(R Z6862 u64 64),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R Z2485 u110 110),Z3719⟩,⟨⟨(R Z590 u16 16),Z5727,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1850,(R Z7206 u94 94),Z1850,Z1850⟩,Z2673,Z4244⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z5870 u56 56) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2049,Z7591,Z2049,Z2049⟩,(R (R Z2972 u26 26) u62 62),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5280,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1383,(R Z6586 u94 94),Z1383,Z1383⟩,(R u107 Z2274 107),Z3434⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5560 u23 23) u87 87),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6940,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2518 113),Z3800⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5757 u32 32) u56 56),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1885,(R (R Z7311 u16 16) u94 94),Z1885,Z1885⟩,(R u113 Z2725 113),(R Z4474 u32 32)⟩,⟨⟨Z1023,(R Z6068 u94 94),Z1023,Z1023⟩,⟨Z2083,Z7621,Z2083,Z2083⟩,(R u107 Z3033 107),(R (R Z4968 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5339 u20 20) u23 23) u87 87) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1441 90),(R Z6715 u16 16),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u109 Z2320 109),Z3519⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5657,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6988,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2558 113),Z3880⟩,⟨⟨Z724,(R (R Z5778 u32 32) u127 127),Z724,Z724⟩,⟨Z1965,(R (R Z7365 u16 16) u94 94),Z1965,Z1965⟩,Z2816,(R Z4560 u32 32)⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),Z6218,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2176,(R Z7747 u64 64),Z2176,Z2176⟩,Z3102,(R Z5008 u56 56)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5389 u20 20) u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1457,Z6789,Z1457,Z1457⟩,(R u109 (R u107 Z2409 107) 109),Z3633⟩,⟨⟨(R u107 Z542 107),(R Z5697 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1780,(R Z7058 u16 16),Z1780,Z1780⟩,(R (R Z2650 u20 20) u56 56),Z4104⟩,⟨⟨Z809,(R Z5831 u127 127),Z809,Z809⟩,⟨(R Z1994 u110 110),(R Z7456 u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R Z2888 u88 88),Z4640⟩,⟨⟨(R u22 Z1113 22),Z6334,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u43 Z2225 43),(R Z7785 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5230 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1348 90),(R Z6446 u64 64),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u43 Z2246 43),Z3325⟩,⟨⟨(R u8 Z304 8),(R (R (R Z5538 u23 23) u56 56) u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1517 u94 94),Z6895,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2499 49),Z3758⟩,⟨⟨Z609,(R Z5734 u56 56),Z609,Z609⟩,⟨Z1859,(R Z7256 u64 64),Z1859,Z1859⟩,Z2677,(R (R Z4380 u23 23) u87 87)⟩,⟨⟨Z936,Z6014,Z936,Z936⟩,⟨Z2054,(R Z7599 u94 94),Z2054,Z2054⟩,(R u126 (R u90 Z2985 90) 126),Z4931⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5288 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1398,(R Z6594 u94 94),Z1398,Z1398⟩,(R u107 Z2278 107),Z3462⟩,⟨⟨(R u65 Z437 65),(R (R Z5569 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6945 u64 64),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2525 49),Z3825⟩,⟨⟨(R u109 Z660 109),(R Z5762 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1889,(R Z7325 u16 16),Z1889,Z1889⟩,(R (R Z2755 u56 56) u62 62),Z4496⟩,⟨⟨Z1035,Z6086,Z1035,Z1035⟩,⟨Z2092,Z7628,Z2092,Z2092⟩,(R Z3047 u127 127),(R (R Z4974 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z5362 u20 20) u127 127),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1445,Z6727,Z1445,Z1445⟩,(R u109 Z2324 109),Z3572⟩,⟨⟨(R u78 Z498 78),(R Z5663 u32 32),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1742,(R Z7002 u94 94),Z1742,Z1742⟩,(R u49 Z2588 49),Z3884⟩,⟨⟨(R Z749 u16 16),(R (R Z5787 u32 32) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1972,(R (R Z7382 u16 16) u64 64),Z1972,Z1972⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4573 u32 32) u56 56)⟩,⟨⟨(R u22 Z1100 22),(R (R Z6258 u16 16) u94 94),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2202 u110 110),(R Z7768 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u45 Z3121 45),(R Z5014 u32 32)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5411 u20 20) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1466,Z6814,Z1466,Z1466⟩,(R Z2456 u64 64),Z3654⟩,⟨⟨(R u107 Z551 107),(R (R Z5704 u56 56) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1792 43),(R Z7073 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2661,(R Z4120 u127 127)⟩,⟨⟨(R u78 Z819 78),Z5840,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z2018,(R Z7478 u64 64),Z2018,Z2018⟩,(R u49 Z2902 49),Z4682⟩,⟨⟨Z1254,Z6350,Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R (R Z7790 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3234 u64 64),(R Z5047 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5247,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6554,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u43 Z2250 43),Z3399⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5544 u23 23) u32 32) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1584,Z6913,Z1584,Z1584⟩,(R u113 Z2508 113),Z3762⟩,⟨⟨Z614,(R Z5743 u56 56),Z614,Z614⟩,⟨Z1875,(R Z7260 u94 94),Z1875,Z1875⟩,(R u49 Z2694 49),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z970,Z6042,Z970,Z970⟩,⟨(R u8 Z2062 8),(R Z7603 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u90 Z2992 90),(R (R Z4942 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5303 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1409,Z6616,Z1409,Z1409⟩,(R u45 Z2301 45),Z3467⟩,⟨⟨Z459,(R (R (R Z5577 u23 23) u56 56) u87 87),Z459,Z459⟩,⟨Z1670,Z6963,Z1670,Z1670⟩,(R u113 Z2550 113),Z3848⟩,⟨⟨(R u78 Z699 78),(R (R Z5767 u32 32) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u109 Z1918 109),(R (R Z7331 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u126 Z2771 126),(R Z4514 u32 32)⟩,⟨⟨(R Z1041 u88 88),(R Z6108 u16 16),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2100 u72 72),(R Z7700 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3072,Z4991⟩⟩,⟨⟨⟨Z176,(R (R Z5372 u20 20) u127 127),Z176,Z176⟩,⟨Z1449,(R Z6747 u64 64),Z1449,Z1449⟩,(R (R u109 Z2328 109) u110 110),Z3582⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5668 u32 32) u56 56),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1755,(R Z7007 u94 94),Z1755,Z1755⟩,(R u113 Z2605 113),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z764,(R Z5803 u56 56),Z764,Z764⟩,⟨Z1979,(R Z7414 u94 94),Z1979,Z1979⟩,Z2869,(R (R Z4586 u32 32) u127 127)⟩,⟨⟨(R u22 Z1104 22),(R Z6278 u16 16),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u43 Z2210 43),(R (R Z7775 u64 64) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3150 109),(R (R Z5020 u32 32) u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5521 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1477,(R Z6850 u94 94),Z1477,Z1477⟩,(R (R Z2460 u16 16) u64 64),Z3680⟩,⟨⟨(R u107 Z558 107),(R Z5711 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1818 107),(R Z7138 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2665,Z4212⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5849 u56 56) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2032,(R Z7532 u94 94),Z2032,Z2032⟩,(R u113 Z2928 113),(R Z4694 u56 56)⟩,⟨⟨(R u90 Z1283 90),Z6406,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2234 107),(R (R Z7795 u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3303 126),(R (R Z5053 u56 56) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19648 ok19648)
