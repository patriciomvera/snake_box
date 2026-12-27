import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s16386 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 8855392014166615818286) (lf 548871) (lf 548871)) (node (lf 12550791327) (lf 140753863868436) (lf 12550791327) (lf 12550791327)) (lf 110016382146554406048989228) (lf 927848738104918074)) (node (node (lf 663567) (lf 1008908579166224442) (lf 663567) (lf 663567)) (node (lf 8634004080183119200394) (lf 1153055658179723332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528306077753) (lf 13087244408)) (node (node (lf 128105521160357) (lf 954876379022393422) (lf 128105521160357) (lf 128105521160357)) (lf 1744981) (lf 3391803) (lf 1080950780041494558)) (node (node (lf 1080969475564880044) (lf 7674611221371986198536) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 140752589668568) (lf 3416479) (lf 7822284272944942678060))) (node (node (node (lf 4630683653) (lf 7379562420672666271798) (lf 4630683653) (lf 4630683653)) (node (lf 17248559281) (lf 1153022670682914852) (lf 17248559281) (lf 17248559281)) (lf 140203907735759) (lf 1008911880586788928)) (node (node (lf 12282224791) (lf 7822347334334842257472) (lf 12282224791) (lf 12282224791)) (lf 100949364644900102929465358) (lf 1711436586065756268) (lf 7600833264370896437278)) (node (node (lf 8633913991695749628042) (lf 1144046255204171888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1827033) (lf 3375437) (lf 774711503206318120)) (node (node (lf 7852204069) (lf 792711602964168718) (lf 7852204069) (lf 7852204069)) (lf 1597603) (lf 878304192522305566) (lf 918828890037256236))) (node (node (node (lf 13490004103) (lf 9371864823832450269238) (lf 13490004103) (lf 13490004103)) (node (lf 7822338331541218279556) (lf 8707691958588081111082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 141303419347153) (lf 1144024269602144328)) (node (node (lf 794689) (lf 1080969472007602240) (lf 794689) (lf 794689)) (lf 62127843434569) (lf 141304358904001) (lf 9371783745845017919518)) (node (node (lf 15906218149) (lf 140752454975524) (lf 15906218149) (lf 15906218149)) (lf 1777877) (lf 3490135) (lf 7379481350381815316524)) (node (node (lf 8120705081) (lf 8781713106670514438158) (lf 8120705081) (lf 8120705081)) (lf 9003074085041038983332) (lf 900827139132686376) (lf 1080958476622889004))) (node (node (node (lf 1679533) (lf 7527136375461634375738) (lf 1679533) (lf 1679533)) (node (lf 99135754527527676485877768) (lf 9002947953457562779696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389566549) (lf 1144027568137027662)) (node (node (lf 30239724216359) (lf 109959485259848) (lf 30239724216359) (lf 30239724216359)) (lf 132505178595533) (lf 3473695) (lf 8265060166213724373022)) (node (node (lf 3288719405) (lf 140751649783858) (lf 3288719405) (lf 3288719405)) (lf 6510321741) (lf 3178861) (lf 8855256905078282829868)) (node (node (lf 12550824107) (lf 801737494051029012) (lf 12550824107) (lf 12550824107)) (lf 7449976939) (lf 954870335063883822) (lf 8264979110216524578862)))) (node (node (node (node (lf 1204357) (lf 1008901982096457774) (lf 1204357) (lf 1204357)) (node (lf 17114259631) (lf 6567833613938326896676) (lf 17114259631) (lf 17114259631)) (lf 1080994218401956012) (lf 1080971125435793466)) (node (node (lf 1225023082331226120) (lf 7822320312737077985344) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12249052440094493458500) (lf 1153055660595642472) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 13872496543862660726840) (lf 7084306415907579953182)) (node (node (lf 128105521160329) (lf 1144027563506499662) (lf 128105521160329) (lf 128105521160329)) (lf 102762974726248130400632852) (lf 3375425) (lf 1144001175227432990)) (node (node (lf 7717969971) (lf 8707655911099364409352) (lf 7717969971) (lf 7717969971)) (lf 1925349) (lf 3359103) (lf 864785694777147436))) (node (node (node (lf 1351813) (lf 8265006136212335362102) (lf 1351813) (lf 1351813)) (node (lf 1614019) (lf 1153051257985663012) (lf 1614019) (lf 1614019)) (lf 140203773255855) (lf 105564055994432)) (node (node (lf 12349259912) (lf 927847084676726848) (lf 12349259912) (lf 12349259912)) (lf 114912858267791) (lf 2089087) (lf 774706005379743774)) (node (node (lf 59926403964965) (lf 122606552645652) (lf 59926403964965) (lf 59926403964965)) (lf 1826967) (lf 3359055) (lf 7527136365566029725736)) (node (node (lf 11437233557518980268054) (lf 9002749776382260445198) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7852597349) (lf 918841536971112478) (lf 8265069181109560524844))) (node (node (node (lf 900812293645844612) (lf 9371873831031705026614) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 5302198343) (lf 9002947950159027896362) (lf 5302198343) (lf 5302198343)) (lf 141303419117745) (lf 1008918477656555596)) (node (node (lf 417827) (lf 7600977402648716738632) (lf 417827) (lf 417827)) (lf 7583965263) (lf 141304291786944) (lf 7822284265248361283614)) (node (node (lf 61026184060971) (lf 950367284923760682) (lf 61026184060971) (lf 61026184060971)) (lf 761931) (lf 3375457) (lf 8264925065921484406828)) (node (node (lf 12953526455) (lf 765702099425329172) (lf 12953526455) (lf 12953526455)) (lf 1908841) (lf 864785697394393132) (lf 1144008871808794668))) (node (node (node (lf 3154370575) (lf 864793391090106426) (lf 3154370575) (lf 3154370575)) (node (lf 114912455614601) (lf 9003083061446384140336) (lf 114912455614601) (lf 114912455614601)) (lf 134706416615636) (lf 116561319788628)) (node (node (lf 8486322024707295297670) (lf 8855365009061525962828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123709085556937) (lf 3211559) (lf 9371864810638310735902)) (node (node (lf 4362477613) (lf 140753864646772) (lf 4362477613) (lf 4362477613)) (lf 8389369933) (lf 3482023) (lf 7084387488397454164012)) (node (node (lf 12886425772) (lf 1071953475719790612) (lf 12886425772) (lf 12886425772)) (lf 16040943819) (lf 107214061666350) (lf 9371783754641110941742)))) (node (node (node (node (lf 1597575) (lf 1080959576402952238) (lf 1597575) (lf 1597575)) (node (lf 1144019870952112302) (lf 1153018272636338212) (lf 1144019870952112302) (lf 1144019870952112302)) (lf 69826572574799) (lf 900825489529700416)) (node (node (lf 1237015) (lf 900825486912454720) (lf 1237015) (lf 1237015)) (lf 13758980293) (lf 8389615675) (lf 756691606870229022)) (node (node (lf 1400875) (lf 1080980467123880020) (lf 1400875) (lf 1400875)) (lf 729159) (lf 3547567) (lf 7084324435803647606824)) (node (node (lf 1089973376418857106) (lf 7674674271766769500168) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1990887) (lf 3473791) (lf 8265042159511796252716))) (node (node (node (lf 9597689991) (lf 9371810780636921724982) (lf 9597689991) (lf 9597689991)) (node (lf 46734412161093) (lf 8781442903887011250214) (lf 46734412161093) (lf 46734412161093)) (lf 62129856946281) (lf 1144019869408149568)) (node (node (lf 14497022088) (lf 954868682172563520) (lf 14497022088) (lf 14497022088)) (lf 131405532717199) (lf 14093884496544902529118) (lf 8855220868584682405918)) (node (node (lf 11611234469) (lf 134155384815636) (lf 11611234469) (lf 11611234469)) (lf 6510288981) (lf 3490127) (lf 8855301938875533361192)) (node (node (lf 12416639143) (lf 6567806580245934718990) (lf 12416639143) (lf 12416639143)) (lf 16443580645) (lf 1008895937332641822) (lf 8265096202707324796972))) (node (node (node (lf 1663115) (lf 8855446061760190873654) (lf 1663115) (lf 1663115)) (node (lf 15503843527) (lf 1153055656434892842) (lf 15503843527) (lf 15503843527)) (lf 16846332147) (lf 112163273277516)) (node (node (lf 1466531) (lf 8855365006862502707272) (lf 1466531) (lf 1466531)) (lf 6510223437) (lf 3219847) (lf 864777998195752990)) (node (node (lf 61026049810447) (lf 1098994318964588586) (lf 61026049810447) (lf 61026049810447)) (lf 1007699) (lf 3490145) (lf 9371729710346070769708)) (node (node (lf 1531963) (lf 936838887815544852) (lf 1531963) (lf 1531963)) (lf 66527500509225) (lf 927848737165393964) (lf 7822239238048180518958))) (node (node (node (lf 113810124955783) (lf 9371846811632964010042) (lf 113810124955783) (lf 113810124955783)) (node (lf 128107132035209) (lf 9002947954557074407474) (lf 128107132035209) (lf 128107132035209)) (lf 8523817079) (lf 123158389522528)) (node (node (lf 57727649128485) (lf 954875279510765644) (lf 57727649128485) (lf 57727649128485)) (lf 1008921229322191048) (lf 3326251) (lf 8265096195010743402526)) (node (node (lf 97318524526761) (lf 9002650693891923230728) (lf 97318524526761) (lf 97318524526761)) (lf 778271) (lf 3424633) (lf 7822257251347178405932)) (node (node (lf 12953510063) (lf 936846584397053972) (lf 12953510063) (lf 12953510063)) (lf 1941613) (lf 900827140072210486) (lf 8265006131814288850990)))) (node (node (node (node (lf 1597587) (lf 1144009971320455214) (lf 1597587) (lf 1597587)) (node (lf 175926222979120) (lf 1153019372147982372) (lf 175926222979120) (lf 175926222979120)) (lf 132507192090831) (lf 927848738507571264)) (node (node (lf 1237127) (lf 8855355995265201438784) (lf 1237127) (lf 1237127)) (lf 1062963875027697860) (lf 16846315707) (lf 6862963501421172195358)) (node (node (lf 6862972516324592599178) (lf 1080987064193646688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 581655) (lf 3408201) (lf 7822194198753371848744)) (node (node (lf 3422855189) (lf 9002947931467330224136) (lf 3422855189) (lf 3422855189)) (lf 1925315) (lf 878296495940796446) (lf 9371846803936382615596))) (node (node (node (lf 13356032135) (lf 9371846809433940754486) (lf 13356032135) (lf 13356032135)) (node (lf 125907840344261) (lf 9002803834970951778346) (lf 125907840344261) (lf 125907840344261)) (lf 13577312604388730732592) (lf 1008916280780783688)) (node (node (lf 10551960965571011592206) (lf 1008911877701107776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1712209) (lf 17249067255) (lf 9371765731446508404766)) (node (node (lf 1450157) (lf 950356289404665892) (lf 1450157) (lf 1450157)) (lf 8120967257) (lf 3473749) (lf 8855446054063609479208)) (node (node (lf 3825655849) (lf 7674728318260832927758) (lf 3825655849) (lf 3825655849)) (lf 15906676901) (lf 107212987891742) (lf 9371900847131911159852))) (node (node (node (lf 1417355) (lf 1080963974181027894) (lf 1417355) (lf 1417355)) (node (lf 57729259970569) (lf 9002839867066505691184) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 1008919579315667022)) (node (node (lf 125905424130181) (lf 9371900862525073948744) (lf 125905424130181) (lf 125905424130181)) (lf 7583965257) (lf 3522833) (lf 900806794946347038)) (node (node (lf 131403519221931) (lf 1071972721602969648) (lf 131403519221931) (lf 131403519221931)) (lf 1007643) (lf 3342691) (lf 7527091331768779194412)) (node (node (lf 1532075) (lf 792726996127137812) (lf 1532075) (lf 1532075)) (lf 1080992019110461640) (lf 878307492130979886) (lf 819750798014988334))) (node (node (node (lf 927837190347636870) (lf 8265096210403906191418) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1663051) (lf 1153051259327840312) (lf 1663051) (lf 1663051)) (lf 17114783987) (lf 1144037463741677664)) (node (node (lf 101716168335497) (lf 112158508515404) (lf 101716168335497) (lf 101716168335497)) (lf 1745107) (lf 3424567) (lf 9371900839435329765406)) (node (node (lf 132504104607919) (lf 7674584199774221926408) (lf 132504104607919) (lf 132504104607919)) (lf 1826975) (lf 3187075) (lf 9371783753541599313964)) (node (node (lf 17114341535) (lf 1098979471933243412) (lf 17114341535) (lf 17114341535)) (lf 62129722466349) (lf 1080971125167358006) (lf 7822338317239982850094))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954858786567913518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 17114292399) (lf 6789167521225479897124) (lf 17114292399) (lf 17114292399)) (lf 132507057823949) (lf 954870335869190202)) (node (node (lf 401417) (lf 1080966173472718906) (lf 401417) (lf 401417)) (node (lf 1679437) (lf 1153055658985029712) (lf 1679437) (lf 1679437)) (lf 13872496543863466164312) (lf 139651063988344)) (node (node (lf 101716705222793) (lf 9371900865823608832078) (lf 101716705222793) (lf 101716705222793)) (lf 64327135043605) (lf 3440955) (lf 1080950780309930014)) (node (node (lf 1080969475564880040) (lf 9002776794681489833992) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 140752589668560) (lf 3441021) (lf 8265006130714777223212))) (node (node (node (lf 1122437) (lf 7527136373262611120182) (lf 1122437) (lf 1122437)) (node (lf 12953526449) (lf 9002947946860493013028) (lf 12953526449) (lf 12953526449)) (lf 132507191861423) (lf 1008913531800387648)) (node (node (lf 12282159239) (lf 8265069192104676802624) (lf 12282159239) (lf 12282159239)) (lf 100949364644900102929432590) (lf 1711436586065756252) (lf 7822194193255813709854)) (node (node (lf 1417261) (lf 139646433460344) (lf 1417261) (lf 1417261)) (lf 1777815) (lf 3391821) (lf 9371720700947792756776)) (node (node (lf 7852204053) (lf 140747017977870) (lf 7852204053) (lf 7852204053)) (lf 8929278100447367282850) (lf 864780749256523806) (lf 918828890305691692))) (node (node (node (lf 11342520453) (lf 8265069186607118663734) (lf 11342520453) (lf 11342520453)) (node (lf 8412634141899923931268) (lf 9002839863767970807850) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057660081) (lf 927853686511222860)) (node (node (lf 303139) (lf 9372026958916594040896) (lf 303139) (lf 303139)) (lf 5436465225) (lf 141304358772929) (lf 7379562407478526738462)) (node (node (lf 1941677) (lf 950352991003951142) (lf 1941677) (lf 1941677)) (lf 15101272265) (lf 3359067) (lf 7527055302971760164908)) (node (node (lf 8120639529) (lf 9003074035555431710734) (lf 8120639529) (lf 8120639529)) (lf 7047274535) (lf 927848736896958504) (lf 1080958476891324460))) (node (node (node (lf 112161729888388) (lf 7822284280641524072506) (lf 112161729888388) (lf 112161729888388)) (node (lf 99135754527527676485861384) (lf 9003056039848619868208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 134706416615636) (lf 1008922877850550356)) (node (node (lf 88859811120685952419553314) (lf 1144024264971583560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 123709085573321) (lf 3490079) (lf 8855355976573503766558)) (node (node (lf 3288719401) (lf 140752455090226) (lf 3288719401) (lf 3288719401)) (lf 8389402717) (lf 3375473) (lf 819749698234925100)) (node (node (lf 1581243) (lf 936845484885409812) (lf 1581243) (lf 1581243)) (lf 7315742763) (lf 1008913530592428078) (lf 8855274920576303972398)))) (node (node (node (node (lf 1335429) (lf 1008901982364893230) (lf 1335429) (lf 1335429)) (node (lf 17114259615) (lf 6789194542823244169252) (lf 17114259615) (lf 17114259615)) (lf 1067481769849749676) (lf 107214866939962)) (node (node (lf 115460667523219) (lf 8265042170506912530496) (lf 115460667523219) (lf 115460667523219)) (node (lf 12249124504285802504266) (lf 1153055660864077932) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 13872496542763149099064) (lf 7379454321087469649950)) (node (node (lf 8560118009301034123428) (lf 1008922872817385556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1098997070630109380) (lf 3408193) (lf 6420241649148895789096)) (node (node (lf 837769598262853778) (lf 9002803816279254106120) (lf 837769598262853778) (lf 837769598262853778)) (lf 1990885) (lf 3383707) (lf 7527172396562072010796))) (node (node (node (lf 1613957) (lf 8855301946572114755638) (lf 1613957) (lf 1613957)) (node (lf 1630403) (lf 1153055656032239652) (lf 1630403) (lf 1630403)) (lf 9372026984762366017742) (lf 107215269593152)) (node (node (lf 14496743560) (lf 9371873836529263165504) (lf 14496743560) (lf 14496743560)) (lf 131405666967695) (lf 1720444884832141406) (lf 774706005648179230)) (node (node (lf 59926672416805) (lf 116009885581332) (lf 59926672416805) (lf 59926672416805)) (lf 1630359) (lf 3408207) (lf 7600923341861002149928)) (node (node (lf 11437512781245968695334) (lf 1153011674090078222) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7047258181) (lf 927848736225869854) (lf 8855364991469339918380))) (node (node (node (lf 2885804043) (lf 8265096208204882935862) (lf 2885804043) (lf 2885804043)) (node (lf 6912860231) (lf 1153049059365027882) (lf 6912860231) (lf 6912860231)) (lf 9445818464107210014928) (lf 1008918479804039244)) (node (node (lf 1351843) (lf 7822338331533634011208) (lf 1351843) (lf 1351843)) (lf 53331750395977) (lf 141304291655872) (lf 8265006123018195828766)) (node (node (lf 26941189316623) (lf 950373881993625642) (lf 26941189316623) (lf 26941189316623)) (lf 1007709) (lf 3408225) (lf 8855220876281263800364)) (node (node (lf 12416639145) (lf 792723697592205332) (lf 12416639145) (lf 12416639145)) (lf 66528037642313) (lf 878307491996762156) (lf 1144008871808827436))) (node (node (node (lf 5301854223) (lf 864793391358541882) (lf 5301854223) (lf 5301854223)) (node (lf 114912455598217) (lf 1153055656837546032) (lf 114912455598217) (lf 114912455598217)) (lf 16443539668) (lf 1144030866671910996)) (node (node (lf 1384489) (lf 8265096220299510841420) (lf 1384489) (lf 1384489)) (lf 132505178579145) (lf 3326247) (lf 8265069173412979130398)) (node (node (lf 7583703085) (lf 140753864745076) (lf 7583703085) (lf 7583703085)) (lf 794719) (lf 3506545) (lf 7379535393577343860780)) (node (node (lf 12953542839) (lf 1098975073886666772) (lf 12953542839) (lf 12953542839)) (lf 16040943787) (lf 1144021519413788718) (lf 7379562416274619760686)))) (node (node (node (node (lf 1204363) (lf 9372026949020989390894) (lf 1204363) (lf 1204363)) (node (lf 1144019870952112286) (lf 6789203550022498926628) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 69826572574767) (lf 900827140743299136)) (node (node (lf 3691241495) (lf 9371846814931498893376) (lf 3691241495) (lf 3691241495)) (lf 15906480331) (lf 8523833403) (lf 9371702681051725103134)) (node (node (lf 32438747504683) (lf 116556555026516) (lf 32438747504683) (lf 32438747504683)) (lf 974937) (lf 3195205) (lf 7379472340983537303592)) (node (node (lf 3825623077) (lf 8560226073697495678984) (lf 3825623077) (lf 3825623077)) (lf 1892547) (lf 3506559) (lf 8855337969871575646252))) (node (node (node (lf 13355786375) (lf 8265042165009354391606) (lf 13355786375) (lf 13355786375)) (node (lf 97926681079912863791333380) (lf 9002812839971183280166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722695729) (lf 1144021520621748288)) (node (node (lf 3959676955) (lf 954868682440998976) (lf 3959676955) (lf 3959676955)) (lf 8781650092566125297862) (lf 141304358985975) (lf 7084369466302363254814)) (node (node (lf 1417387) (lf 17181597716) (lf 1417387) (lf 1417387)) (lf 5973385289) (lf 3375445) (lf 864783495485456424)) (node (node (lf 12282388647) (lf 9002776797980024717326) (lf 12282388647) (lf 12282388647)) (lf 15638241477) (lf 1008893184392585246) (lf 8855392013067104190508))) (node (node (node (lf 11476787339) (lf 1008906380142968886) (lf 11476787339) (lf 11476787339)) (node (lf 8486430125394151096454) (lf 9002812845468741419056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443662515) (lf 1144026466477916236)) (node (node (lf 3020234789) (lf 8265096218100487585864) (lf 3020234789) (lf 3020234789)) (lf 7583965261) (lf 3293443) (lf 9371810767442782191646)) (node (node (lf 11142328842871013425166) (lf 140752455024682) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 679963) (lf 3514795) (lf 6863008545114027376684)) (node (node (lf 1414197357163462682) (lf 1062939679260966932) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 108807751488355205487820840) (lf 1008913530458210348) (lf 8264961095818015064110))) (node (node (node (lf 113811198828687) (lf 7822338323837052616762) (lf 113811198828687) (lf 113811198828687)) (node (lf 8560262142083443769540) (lf 1153051258925187122) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8121147495) (lf 123156242071648)) (node (node (lf 57727649128457) (lf 9371900864724097204300) (lf 57727649128457) (lf 57727649128457)) (lf 1080978823360118984) (lf 3457327) (lf 8855392005370522796062)) (node (node (lf 106114751783085) (lf 765686706262409224) (lf 106114751783085) (lf 106114751783085)) (lf 1843423) (lf 3449251) (lf 8264979109117012951084)) (node (node (lf 12953510047) (lf 1098976173398310932) (lf 12953510047) (lf 12953510047)) (lf 68726792478765) (lf 927848737836482614) (lf 8855301942174068244526)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084387493895012302902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581241) (lf 7674674287159932289060) (lf 1581241) (lf 1581241)) (lf 132507192090799) (lf 954868685058244672)) (node (node (lf 1499287) (lf 918839885153534016) (lf 1499287) (lf 1499287)) (lf 1695823) (lf 16846250171) (lf 7084324430306089467934)) (node (node (lf 8633913991695816810658) (lf 9372026976508780085344) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 974871) (lf 3424585) (lf 8264916056523206393896)) (node (node (lf 7852154917) (lf 9003056017858387312648) (lf 7852154917) (lf 7852154917)) (lf 1925283) (lf 878297595452440606) (lf 7600977387255553949740))) (node (node (node (lf 1122313) (lf 7822338321638029361206) (lf 1122313) (lf 1122313)) (node (lf 117111478853765) (lf 1153018273038991402) (lf 117111478853765) (lf 117111478853765)) (lf 132507192107185) (lf 1080973874818842696)) (node (node (lf 122056462221454) (lf 1008911877969543232) (lf 122056462221454) (lf 122056462221454)) (lf 44535523156041) (lf 17249067247) (lf 7084387480700872769566)) (node (node (lf 15906250925) (lf 1004403882979688484) (lf 15906250925) (lf 15906250925)) (lf 8120901705) (lf 3490133) (lf 1008898683830009896)) (node (node (lf 8120639543) (lf 9002947934765865107470) (lf 8120639543) (lf 8120639543)) (lf 16443547845) (lf 89620801880094) (lf 1008900882584829996))) (node (node (node (lf 1679499) (lf 1080963974449463350) (lf 1679499) (lf 1679499)) (node (lf 57729796874249) (lf 1153022671488221232) (lf 57729796874249) (lf 57729796874249)) (lf 68727597867093) (lf 1080977173353726030)) (node (node (lf 774711505958748292) (lf 8855446071655795523656) (lf 774711505958748292) (lf 774711505958748292)) (lf 7584096337) (lf 3359007) (lf 900806795214782494)) (node (node (lf 11879702671) (lf 1098994319367241776) (lf 11879702671) (lf 11879702671)) (lf 104576584825608356753915930) (lf 3178857) (lf 7600878308063751618604)) (node (node (lf 2056379) (lf 1062942977795899412) (lf 2056379) (lf 2056379)) (lf 1049465172316979368) (lf 900827139535339566) (lf 9371765740242601426990))) (node (node (node (lf 122889) (lf 954865383906115642) (lf 122889) (lf 122889)) (node (lf 5302231115) (lf 1153055657374416952) (lf 5302231115) (lf 5302231115)) (lf 17114783975) (lf 131954482544752)) (node (node (lf 101716705222821) (lf 1144026463994839116) (lf 101716705222821) (lf 101716705222821)) (lf 1728707) (lf 3506487) (lf 8855446048566051340318)) (node (node (lf 132503030833321) (lf 9002749773083725561864) (lf 132503030833321) (lf 132503030833321)) (lf 1843297) (lf 3219847) (lf 7379562415175108132908)) (node (node (lf 12550856879) (lf 140749836845076) (lf 12550856879) (lf 12550856879)) (lf 68726792429613) (lf 864793393975787578) (lf 8265060175009817395246))))) (node (node (node (node (node (lf 1106053) (lf 954858786836348974) (lf 1106053) (lf 1106053)) (node (lf 17114292383) (lf 9002776810074652622884) (lf 17114292383) (lf 17114292383)) (lf 1080994218402152652) (lf 1008908582051905594)) (node (node (lf 663561) (lf 7527172407557188288576) (lf 663561) (lf 663561)) (node (lf 59928551710789) (lf 9003074085033454960744) (lf 59928551710789) (lf 59928551710789)) (lf 13872496543863466164280) (lf 139651063988348)) (node (node (lf 128105521225897) (lf 113258020143182) (lf 128105521225897) (lf 128105521225897)) (lf 102762974726248130400632900) (lf 3522875) (lf 86869741076510)) (node (node (lf 1080969475564863656) (lf 1153014972222357512) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 106994141370981130044981282) (lf 3506557) (lf 8855301941074556616748))) (node (node (node (lf 11074084997) (lf 7600923349557583544374) (lf 11074084997) (lf 11074084997)) (node (lf 17248559289) (lf 1153035864822644772) (lf 17248559289) (lf 17248559289)) (lf 140203773485263) (lf 1080969474624847936)) (node (node (lf 12416376969) (lf 8855365002464456196160) (lf 12416376969) (lf 12416376969)) (lf 131405666967755) (lf 1711436586065690716) (lf 8264916051025648255006)) (node (node (lf 26941055131685) (lf 950352988990685192) (lf 26941055131685) (lf 26941055131685)) (lf 1728711) (lf 3457357) (lf 7084387486198430908456)) (node (node (lf 7852040213) (lf 6493992582353198022670) (lf 7852040213) (lf 7852040213)) (lf 1876069) (lf 878307491057238046) (lf 9371864818334892130348))) (node (node (node (lf 13490004101) (lf 8855364996966898057270) (lf 13490004101) (lf 13490004101)) (node (lf 8412670172895966150788) (lf 1153022671085568042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 141303419314385) (lf 954875282128011340)) (node (node (lf 319523) (lf 105561438748736) (lf 319523) (lf 319523)) (lf 62128917192783) (lf 141303419248833) (lf 7527136360068471586846)) (node (node (lf 1433647) (lf 950356289807319082) (lf 1433647) (lf 1433647)) (lf 1843417) (lf 3391835) (lf 7600842279266732589100)) (node (node (lf 66524816023593) (lf 9003083042754686468110) (lf 66524816023593) (lf 66524816023593)) (lf 16577781927) (lf 1008913530189774888) (lf 9372026947921477763116))) (node (node (node (lf 1171471) (lf 8265006138411358617658) (lf 1171471) (lf 1171471)) (node (lf 110514274869385) (lf 9003074054247129382960) (lf 110514274869385) (lf 110514274869385)) (lf 16443654372) (lf 1080980471888609364)) (node (node (lf 88859811084653856798556166) (lf 1144024264971616328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 132505178595529) (lf 3522847) (lf 918821193455861790)) (node (node (lf 4362477615) (lf 1099000916973879352) (lf 4362477615) (lf 4362477615)) (lf 6241820749) (lf 3441009) (lf 819749698503360556)) (node (node (lf 1532077) (lf 1044931877552914452) (lf 1532077) (lf 1532077)) (lf 7449960491) (lf 1080971124630487086) (lf 837765196256067630)))) (node (node (node (node (lf 1597573) (lf 9371954891426951331886) (lf 1597573) (lf 1597573)) (node (lf 17114194079) (lf 7674638258362913259556) (lf 17114194079) (lf 17114194079)) (lf 1080994217999302828) (lf 107214866972730)) (node (node (lf 5704425491) (lf 8855337980866691924032) (lf 5704425491) (lf 5704425491)) (node (lf 12249124504285802504260) (lf 1153055660998295662) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 8523849851) (lf 8264898036627138740254)) (node (node (lf 8560081976655523119240) (lf 1008922873085821012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118761551708356) (lf 3440961) (lf 6715389554328785485864)) (node (node (lf 1089973376620322978) (lf 7674647250169005228040) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1876163) (lf 3408255) (lf 7600959372857044434988))) (node (node (node (lf 13221798021) (lf 864791192066850870) (lf 13221798021) (lf 13221798021)) (node (lf 1663171) (lf 6494019617145101828134) (lf 1663171) (lf 1663171)) (lf 9372022478413690945710) (lf 105564056027200)) (node (node (lf 14497022102) (lf 8265096213702441074752) (lf 14497022102) (lf 14497022102)) (lf 131405532717255) (lf 1720444884832075870) (lf 9371720695450234617886)) (node (node (lf 11879686315) (lf 116010288283668) (lf 11879686315) (lf 11879686315)) (lf 9076798002143725928598) (lf 3440975) (lf 7822284270745919422504)) (node (node (lf 11437512781245968695318) (lf 6494001589552452780046) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7315693637) (lf 954870333990141982) (lf 927836089292013612))) (node (node (node (lf 1171595) (lf 8855392018564662329398) (lf 1171595) (lf 1171595)) (node (lf 13893181639) (lf 9003074050948594499626) (lf 13893181639) (lf 13893181639)) (lf 8892402629997261095088) (lf 1080976073842098252)) (node (node (lf 1368227) (lf 8855355999663247949896) (lf 1368227) (lf 1368227)) (lf 62127843418185) (lf 141303352131776) (lf 8855301933377975222302)) (node (node (lf 61026184060967) (lf 1044951123436044330) (lf 61026184060967) (lf 61026184060967)) (lf 761883) (lf 3440993) (lf 783720901215895596)) (node (node (lf 12953526441) (lf 801730896981164052) (lf 12953526441) (lf 12953526441)) (lf 66528037642281) (lf 900827139401121836) (lf 6863008546213539004462))) (node (node (node (lf 5301985295) (lf 9371810782835944980538) (lf 5301985295) (lf 5301985295)) (node (lf 128106595131529) (lf 9002839868166017318962) (lf 128106595131529) (lf 128106595131529)) (lf 2023543) (lf 1080987068958376032)) (node (node (lf 26940786663461) (lf 8855392030659290234956) (lf 26940786663461) (lf 26940786663461)) (lf 132506252353741) (lf 3162411) (lf 927828392710619166)) (node (node (lf 7583703081) (lf 6051171642093026263048) (lf 7583703081) (lf 7583703081)) (lf 778319) (lf 3375481) (lf 7527109346167288709164)) (node (node (lf 12953542815) (lf 140749299908628) (lf 12953542815) (lf 12953542815)) (lf 16846250155) (lf 878304194132918326) (lf 7527136368864564609070)))) (node (node (node (node (lf 1335435) (lf 95665834098734) (lf 1335435) (lf 1335435)) (node (lf 1144019870952046750) (lf 7674647265562168016932) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 62129856700463) (lf 918839888039215168)) (node (node (lf 1237139) (lf 7822338327135587500096) (lf 1237139) (lf 1237139)) (lf 14027432133) (lf 17114816755) (lf 6420241643651337650206)) (node (node (lf 90068884532267570048622626) (lf 1144030862041350228) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 729111) (lf 3293509) (lf 7527046293573482151976)) (node (node (lf 3825623061) (lf 8707800026287440527368) (lf 3825623061) (lf 3825623061)) (lf 1892515) (lf 3539327) (lf 900814491527741484))) (node (node (node (lf 13355835527) (lf 8855337975369133785142) (lf 13355835527) (lf 13355835527)) (node (lf 97926681115941660810297348) (lf 1153055656166457382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13577312605488510795824) (lf 918844288233209928)) (node (node (lf 3959644171) (lf 9371900858127027437632) (lf 3959644171) (lf 3959644171)) (lf 8191291231262545068174) (lf 141304358985967) (lf 8264961087021922041886)) (node (node (lf 11879686309) (lf 17181696020) (lf 11879686309) (lf 11879686309)) (lf 8120901717) (lf 3391829) (lf 864783495753891880)) (node (node (lf 1515577) (lf 9002803819577788989454) (lf 1515577) (lf 1515577)) (lf 15638241445) (lf 1008913529518686238) (lf 954857687056285740))) (node (node (node (lf 13624270987) (lf 1008906380411404342) (lf 13624270987) (lf 13624270987)) (node (lf 1646665) (lf 1153019372953288752) (lf 1646665) (lf 1646665)) (lf 16577880243) (lf 1144026468625399884)) (node (node (lf 88255274378863047984037892) (lf 954873080219074632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 62128917192777) (lf 3350935) (lf 8265042151815214858270)) (node (node (lf 11879702699) (lf 1044951123838697520) (lf 11879702699) (lf 11879702699)) (lf 1007691) (lf 3539297) (lf 7084369473998944649260)) (node (node (lf 1414197357163397146) (lf 1098968476816801812) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 108807456308923179341512744) (lf 1080971124496269356) (lf 8855256906177794457646))) (node (node (node (lf 783713206178758790) (lf 9371864826031473524794) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7969930299079227113608) (lf 1153055656971763762) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8121147447) (lf 123158389555296)) (node (node (lf 101716168335525) (lf 9371954907919625748556) (lf 101716168335525) (lf 101716168335525)) (lf 1080987069898653896) (lf 3359031) (lf 954849990474891294)) (node (node (lf 132503030849709) (lf 936823494652624904) (lf 132503030849709) (lf 132503030849709)) (lf 1827023) (lf 3473785) (lf 8855274919476792344620)) (node (node (lf 17114341559) (lf 140749434142740) (lf 17114341559) (lf 17114341559)) (lf 68727060930637) (lf 1008906383028650038) (lf 864786794020339758)))) (node (node (node (node (lf 4630585349) (lf 8264979114614571089974) (lf 4630585349) (lf 4630585349)) (node (lf 1581233) (lf 8707691955289546227748) (lf 1581233) (lf 1581233)) (lf 132507192058063) (lf 954870336271843392)) (node (node (lf 10671546515) (lf 918839885421969472) (lf 10671546515) (lf 10671546515)) (lf 100949364644900102929465414) (lf 1144052310303654074) (lf 7379472335485979164702)) (node (node (lf 8633859947400709554314) (lf 123153624793184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 103367511432038938879508502) (lf 3457353) (lf 8855211866882985787432)) (node (node (lf 7852154901) (lf 1153055654153191432) (lf 7852154901) (lf 7852154901)) (lf 1990851) (lf 819744752982736926) (lf 7822338316140471222316))) (node (node (node (lf 4899282953) (lf 8855355989767643299894) (lf 4899282953) (lf 4899282953)) (node (lf 117111747289221) (lf 9002812842170206535722) (lf 117111747289221) (lf 117111747289221)) (lf 141303419363537) (lf 109964249989192)) (node (node (lf 532511) (lf 9371954901322555981888) (lf 532511) (lf 532511)) (lf 5436465229) (lf 9445881521099734106334) (lf 8264979101420431556638)) (node (node (lf 1417381) (lf 1099000915631702052) (lf 1417381) (lf 1417381)) (lf 15101272277) (lf 3359063) (lf 6715398563727063498796)) (node (node (lf 66524816023607) (lf 8781695092272004923406) (lf 66524816023607) (lf 66524816023607)) (lf 16443547813) (lf 107212987924510) (lf 1008900882853265452))) (node (node (node (lf 1417349) (lf 9372026953419035902006) (lf 1417349) (lf 1417349)) (node (lf 99135754527527676485877828) (lf 7674728336952530599984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8389599349) (lf 113262784872526)) (node (node (lf 1026913085091496068) (lf 1008916276016054344) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 114912858317001) (lf 3408159) (lf 9371846796239801221150)) (node (node (lf 8781442908838841073806) (lf 140751649767472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 137453853360330) (lf 3211625) (lf 7822239236948668891180)) (node (node (lf 12550824107) (lf 1098971775351734292) (lf 12550824107) (lf 12550824107)) (lf 1080992019110232232) (lf 918841538044854318) (lf 7379535394676855488558))) (node (node (node (lf 3288457225) (lf 9371900854828492554298) (lf 3288457225) (lf 3288457225)) (node (lf 13893214411) (lf 9003056050843736145988) (lf 13893214411) (lf 13893214411)) (lf 17114783927) (lf 131954482577520)) (node (node (lf 97318121808009) (lf 1144026463994871884) (lf 97318121808009) (lf 97318121808009)) (lf 1990867) (lf 3522871) (lf 1008893186003435550)) (node (node (lf 132504104607913) (lf 1153011673687425032) (lf 132504104607913) (lf 132504104607913)) (lf 12986944728738600517712) (lf 3375485) (lf 7527136367765052981292)) (node (node (lf 12550856863) (lf 1098992666072973332) (lf 12550856863) (lf 12550856863)) (lf 68726792233005) (lf 878307492936286266) (lf 918829989548884014))))) (node (node (node (node (node (lf 1138821) (lf 8855446057362144362542) (lf 1138821) (lf 1138821)) (node (lf 12282355871) (lf 1153014974101405732) (lf 12282355871) (lf 12282355871)) (lf 1080994218402152620) (lf 1008913531397734458)) (node (node (lf 663601) (lf 7600959383852160712768) (lf 663601) (lf 663601)) (node (lf 59928820162629) (lf 9003083092232709718120) (lf 59928820162629) (lf 59928820162629)) (lf 13872496543863466033208) (lf 6346436652957855711262)) (node (node (lf 128104984289417) (lf 1144027563506466894) (lf 128104984289417) (lf 128104984289417)) (lf 102762089264516544363790356) (lf 3350935) (lf 1144001175227400222)) (node (node (lf 3959873587) (lf 7674638242969750470664) (lf 3959873587) (lf 3959873587)) (lf 1892581) (lf 3539325) (lf 864785694508711980))) (node (node (node (lf 13221568645) (lf 7822284278442500816950) (lf 13221568645) (lf 13221568645)) (node (lf 565315) (lf 9003074047650059616292) (lf 565315) (lf 565315)) (lf 140203773452495) (lf 1080971125838446656)) (node (node (lf 14564139145) (lf 927847084408291392) (lf 14564139145) (lf 14564139145)) (lf 114912858300559) (lf 1711436585663037532) (lf 8855211861385427648542)) (node (node (lf 59926672416811) (lf 950356287928270862) (lf 59926672416811) (lf 59926672416811)) (lf 1728663) (lf 3490125) (lf 7379562412976084877352)) (node (node (lf 1499191) (lf 7674584203072756809742) (lf 1499191) (lf 1499191)) (lf 7315726437) (lf 900827138461597726) (lf 7822347323339725979692))) (node (node (node (lf 13490266249) (lf 927841586850152502) (lf 13490266249) (lf 13490266249)) (node (lf 1630279) (lf 1153029268155433002) (lf 1630279) (lf 1630279)) (lf 141303419314353) (lf 954875284275494988)) (node (node (lf 352291) (lf 1144019866925072448) (lf 352291) (lf 352291)) (lf 6510223439) (lf 141304291786976) (lf 7600923336363444011038)) (node (node (lf 26941189349415) (lf 950360687853895722) (lf 26941189349415) (lf 26941189349415)) (lf 1777865) (lf 3318163) (lf 7822203208151649861676)) (node (node (lf 106115288719529) (lf 1153055654555844622) (lf 106115288719529) (lf 106115288719529)) (lf 15503777959) (lf 1080971124227833896) (lf 94566322470956))) (node (node (node (lf 5301723143) (lf 8855301948771138011194) (lf 5301723143) (lf 5301723143)) (node (lf 128107132035271) (lf 1153051258790969392) (lf 128107132035271) (lf 128107132035271)) (lf 16443654356) (lf 116561319755860)) (node (node (lf 8486322021408760414342) (lf 7822347340931912024140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 132506252353743) (lf 3178789) (lf 918821193724297246)) (node (node (lf 7583703087) (lf 1099005866588143720) (lf 7583703087) (lf 7583703087)) (lf 8389369941) (lf 3457393) (lf 9371765739143089799212)) (node (node (lf 1581229) (lf 1062946276330831892) (lf 1581229) (lf 1581229)) (lf 16846282987) (lf 107214061633582) (lf 837765196524503086)))) (node (node (node (node (lf 1204359) (lf 1080959576134516782) (lf 1204359) (lf 1204359)) (node (lf 864793395251757214) (lf 9002803831672416895012) (lf 864793395251757214) (lf 864793395251757214)) (lf 1957999) (lf 1144021520219095098)) (node (node (lf 5704425477) (lf 900825486644019264) (lf 5704425477) (lf 5704425477)) (lf 14027432139) (lf 8389615731) (lf 8855193846986918133790)) (node (node (lf 8560118009301034107016) (lf 1080980466855444564) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 134154915848402) (lf 3522881) (lf 6862963506918730334248)) (node (node (lf 1089971177395601554) (lf 1153019370268934152) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1876131) (lf 3441023) (lf 7822320301741961707564))) (node (node (node (lf 2617319431) (lf 864791192335286326) (lf 2617319431) (lf 2617319431)) (node (lf 1613893) (lf 1153014974235623462) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 107215269625920)) (node (node (lf 118759605059720) (lf 8855392024062220468288) (lf 118759605059720) (lf 118759605059720)) (lf 113813078204559) (lf 1720444884563640414) (lf 7084333437505344225310)) (node (node (lf 11611234469) (lf 122607894986772) (lf 11611234469) (lf 11611234469)) (lf 1777753) (lf 3457359) (lf 8265006128515753967656)) (node (node (lf 12416639155) (lf 6494019603950962294798) (lf 12416639155) (lf 12416639155)) (lf 7315693605) (lf 1008893184392323102) (lf 9371873825534146887724))) (node (node (node (lf 1400971) (lf 954863184614424630) (lf 1400971) (lf 1400971)) (node (lf 13490512007) (lf 1153051258388316202) (lf 13490512007) (lf 13490512007)) (lf 16577896691) (lf 112163273244748)) (node (node (lf 1400995) (lf 9371864833728054919240) (lf 1400995) (lf 1400995)) (lf 5436448841) (lf 3187075) (lf 864777997927317534)) (node (node (lf 61026049810471) (lf 1062965521945559082) (lf 61026049810471) (lf 61026049810471)) (lf 680011) (lf 3473761) (lf 783720901484331052)) (node (node (lf 105565532897448) (lf 828752495148040212) (lf 105565532897448) (lf 105565532897448)) (lf 62129453998121) (lf 918841537910636588) (lf 7084369475098456277038))) (node (node (node (lf 113810124955787) (lf 900822188377571386) (lf 113810124955787) (lf 113810124955787)) (node (lf 128107668971721) (lf 1153022671622438962) (lf 128107668971721) (lf 128107668971721)) (lf 8121147507) (lf 123156242038880)) (node (node (lf 57727112241161) (lf 954875279242330188) (lf 57727112241161) (lf 57727112241161)) (lf 132506252353737) (lf 3195179) (lf 9371873817837565493278)) (node (node (lf 7583834161) (lf 7674485120582419595272) (lf 7583834161) (lf 7583834161)) (lf 1040479) (lf 3408249) (lf 7600896322462261133356)) (node (node (lf 17114341563) (lf 828760191729549332) (lf 17114341563) (lf 17114341563)) (lf 15772246187) (lf 864791194952532022) (lf 7822284274044454305838)))) (node (node (node (node (lf 1597579) (lf 1144009971320422446) (lf 1597579) (lf 1597579)) (node (lf 1581121) (lf 9002812838871671652388) (lf 1581121) (lf 1581121)) (lf 69826438094895) (lf 918841539252813888)) (node (node (lf 1302679) (lf 8265060184905422045248) (lf 1302679) (lf 1302679)) (lf 15906513101) (lf 17114816699) (lf 6715389548831227346974)) (node (node (lf 90068884478223274941366282) (lf 1144030862041382996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 974919) (lf 3375433) (lf 7600833269868454576168)) (node (node (lf 7852204083) (lf 8781587002582412951560) (lf 7852204083) (lf 7852204083)) (lf 1990891) (lf 774708756708950046) (lf 900814491796176940))) (node (node (node (lf 11208417415) (lf 900819989085880374) (lf 11208417415) (lf 11208417415)) (node (lf 117111747322053) (lf 6789194546121779052586) (lf 117111747322053) (lf 117111747322053)) (lf 13577312605488242360368) (lf 927851487487967304)) (node (node (lf 1302559) (lf 8855446067257749012544) (lf 1302559) (lf 1302559)) (lf 8781650092016033906830) (lf 17249067259) (lf 8855256897381701435422)) (node (node (lf 11879686309) (lf 950352990869733412) (lf 11879686309) (lf 11879686309)) (lf 6510288969) (lf 3424597) (lf 9371864816135868874792)) (node (node (lf 4362543159) (lf 1153019370671587342) (lf 4362543159) (lf 4362543159)) (lf 16443613413) (lf 1080971123556745246) (lf 954857687324721196))) (node (node (node (lf 13624500363) (lf 9371954895824997842998) (lf 13624500363) (lf 13624500363)) (node (lf 40136939708425) (lf 8707691961886615994416) (lf 40136939708425) (lf 40136939708425)) (lf 16846315699) (lf 954876383787122766)) (node (node (lf 125905692598437) (lf 954873080487510088) (lf 125905692598437) (lf 125905692598437)) (lf 6510223433) (lf 3514795) (lf 8855337962174994251806)) (node (node (lf 97318524510351) (lf 1062965522348212272) (lf 97318524510351) (lf 97318524510351)) (lf 614427) (lf 3309923) (lf 7379517379178834346028)) (node (node (lf 1532083) (lf 140748494503956) (lf 1532083) (lf 1532083)) (lf 132506789159081) (lf 107213927415852) (lf 819750797746552878))) (node (node (node (lf 927828394254614662) (lf 927843786141843514) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8560262142083443769480) (lf 9002947957855609290808) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523800631) (lf 1144037461594194016)) (node (node (lf 101716705222823) (lf 9372026965513663807564) (lf 101716705222823) (lf 101716705222823)) (lf 696403) (lf 3408183) (lf 954849990743326750)) (node (node (lf 132503030849705) (lf 140746615324680) (lf 132503030849705) (lf 132503030849705)) (lf 2089183) (lf 3506553) (lf 837764097012875308)) (node (node (lf 12953444511) (lf 936849882931986452) (lf 12953444511) (lf 12953444511)) (lf 68727060930605) (lf 1008913531129298998) (lf 864786794288775214)))) (node (node (node (node (lf 2483200005) (lf 8855274924974350483510) (lf 2483200005) (lf 2483200005)) (node (lf 2105537) (lf 9002839860469435924516) (lf 2105537) (lf 2105537)) (lf 132507192058031) (lf 1008911876090232867)) (node (node (lf 10671546503) (lf 9371864829330008408128) (lf 10671546503) (lf 10671546503)) (lf 100948774286038799349235726) (lf 14020088513050675347548) (lf 7527046288075924013086)) (node (node (lf 8633913990596238000266) (lf 131949717815408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777875) (lf 3490121) (lf 774711502937882664)) (node (node (lf 3825508373) (lf 765690004797292558) (lf 3825508373) (lf 3825508373)) (lf 1990819) (lf 878301993499017246) (lf 8855355984270085161004))) (node (node (node (lf 11342520455) (lf 918834387595395126) (lf 11342520455) (lf 11342520455)) (node (lf 8412670172896167502018) (lf 1153019372550635562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 141303419347177) (lf 109964250021960)) (node (node (lf 794655) (lf 1080969471739166784) (lf 794655) (lf 794655)) (lf 53331750412361) (lf 141304358904033) (lf 8855274911780210950174)) (node (node (lf 15906218149) (lf 140751649669156) (lf 15906218149) (lf 15906218149)) (lf 14564368585) (lf 3424599) (lf 6862972516317008347180)) (node (node (lf 66524279136297) (lf 9003056021156922195982) (lf 66524279136297) (lf 66524279136297)) (lf 15369543845) (lf 1144021518340046878) (lf 9371954890327439704108))) (node (node (node (lf 1679493) (lf 7379562422871689527354) (lf 1679493) (lf 1679493)) (node (lf 99135164195684672269221896) (lf 9002893910262034235440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8121131093) (lf 113262784905294)) (node (node (lf 1026915284114751620) (lf 1080973870054113352) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123709085573325) (lf 3440927) (lf 7822338308443889827870)) (node (node (lf 35737416622125) (lf 1098994319501459506) (lf 35737416622125) (lf 35737416622125)) (lf 6510321749) (lf 3342697) (lf 8264961094718503436332)) (node (node (lf 16845856947) (lf 140748897206292) (lf 16845856947) (lf 16845856947)) (lf 1080992018976014504) (lf 927848737299611694) (lf 7822257252446690033710))) (node (node (node (lf 401423) (lf 8855446063959214129210) (lf 401423) (lf 401423)) (node (lf 15772278987) (lf 9003074065242245660740) (lf 15772278987) (lf 15772278987)) (lf 1144050111280365750) (lf 1144046259834699888)) (node (node (lf 101716168319113) (lf 954876378753957966) (lf 101716168319113) (lf 101716168319113)) (lf 1728659) (lf 3359035) (lf 1008893186271871006)) (node (node (lf 864788446912544936) (lf 7674593206973476683784) (lf 864788446912544936) (lf 864788446912544936)) (lf 123709958062288) (lf 3391869) (lf 7600923344060025405484)) (node (node (lf 17114292407) (lf 140753326931988) (lf 17114292407) (lf 17114292407)) (lf 110016824881924623630630956) (lf 900827140340645946) (lf 8265096203806836424750))))))
set_option maxRecDepth 524288 in
private def p16386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c2bf471d89de142a38dc717090d1c4e2c0856e8e23124438a470f9192120a385c09b068202b2267c4cf01361c3c38d83450e161c440e480ac8e171c2c3894717953615ba387c71d0e17133c105872306de1c7c23881f30e2207f43878493095616242c58509040e1c2c0b281c104311c3622f84868d0f11c420044cf8e42133c38f870d08ea1c5c343809303c61c3c0dd8187016612440d6c1ad09ef074c27b85018b0214024c3c2f704620c124bfc48d0a3113d62c584f48e3b02fc3434717899e1c5c0fc87228e2f1c5c38d84cf0e330de41a2821f07011c5e39083630e3e12341b7870d08ea12ac2c4858b0afa1c5622e84a28a7b14d42b6447b8b1614f418e447988f211ec1d1450f8a22143a267c711099e1c4e05e8686899f1c3438f8711037a11d41bc897f0e36261c1a2809706fe02ec03287210e261c74264816f040a1c3c10c850b0a1a16042b9857f0ae21c542ac848706d20cec26747158e3e116422d87188e270ae425f82e705da0bbc39187170e2a1c4c1b7848d049209ec28c829f131b1644297c5690a5d261e4bf871b06f226061a2838092ff0304388497988ba121a4bac47503762a424b7c33b07961222256c36f095923a619b82d506f9234617e835c8e330c3c38c48cd81aa006a464c31704c1139628884e489f315cc27c469187ea2a2a1e3c3c70b11158617f81d70115156e21082b2861f0be4187430b85f20c2a2a8c5530aa1156624884a2895b104c25644fd8a2213f229bc5490a6b162c2c4451986de11dc255451588ee1002278c24d04ed13be2c0857e89db14dc25185730b05138e29a84d58b021462268c5730a6d133e38982e90e2910061b7848d078a12ac1ffc57f0b0216321f5c09701590f9654c857e87c70d6425143dd8aa6138a1e9c5510aa615da1e3c58b0a110f1624684a2876b0dcc34843a7867e0c32181c2370619093e1e383c5065900e606683c7007104c6067804f0261045e1cb84648003045c4c6800112f206644ba4155809e05520a5c397080d045e0a58991000225e40cf897480970f940a8804b022d062e068818a827f2664000813f12f109162a38514846b0e2c1cb840a838f0a4c1ae414b83ae052a0d9c3b708c9052e0d7814a834f0a441ae4189849e006a0a6c227060608d20a5c0d1000225e40c68453133204fe0d28974826304cc08f411d87622aaa08ac33f065900e601c80e6822306cc46640e5876a2a92071c1d703d1037e2c5856c81bb048c55240db835e073a06cc0cb01b903261148244800304f406d80c90002074409e80d91322069c4c680df1332068c4ba40df8196234206cc13d155226640a6898d027a032400081d101b204f4064800103a2071c0f440d981962322064c0c7130204bc064898d018e03644c040018002035e09e80da8003035c4c6814b01be04c406f81110202264c07a897f0786047406b898d01d62604071813f031213bc26884e901ca00041e98995074e04521e9c14101bf00a406b898d0196037c1de8999029b06744ba4115822a0f8c278838509aa1562088c8e9130e032c091814d022226020a6c1230196013c01480df0712076408f411d81ae2634474811d07ba03d40a5c1a7132104760a288e9130e032c0d3899101ea25fc0a6814b132e25bc1f58053026204720d3c19512e904561f1811481af035c4ba413f82462ac2071c981024603ac47480e281af035c4c0812f01b3032c5528389071607740c88013023d035e47489870196035c06c8111824e26540148aa081b32a8c0d380d7027e26640d189910202264c08888e901ea0f744c380cb154a0e2c06c8401031e0a0c0098062827f032c1de845301be00240c740d7822203ac47489870246035c557899101ea04044bf83dd13260f0c09f899507c60e9c219811509da133c2ad856107a60ffc22e8aac9547044407588e91546048c557899101c703d4080897f07ba264c1e180e309d213442778ab1822a0f8c0a08994955f035c0d18aad93322aae229846495472a8c4c881a315552a8e08880eb11d2261c06580f5020225fc1ee89930786038c27484d109de00a406f83b9132a0f8c093811491d3032c09b88e9132225d40d18aa281b7032c01480da954726641de8aa295572664554c3bd15492a9e06580de954b032c551c02901bd233606588cc877f08a401683bf048515e62bc84ec95430ee406f48e9805223a20aac155023123a607d83ef8196036a02bc3ef00ae047a468c3bd08a6064400480de88030e941dc899507c610cc08a840109da15e42b048cd83ae23260c5818d00120e2c06f4691867a0dfa206c143081310241c4840c89b7162c26d44df863a137c2b9853e8d1f1a3c34888cd057a2342348c2d305922322347c2d9059e0b0c474402f805e0f0c072468b8ae215cc28643cf879e1a2c36c83cd0dad14762ba83df8ad214721eec97f130e051c4c043cf879e1a441e5868e879f0f3c1e88700870f0f7c1c383dc893711240c14499893612641d143e981960efc06f43e787d20f9c1ae4a9f868e02ba54ec54b1537160429a4a998b02152a298c27b051112ce1bb832d09660d7226bc4d70a612a5e1ba824d04fa0b7415a4a9584fa0a62058c49708ae0642054c0b1064602a21ffc3e307fd2a4e0db8a91830e06b2547ca8f018202f437e4a8f8d9e02fc45c40d580a20d72061c0c301a9) (ReplayFast.packedGroup 6 0x106020805b05360d14186830f07760be41b98ac50476018c2aa80d48a63094c196429b8082016c1a283b5052a0c3202dc29b0d36025c02d8041068a02ec0558023157d14962be849e8a2301ac556429b8f121e0402d877d06ca01041a2837f05360c44199877b05c614443bf429b80820d141bf82b90f121e04230805b0efa0d9414d877f05c60b9c3bd878504620fd4146c3050a4a0a3214dc041068a0dfc15c87890f02118405b805b0efa0a6c233853104621dec1778785081201ac1fa89c3009a018c00280768a630d9429885250609144613d82b900820bbc3c2806b07ea0a7c288828a8b0f12441ad446d8a86146c18e848904c202440da8ad080b71e043c4804105d21dec1a2837f05be1dfc124836d05da1e1419982b905ee016c230846d0d36025c05d80ab006207a42a0c20100f111b602083450f0e0f2c2a08755013602ac056803b159211b22a0c1bb012611d455085058a8215da195c09312fe11dc18e858e8607074c175c5050b0d010602085c90b960cac1758341061e0c341dd803f06062b14232805b08a2114c565801b0652022a2aac45108c90cae020834105d60cac05480ad0a8a136604c804886571e0c175804106820c0c19580a50aaa0122181c30f061a0eec11e8ac485d701041a0878306060bac056430380820d04181830d04761e0c19580a500c6013426c432b80820d04195878295ab06ec2434ad1807602ba567c24d056500fe01f809901552a761e681c309152a5613d835a8ac300ac12045558062136605d84d8860f0d7c19882cb04620c1a020c0410ef61e0c16b878900821dec3c1878106be0cc41b5854d0a86146c230878708da02a42aa84cf008600fc05f869b012e17242e580bb009a07a42b0801a8ed30b8454a4555807a0f44387446d836a122c24383d108ea133c0e5875484eb06d405441bf854601f421b40e38a36150c54e4089812e02ea020c7890f06022413a8047099e1e041af833100821df4168878708b60dac2a5854d09de150c0df87550e221da40fe84d8808317242e580450082016c00d809501c6022a13ac7810f1209d43be8787068e0b44567432b81560bae04b84d884eb1e043c4835f06620bac3c3845b068e02a405581b5064e0ca4195846d04ea121c1178572811302243c044d9817e1a6a044c7830f0a0b6c1af83310f120dac2a585550a4613bc26c80890efa0fd45688abc95a70d54145408985b60d1c2e485cb15a600ec02280470082133c0b6805b0112006c05f8065012a02ec34d4ad38156017c02d8aa581322a92568c4610f112b3e22d835f06620dac2a68543015602a41938329065606d42368486959b08bc22c830a95970be41ae830d00560a4420c4ac98a3a0982563c71b061126664cc8486958b0c34561c02b04852b0614e898d09612afe0268062957b0a2c1aa849e957312342388ab895770c6c2434ab9882212c255bc3550961106606a806284ff09fc20c82b2956b1234559c4710961138e27183049563124c557c47109550ac61f382b105012ab6124829e9557009c1204a9d88b60f2c38748e9953a0c12292c5250a711c5e27a89748ad315a405d4307860e2a6c2a5836a8ad7135c2b5409d813a006a345c4710b171234255458187ea10d22bdc3bb048515ce38b830488d709f4159446788d60e2c2334571813a022a2b4c065053d000e00183848abf120c18b825c8ab709ec14e455788260e9a2a9c24d04e51516013830c8147028c019832c8a23232429043e986c61a2a1bec02907d10556172855a825b04b40aa402f81de00ba119c22704650a7e1b6829e86130bdc184430585ee0c121b5c36b06f912ae1b784aa81730dc405c44b186de12c2151c36d05450a761b6829c85430db415045058a2214122a0c5530a81147e2a9851e8a2715ec28945258ad2149218ec5730639150e2b985708a7f160429f45238b02148a1adc58b06b513fe2c584fe8a0f141c2af43858aae0e121adc54306b514fe2a2835a863b14fc18e45418a820c720f0c36b11d1046e0f0811b072e0464257c01303210e9e1b784ae818f0be41d3404b818e012a058c0d1016108fe114823e81170bfc04540e7819a039a074c0cd01d10466067811887070dcc1c1437f86e60dfa186c2f906190a061168280848308a412042438452090a15ac3750569094e11582528243033c090411b819e046a08fc0cf023d0ace1ba82b2856f0dd415b44bd86ee12f20c8c0d10321063e068818e831b03440c640bb86f202ea174c34305d1015e0678056954b006c04a80aa87030dcc1a1838095470dcc1a182ef06fd2a86245845d0f112a661ba824d0659137628084dc85d30dcc1744a918b0a149e2a98526946314ec2c244d5849214c412f84d50a450ba6174837e8d170ce434541bf837e11d42434a2d85be0a62345c713094514a63458218878f0f1c10c40df81be14a228dc5730a3526b624489998ada16262c5836f0b1212aa4cbc4930a3126564648516860f0bdc183456586e60e022a3c24904c1134e21c85710ae61592001c0030a8e134a236c46d08ea0cb404d8754932302a4055809b039d156e126855a8e431c842ba453b8aa614ea4c0c3731301136628884d89193162c294430385f20c0a391c3d1067600f412482c304c11c8621b85678ad2159a38fca2d135a054451844f38ad213ca389c4870aff)) (q (ReplayFast.packedGroup 6 0x2b162bf849e906311d4238883090d71b44454882f10d601ac27d4aa588ba117c4594a8580d61b2253ec22b05f60cb2086c38f072a0f640864573866a15ca526c66b068215ec187432386462a92516c31f064e02aa502ca05145a04ac0928a4c945b29940948a3893df025404549c5863e0c9c05649c386821a3a4e0c031004601224dfc347015602b402381ce8e1b0cd438649bd868e19ac13580aa93772ac424981870b1a14040e9453f8aca0dfc17784c889c70bdc1b2853e890b138c12e4313890a0c4c245497188462b3a200c47106d2117420047858a6a2ac23bec3a7131a027a38dc365066a1c6a32dc45b0cb51c863908a9c8e370f2c11885738ae6122a2c3c0b30b0d167e0e580ae8b3b16742cf801a8b7716ec2de801a8d1f19ac18783bb15ae090a31bc33b06ca08c422f86368d0711c41b2845b0801196e19a8ac68c9f0da4118863c8c9b05a410c464586d22b12253c35f094d055601289ee825b0ddc0aa40cf819e04b2321c33d0619153e0e4809b15d50b560f082d50a9e159c21c411585f2045231ec45b0c6f1c6c18242b1857e092414e405586ba015415845f984520e741c68afa8bab117c22e86688613118418444ed8efa1612184c4ed0611173e2e783f507fa17522e7c64d07ee173a2ebc3d914262a122e6c39d071a11a22e3c3310f0914ce2c684ef093d03c61ce838d08ca171c0788af707320e4c2e685d70a660fd41c084c30856130c00b80b7002201dc31b845d0cba1a0c03585f88c6f270c03f8635844229922ebc017016e00442e3807704522c0c078839907261a04334865f00d6260426186850856104422f89c48b9b171c2e6865105d226f426189808b9b005c05b80110b8e01dc07883990726175c22e85cd05d20e0432184c300d6195421584111389175e00b80b7002201dc0788af707320e4c327865d00d601842eb898107ee130c341842b0bf310444e045cd871a0e4c1ec8017016e00442e3807701e22bdc22e85f900c2173403586370ba20f2c1fb8a848b9b270c4df83f7079617322fcc017016e004403b82f30d1e190c03589ba8b8f03c457b8393071a17041ec85f10c6a19442e3845d0bf118d61c683930b820f641148b0301e214cc340863f0cd20f2c118845f14f917e61148b03001a006400b80110be2191431a833507962a2453e84c30aa611c4241832b0ad917c6114822d1459171e114822d145a193a299c229160603c457b83f50a6618f4333823108c229fa299c45d0a6517061a182e306fd14ce1c6839307b203c41fa8369050608a45818af715162a1453f84c307960f342a985c1091a073424f8aeb0afa026c29a897f0be103c633d867d160219941b3833508b626041a284c306fe19fc07882e305be18ec3268231060a14cc195c5350d1503c64c084c30cfe0d141bf867d0cf62c04332845b066a0bdc1c6839d08c62bdc1cc8017072600441b880b700ee196c215806b1386271420b85e501e21934174863b04920cac0f885f881e300341c6828307fa0bcc2ea8173136a020c4b88271008e26fc2e380f101b226a2581c33d06152c06114839d071a0cf457d4aff88b62a2257ec229073a0e341a08afb88ca0c2a4dec393073210ac00b80b7002201dc1c683d913792be624e835c95ef0e341cc840700c210124dec6810cfa1a1432f863f079626f257ac4ef0e212bce2388ac893f327344fc819313a926f6208806b1379284e509866c9483295c520812b146d295e092812914ad160623e85808cd70d041864641845a08ac1c2458181360cb22a9c6550c8208c433544a786620daa250c2d30b01107e1728552883712841a584a6818b107c20d83a2805f03140174af18052006a577c04f02312bb636482310d85141e45d80bf0da113ae1ea850709d506ae0188076835306ac18d81a88c8f092415f829e8c8b191c322801a95d70d14056441d833e06545044251883a0944159428d86660a3219bc337057e0daa574c337144f0d8c1b544ad892612b2136c027076609b41214a138ce20f2c31c4a05940a289c0938a0e93e7066c50049ef81fa0fba4e6c9ef13e6285c0d189cc93e706840cf89f293df29b44f781a5142509de1eb827695cf0d841b54ae5871e0e7c2324ae380e201bc00d410d819a032c086402d805a0c32570c34f15bf01ac14f4add86aa0a72131c22f04c52b6e22981b295b311941dd830c95af00ac186414180520502568c04d00f12b26249858889fb265c27e89748f1311d434d44dd89ba074a27bc0b3092213da27dc0930f1202cc27d83dd01712b1e243857f094d027e13d82a0813b027c04e44f7830e13dc3c4450588122a2a244c50509112b1624883f509490a361b2823105192afe1b1869a8eab11d43aa4aa187fa12924ccc4710f011a6e22e869a877b0ef45534789812625d229bc3a704df14dc1b5426784de099c196478786be0b6c2c4478588ee16262c4836a82830ee40a08aa68f070d9c1b488ee8f0311743bfc48d13311df62a8836a8ef7121c1e9836a87070b9c1c144fd89fa16523aac33508b60d9c563471385da0e0a34dc7130e21172e4ce808314d509de12682e504ed09ce02381cb01362a7a11dc23b018d032606482728b1316242a445c988b6121a213c073056d032601380c8884b08b41ae438588420aca14dc4610ab109161c282450465016e21384250745) (ReplayFast.packedGroup 6 0x2a9404d84bf06ca0bdc1a2837f0572091c13c871b07ea07fc08a81470a4a15bc13d8313079a02b40e582ce822b0fd419a830108fe09cc08a872484f304440138981097e02f41238301154a026c1b282f7068a0dfc0ff88670e2215f42c3827b015a072c13c431b8df60c460f28040848f0c045528335068a0dfc15c88c10e36224413985c10e6a22a4123841504121fda167c7270b821caa13cc731114a15cc171888c804f02f40134277866a0d941824263808e09da123c3cd02da1c820c4c123083104560b68a9d079a134a013c111048e20a40498475004e22ec1b486230c4211740dd84f710ca098c08a88ad0e1a15b42b784db09de080c3f8806907c602e208ac49706ee0d1c17c866b061e08ec1dd811708ca11e422989ef04f201640c4801b0132045213cc2830831098e0888247105222ec22e83690a2a22f212ec4ef0789091e04d8027068e0444123886503fe044412e88ad066a009c45d88bd04e61cbc0e1899884bb044401383470136091c43288bb05f219ac18783bb04e61194397844f03862a64451825d03fe22f212ec2bd04f611c4246899906222b0420b81fb0fe1091e45d845d06d20cac2ac88bd0afa0ddc23e88c9048e22b423382f70b0e09e413d88a3153204b42668968848f0be408a8a99048e1ce445140278222222c19d88bb0506117412e872f004e20a423a81bb0c9e270c456425d859e0cec0e1803d07a215cc24588ad0aea19ac1ef8262804f044445d845d11160b3c19d83690506072c12e8865063622b42338231060a14e426883cb0b0622dc43f804102f6009c54081ff09950c6e1a08a4d0a8a167a12ec1cb08ba0b3c19d8369022202cc1958559117a15f42c285830412136c28f853b0a861fc403480b906320c6c385848704ba22b2191c35d00a20c8a29cc33b0a71167e04d859e92230da4550490d86d2156246ec45d08be2432240c3411609097619d836504620c14240825c8e7309ec035885e8abf0d9415e827b0462144439c852a8a0311c4059849312322abc2c6858f0a02150c241819703a5037e19d851101be121a29cc3050a722a6c1ef856f0abd220e1e6831290db150c55d485f857a0a7a42bc5110a5e16443454511859e09ec28846438b0a149c145418984560622278c7ef09e21fda21ac2d302ce10d2278c36507ea116c24388c30ade148c563433d867a2b5c3214343868614fa064c2e3049a0d0c06484f08fd7059c3f5473b8a86146c2458acd04b90e0e25f83828a0b218c436885710bd11fe431886715f6217a1ecc48d092221b21dfc863110622d21dcc475037a121a1d9c35d00a20a02181c52f0a7108fe1818558822308fc088439588ba117c488435b87260e7423f8a7c850b0e741cc822d15f109061c6839307b108fe10f898082170e3c1ca80cd01960f640854005800a018a0a3c37101661244142411b806201d2088c21b043e08fc23382830222243422f8a7b038606ec39d885504e623741188a810482010c0544111842e0a0c08881ef07ea1412088c1e703c611740548a0108ba29ec0dd8195033e0d6c53a8a2b02aa009453583b903e2044408d8a8b146a29441fe81470e9108fe10d866b06820c3c1dd80ad0652079c2aa8aca821f250449a819912c5009e120823f077e009c1d9810e923311c424989ac84e309c41c348df8aaa0d72321c33d061e15ec321424384d6151412148db87762b0a469c2a706b910a61ae83e708511c3e01d833b07960b34387430989220c2208bc389022d14ce24685328de711d4379485788e2193a282c1e708ba1412292c4910b0e1492299c5330d15161e1b8858690670cd419d88d28f030cd44cc435b88ba0da41b8881d10ae212c05984910e220bdc19a857d0b0a0d6c29d8781060a08c441943b987722a9a461cac5090d220e1b4832a90ff0ff420d4857903a0cac42b484395b20c3a2b9c3d106ca08c42b9478184f209ec09688428e73148c144432b88ba0cac2ac41d589fe075237dc45b157915de1fe828a860f0b944b841ef83de0c1c45b833906c2025c14182d106d615342a18577105611d44df81bb0e1a270c457457783fa1bea183c8c308ea07e40f6830710fe246c48c81bb09fa0c543c043078506230c23a8739138615dc19c836111be24441658307034618da2bbc475037615da39cc33906c207e40f6834707d606d42bb88830e7224822bbc33908ba15da461c1f903da07cc428881f10ba0d8419c84710e73124c16885888df7219c19c820b15e6230a379c47110b907be0f788b7017e1b3236bc48d0b1115de2bb848683df2c341b481ef0df60ce446d87390d6e072404d870b0de6116c16586d711d30d1c05648db867215de47485768e7311d419c845d15a907be05f81ef03921c2c22e846705062b9c2638a7b03861ce413982f511b60b3c5414ae783ea07be0f780bf10a2246c04984fd03c621fa0f7c0bf10a213dc0f7887e91d315441688ae689c711d456a428589de2a6c1b4833508b60c1414284e285970b2c11888e906d50cae195857c885310a41404285850a127a55ec4ef0a460da41fe8abc961b246405f870296171164584c341061d2c1e08981d4960b2934581c54501552bee22d871a8ad7086438e841a886b105404f856b08692bde1698415013e15ac250409f882a027a569c005000e01d2278c34305c613c2563c34b15a5))) (q (q (ReplayFast.packedGroup 6 0xdfc15c874d05d20b7c3a0874506760f2c12482610a2e14d43a7874d15721d44261820b008202f434a470f81360d1437dc1cb015904d609a81548a2710442898ab889431044164848d0942158c2adc8c90a6a156c18b84b083c311c40f0465b898a1c4a2b4c24904f615a21b7c47506dd08fe2488187047d193e1a2837e848b06dc10c4227844e091201cc49703d100de01c80e7006e0cb2184c3670611148e1a384688a43148414544d980622b42144c52305110eee05684d90151090e584866b07760d0405482430769028e1bb847d0145046e04d834107d602ec0d78207015615d4018811a8327064c0cf819914dd064e4fd819313e9172600b800d00c5005600a800b00c5161e30385f70ce219d427b85b487a7117411d41e186720f2c0f083d3090504662c28551094d014e02981188aeb0d04581428984620a22289c98d054513a60598093017108ce1d5802f0466144c274457382de1f5208dc04d003615c408d43ed87da047a29ec3790849137e0c7896089570724385446984360faa0a9c0e102a50f764e7819d143d0d4e5008a7b033e28aa1a8c2f905fa11a2150c2a305420c5c55b431d86a212ac2c78593063a0f741a980b886a30d641a884df0171001e004800703ba04bc08f8397032114ce3a884010e9911b605e804086df0ce455f41c5817a1a5422d8335038a1cfc0fe82050e7a1d441dc853d12fd071619a845b06ce02f434a85590afa160c29a854315620ee43a8820b0e79027e02080bd0d2a1d0c1b483f5038a1d1c22d809f0ade13bc2ac849f0e7e12341028750838b1d0c0e2873d161601040de83f502de15aa0e2c041017a1a540fe81e8813f116c19a83b9013e071439e874104e6133a1a7c74d0e9e12341b7834508e214cc3a383b5057215cc17482df0e821d141e58411157209242c78ac1069e11b22b9c37b0e86009c38c86948a671d3c1b3845b066a153c39e847112fe14cc2c783f50a861d0c24182e907961d022afc3630931135619c883288db0cec23641bf859206fa071c33301c5108615d84d4859b1084166418f85fe0bf40c7446b86c60d7c48942cd86ea09f417082cd08d5157638888608a7f11645848aa48a3f0d8c388450582de05943f1442585f610920e2c1c5110513c6163888689b70d8c1e244d388be138a24cc49107ee1292201c1c112f10e8e0308040860f09f4183427f8a26157202dc05b056d094613e82dd159d093608a88b484730b8413e825106ea093413f83a3080608e43b443a387461264468438584fa0b841c242d587960b52268c45f013d0c361938099119908f61a0803f061a08f400d448b804e2272244c2490576097a243c45d09c511fe23a84888637070c18d447990c213dc41142eb85d61292227c447099910e619a85c8886b116c04f441b88b60ee2181c345060510560b2816f10210f7e14a8560877f116c2ac433d85da0dfa191c3f708350c6e1e88312846f08dc335430393020dfc177c2ed09910b36192835c85230d9c2ac4277852219aa133c0ff01ad091e03081e884770d8c0c1c3390ef505b618a8aba82230c5443640df87960cec2a1873b062e25ba04fc2cd07c5009e013809f05060cf41a282830cd60dfc18783bb048608a417c823b068a02ac1b98246813f02f404f80271302044406f8863068a22cc5528369077e13dc2ac84bf104e16142c188af0136147c2a1816d0e5a09cc0e588890e1e02ba0b6c1c31105037e08880bd08ce2a9405e8111013e22cc013834506fe0ae44c080b702da209c23a81bb0306222419d80df090e22842ba82e70ace132445783cb07ea080c21c816709e1060e4598aa30b8214fc45788a107ea2a1421a82030fdd05b605e809f022222cc013834506fe26040b68889030607fc2644183897e0b9c45a8857114105b604d834506fe0dcc55182730a7e22bc396818308fa05b41e6895b04ce298a123c55508ca0e7c19141838406060a04fc09f004e260408884c9022202f404f831b10620c04013834506fe0bbc1738277154a091c18183df0b1a25fc412855f10410f7e0888027068a0dfc04f80bd06022a94181831b106209dc123836504b90c6e013809b068a051c1ef8471017a027c013834506fe260408884c904ef0d9419a830105720bbc55284870ade2a6c13b823111221a6c18d850487bf117c04f8111017a009c1a2837f13021324181c2ef05ce224c45582310a220c0c13b4115846209da04fc301022202f4552809f022a02f40138981097e0d141bf82b90222091c16783f507c60f7c0dd836505ee206c41085250b8209ec41243df804e0d141bf82b90222260425f80bd022a027c16783e3048e0fd40dd83df10410f8e1b28231079614e21efc5c1104a01ac21a82030f9d0b3e0dd882a848f06ec417409f822a02f40138981097e0d9419a82f7068a0dfc088809f048e1c6c1fa82cf09221494461827b08ea20941718820859f091c38d83f5059e0d94088881b065711d432d42cf86ca009c1a2837f0572044418d865b0a560c5c23a88210b821ce4412427984f6217a123c335004e0d141bf82b9022220ac23a84f7090e219c18d856e813f045405e8027130212fc19a834506fe0ae408880b7118220bc38d84751122121c2e0856d115221ac464806b013e080c3fb4115804e0d1404d8115028f06d4056411582220c040138981017a) (ReplayFast.packedGroup 6 0xbcc005806f0132016c1a28981097e130c32782b901320dec06683cb00e2005404f846707760bdc19a83e3113a1b141b383710a7203e4083803b01c6160c2ae810b86460c42083c99b015202ac4c8859f04ae06d4048847f104503e61c380eb820a041c05440cd910a009c361409f86ee012a04cc071113622fc462888f07ea0a3434788b080d30d144c084c3002a12fc3278099015602b4081806881330c9c1e7407188b22c24299406980c20612022c51d0e45005632782b91302130c25f8345002a011404c807100d2002a04cc045002a193c15c8981098612fc1bd82e905c602c404f80c30132009c36386d104f6059c1fa83690d5e080c35d86430e21030e44c80270d9902c604b820b137d01c602280150c9e0ae44c084c3097e0d14038806985be02c4102820b041a01a445f81670fe901a629f8069019a03ac061833b0fd503ae0b387f6819b059c3e740c389c615bc2778323074501a644688c110ce20ac167833b092211d40c3869b069a01a2058c09f0a7e030c452888d0d9a092419d80cd1056026c058852d0a860c6c37d87308163092419d80cd105601ac4608adf05460d5c1aa834903fe219c05885590fe615f40a481d4819b0db423a809309c615b44648ae108f502c605882091055030e030816b008102c603f84fa813f1b3c45f88c5114e059c03587f504060824434882d092202cc274818709b901c602280151302130c25f83450c9e0bcc037807111361b3c45f88c502ce0fd41b487f504060824434882d092202cc0c382eb03a501c63278981097e0bcc022801509860d141bd805b00e2026644e86c502ce1fb4104820308f101c61bd83451302193c25f84c3008a0bcc02d8015004e1b44361816709a20da419d86af0d92080c10482430d761acc0da878880df0ddc04b80bb00de12e425b88d300e229f417f801b004602aa02dc53f06ee226401386cd040a025c05d820b10ce1a3c25b88d31056061c233818f12bd002e00586110c5218543128a4d09a2186a022c01502de00544c084bf008a0814105820d082a016c282805102ca203a02dc1650ae50146248845d0382061c23a8098808b00544c084bf02ca0114101820900b602f435f86b70e0601440e0849108ea117404cc069069a1c5434d857d062a1c5a034c47503a606b4088850280b702f438040518d7e061c35b4045817a1ac201bc6890e66009c394401f8e260a0200ac34506ee012c00f82a51302130c25f839508ce0114327803f006e02ac0568043008e03fc0848069013e026416f8aab0812018c00a83c100a200e406a832505fa016a04cc4bf05e60a3c1bb84bb096e0d741928098813f193c026806305be1c6a034c345006e02b402280ab0212011c1bb804b003e260425f83950c9e018417981e500d20a9c15582a9013312cc066895512b210c44ab4069806e02ec02283450156260405681cb01f2130c25d820f00bb04cc0ae4037930212dc04b8327068a011401f83770096007c1528981098612fc1ca837b01aa0264021805d00be10240f4820300d201d401b4069813e0a041cd80690ffa0fd440a409f80f6262204cc30d0132042c052810c8133193c17482e30131012e32783450cd617e45848ad710860a5446d839f08a20c344de401f868a260426184670766256c02284bf0c9e0ddc066803f079e02c453484b701aa0d7400f81e9040a07640eb8203147227bc03a803702a2027c50280cb15e1007e1bb895b130212dc06a864f068a12fc0668a6513d6011401f80eb024604cc09e8a39141e007c1d780c309ce15e40258037054e1c6a1e7c37700c20a3c01c835c8777225401386c887670ddc25b842487370a0422e845f004e23c2152c5d508250a06140870508c21bd2140c45d08be1bda063c0bd0b7102c61bb84b501aa0a941ae4045808a26042618345132102661938425061a03541ae839b050101164c084c3068a193c1d9809904d2011413582e9018e119c06b80b10146256c0d289388163035c23389bf039e0c9c04a83bb06ee062c05881e508310eee4e6841d03320f72051c3770b0102664e080230c9e012404c80bb068a0eec4c084bf04e2130c21481cf08ce028c4aa83cf12b50ece4c083450766008c38743b38c9e09ac335846705c60ba44c084bf04e20ddc49689e513d603341ca89e7086227a425a83e707651c6e568820d00ed0f3e1e78713817a14ca387c92d06ee0eec02480a5006612e41964533954a231423088b08853193c1a2866b0a8a09ac14a8a4c8827199c2308680872b0e5448f8461121d103622e845f100900de4c084c30c9e0d1401b841303d2249c1bb805d0972093c05d80ad01560cb410781cb014609a4024424f8136025c10740cd852e103201bc9270a2e0ddc02c806102660174214815d096e12e410480cd084a0c3412780ad015603e401b430d812a0c32214c377096a10a228bc20303d10a961f382a50501104e0f2849706ee249c1ae864f068a0a3c56589a10832119c01489b5034a26921bfc4710e190d3e2248180838b104c20b87aa81bf1d2404fc74d0a66145c39e874b068a15941a78041037a0dfc15c874f013e071417487470e82037c0b7850d043114ce1a2833d0e9e1d0c2b284bf0a65145e3a5871305d2145c3a0870f007a133a389c74b068a15941a7874d013e1d3a1a7c34f09861d4228bc3450aca)) (q (ReplayFast.packedGroup 6 0x287a0eac0bb03ee01e2010c3a904b20082025c27305420d8c0ea81ed03e607dc0fc823300961f8c409897f0b1a0434277829b100108ce13982a103da07cc0fb82330f9a0b6c08c810d0fa104661b18119053508ce150827306c607b40fb81f9021a08cc3f487df05b612342e3423383f207dc150810d046607cc13442a184e61c640fb82a106ce04343ff42a184e607e40fb8719101a075440381f30fa611dc2c5858d09de07b43f0849901be018432287fa84671c640fc827303da07cc0fb82330fa61f84406897f021a16343ff88dd051f13bc1484233846607e413981ed03e607dc19c8363051e1f343f482db08ee1b5a147c27306c60ce411982db051b0dac146854a84671c640fc81d504e607b40f981f7100e012c3f1823310250a36277851e84e704340ea81f7102207dc0fc881903da07cc0fb82730fce1f64402849308ee0cc43c342738e3207dc4054271866a134a0dfc1bf0a8d07560e281d4800b01340028ad084af0924118827b0912265414f41d583da07dc0ea87e1021a07dc0f681f90fd207cc3ef835f0fca0ce43e684770fce12340838589036a0b5c1f583470fb9075612b810d03e607dc0fc8269081a09c455887db03760752138c3390b1a163c27785430a3e138c3ec4269902e1f5c2358803102a265c1ff829a84af04340f981f703f21f4c40688090ffe0cd40dd8999101508ce4cb836315ea16320eac81706de20620e9c2490582104456e8ab2834f0d74147841882a305443de81a70662074c35581d50eca08cc02081ed0eee07e43e589970b1e150c26987c68467054406087bc83ab05443de81d5041f030402041d583a607cc35541d382a202fc3de41a782a21ef40d387b706f20d040868acb03b607a20a8c1d30f46054402087c7068a0dec00a81ef004e1f2c05c86ab08e2070431b8097160a1eda0e9c1510c9e0bb406141c5868a07120a8c34502a20716262856482a31f0c05c87c707960cec10b800b0e321f2c355850103c61dda05cc1d505d20dec05c81e3008202f400a8aa30b8205440b781c50f4a1ebc35680890402019406f8af70f95071617481e3008202f455185c102a207140fe820e838b010405e815102de00541078201038a1d940e98758841f02f4119869e838b11dc020837b01be155c2ca850f0489054632782b9002a0dec35387c50f3e1eac0fe80890402012c03280df08ee07143be40b983aa0ba410780b906f62a8c3e0879f004e1c6435340b985d2170432782b9002a095c3b687a30f4a1e6c3d087190d3e01ac05981510a260c6405c425786f6095c134824f0f8e1c6401386aa84d300541bd87c90e32009c356424f891a093a12bc37b0f5a1c6401386a0849f0da41fa82d304f610442ad8520846705bc05e86ab09421a82107c1d503df2a8c06141d58f2a0dec4c080150c9e1e6415c81d500821c64262869d0f26009c3c582df0f1a0544035854f03c61d5c274876a83ab1e5400a8799068a0dec0ea8793067a1e2c3cb80270d3a025c58286830f1d075610b842f0185074e3ad84a10ecd00b601683bc835b0ccc11882bb049212120b3c09302cd069e05f86aa831f08c42104171812e02ec4e080aa82cf061c05981ac82c70b94567415d83ea1ab20a6c1d7031900ae01581a7083103be1a0830a805f1124266401d81de0f0c12c801d075a08cc01783f909d50086010814c82a7045c205411b823623cc05e86e9018223d404b80bb042e0d0c1a283eb015601344e0815300860794031411b842e195432980bd0dd2025c4e1811b137d054e0a980c111e9054e47e887506ce118414d85830a86054c420805111f5054e0e588fb0e6e0cd454e831b11ee2a8c467415189ca1654270852f00d61044150409d813a0cb20a4c24905860a8a089c27b0aed044619c82bf0222191c464852f0a9216441b5834b155d044619c847106aa0d242c4410d868211a2085c0bb06f2004400b835b040e01e2083c45b08e21dfa07cc337082e15244648535156e0ac2071ca91094903361618aac8097012c41580cd01822142066c04b01872604029c0150991012e025883d00a6214406187190d6d014e1bd804b107a085c0f788588097014c1a084690d6e033458483730095014e42d884d00a61adc42c845b066a038c428864f05d20b7c41a8845049201ac10b800b0de621741b881e3103e2ac42c7831d0a8602440b681b515d5038e02980bf0d6d033605f885080a701840fb87d503da207c04b80bb0ec2014c0b08113043e087451d40c3804e2162058c36708b61a1a04fc047153d01a60b181528097012c2334037817a002a00ac981002a193c26184bf068a00dc034834f03ca093c04cc0ab020602b2037c2fd032101a60b88516806f04e40c2400b8c9e0ae44c084c3097e0ddc038800b05d20b8c0258037113622fc46288a711621e0c1fa827b05ee016c02081e510d2149405886ce806f0dec1a289810c9e12fc261801500160ba417180710572119c0348027006e26fc04b86c70d6609ec1dd83350da20da423a81bb00b61a6c02081e50d7500de1bb809b08fa09cc055849b04e209a4106832d018600dc1e6896680d3002c4c0864f097e130c00a82e900e2227444c8895066a0d9c034882304e6082424d406988ea138c0dd869b0ade2184277810a80b721fc548857680170d144c084c30c9e0ae425f837b00d2) (ReplayFast.packedGroup 6 0x44a03cc6d10d92116c3674037829e19d2005c00b006d01de013864a8017078c0054037801601e405b803701b20e7400b838d002203e40bd862f0c46039c580849708c6187422d802700ee185c03589c705421322005c079001604440d681bf01e2131408340f181e2131a0dfc1ad022200dc00580d9098613043038609058a0ce4306836306d615342a1860d03ea121c2f641ad801617f40bdc0bd00f1044603c800b1302041e05f860681f302fc03c40e985f60a1203cc17b06f2025c07480f900f20d140df407981f205ec07481ed012e01e41bc80370c4619e40fe85f706b606f419783410cc6041c33a40f982f60814074c17b00f2002c0748606817714b42c781d280f305ec0ea800b02f603e42fe80370672036411480970cd602ec301806506be01e42ff83370222153430785430416183420d85ec80f301e40bd40f9806e036410281ad018218cc238862f06c617e419f861301f207420dfc1fd06b506b60608037037e0e741c6846306f60814265861d0c5e116c0d681d1840217620dfc205018218ca0d6c0d907320e4c0a28417085a2a320bdc0d902f616d401b8019001a004400b81ad0b3a0ce4114866b058e16b4253854d0a86134a0d6c17b0b6a00dc06c81ad0b4a06fc00581ff0b4106fe2df8471045219ac16381c10b5a0d7c22f8182835b002c0f585a082f716f4580803702f6169400585a10b5a116c1b380e7092e16fc23881c1087209742b7417b8016078c2d0417386ce09a2029c5dd0462176a01ec49706ee109201bc03d0b7200dc01e85b9017a18ac0e280f0807b002c3058017002215040444037817e19c2005c037001619c405f80530b71002e01b803d042e07441cc839d038a002c24e853d01e216e20a7c45b0cc50486238833915910286332845b0cf900de09082290cd6028401e80d907320e741c9838d006e10ac07880bf0cda19e4331867508c6131c208845b151900de01b81f5016e074405f8586824300f405080b701b2005c0088077017e01ac0e282290cd60e741c6866308c619d422d821f138d028601e80d90142014c0e285b5058e08a433585ad038a16d408c85bc814300f40e882fb01420dcc09081f90509048601e80a1160203641cc839d07260e342db85ad0b7a118c22d81210b4e09041e58a89098610ac2df8411150d04862db85bd07020ba426185a9049e16fa050c0d900a616d42db82c5067216f41b1828c80db0184203405383aa00f60b9803d00da02f402985b500f302841a3807880a700f41c0805302e60304090803d02e62a8c05e80a10b69048601e817300da0d1c55181bf00f3005c0088379012e02ec03c835a818f0efc2bf8438807b031c01e80d915fa04840a786710d02199c1628118829f0e741c680c7007a133457e84630482053c509867515fe198a0a7c39d071a031c06c803d099a2bf409084630482053c31f83cb054a2a220a7c0d9007a031c57e8121058a13541b1836b0a9613bc1528558824318ec33d866d0cfa199415f810b894e116c147854a818f0dcc0e882fb002a0a1203cc20d00f100f60b9803d002a07441cc839d1602127429e82a1018e0e740e88399093a14f41bd800d0032005c008810b0ca2009c2dd410b873a07441cc849d0a7a02f42d485bf0d0616b2074c345002a042a01ec173007a030431c406d818205ca01ec173018200f4325867101b209240b982c3035a01b4284850d09fe232429a85430a360a7c0a48ab10e460d5c1aa86790b8a03a410485f708ea06f433a8afd0872198a074c40f03a20e6400b8393002204842f1807902ca02f458385b50ba6082c0bd80e9135e053c38f406d8ce2005c008823300f201b40de85f7013602f405d85b4846706fc33882070bee06f4036c64d00d906b6032806b011216d2036c0610ba500f633880d9049208a414182bb05e200f40d6823304b2097c036807d0bc605dc52e425f81b209ec3388229002e004442f89b90a5e01dc03c85911562083433c423381b219c415d827b0492097c56f82330b69097e19d82290a5a146c12f823104e508ce04b82bb0ad106b6114866b0cc60d9422f81ac807b19c40068393071a00441ed85c500920f4401e8992837f02f42da41738c5603641198623058e05cc31982990f0a15220b9c1bf002e004404b820d02e508ce00a8233037f18ac2d280bf0c4600dc15181be853308a414c41bf81b2189c164862b045218cc24984111566164c2a881bf0c460a662538298837f189c06c862b0c6610442498ab30b1e146c2c8852f0ace06fc1a18612837f0b2419d83cb049206fa151c37b004e185c150c2ed0c9d0a66335861c83ef0cc4165419783ee27340cb819b07b9075604b801700220752139c66b0cc509a62308514846707441cc839d093a14f2050c0a1002e0044103817380f202ea076c229045a0a62073c3730849036606c861901ce02f42d540e781da039c32c83450217025c08540ed81ce005432c40e78cbe1974114866b0cae116c07380b10cc1039e06c8619017a16ac102820b0c0217cc2488475037a0fa206cc1e301b22bf432b40d980320e740c886010cba00341c9838d00220c0422f85cd046617cc0dd818714da07342e180e701b228cc50b80e101da034c2ef8a5302e61742119c019073a06440e483010b9a197422f800d071a07dc0f38aa683ef27344fc81950332)))) (q (q (q (ReplayFast.packedGroup 6 0x20dc12b8846844f0224032864f008a00ec55182ed05ce063c15540b1895202c40c7c64f068a087c0228b090cd6151413582ef0af502c61a280b10952087c26481ef067a0adc1594167866a063a058c4a9043e059c044806509920704327834515460cf417389c30162089c2b6837f10f6235c48081c504ca135c2c98ab0844f232429a8ab1155e21bc151887682cf12a410f81e50992193c181820101120b9c0024155856a2312022c015008903be15788c6808b087c022409180ca2ab2022c045099101c62478226808b0114262809100e205543674071808a131425f8091118e231432781ef05da0b9c447889b114e0da4288852b09de01c41e24091808a12fc262837b0122193c0f782b905da0b9c44982af113e22ac044827b1386019414488b481230114262864f05da11040aa81ef08e20dec15a80ef03ca14fc13a8243090206d4048809b02ce009c35d84fd0d65059e362886102ce208a13ac275004e0da436186c903a60f12077c1ef13860dec0f78041056a14fc233856104ea009c1fe80ef14fd09d60e282750f010ad624586d0831f0d940c74045808a12fc26282b50c9e07bc15c82ed05ce238c47d890704f602f43838089138601941448914856b0ad40228aa30c9e0bb40aa89c3057e1e0c05e86e50dea0a041e28a3102f50afe05e86d885771234139c0bd04e50ad602284c50c9e07bc15c82ed05ce238447c890504f602f4382808913860194489828984ca0a24295404582aa0112058c0b10569016e13d805a808b2a8c25f84c506f60aec327834505720bb4173811b004e1c2436e86ef08ba09ec022805b0d261ab40f286c100a2167c35c42bb9546193c17682b313860ade0e08781056b10040e242b388e202f436d86e7038218dc4e186f685630da40e242af8da6009c44f42858b1e150c2014137845608b4142400180f602040004029826e00a40bb83ee855723e4470891304ae241204ec37901390a3639780bf0d1109860b4862680d701ac12b40e58246039212ac12300c5056e0ad8088830b048c0c24241817a225a0a5c38b0295064e0c98241024a0952077caed0d8900b61a0837d005a03ba0e9ca310191039e07383f707f22272073c8c107fa226205dc341051a0c3a022c045063501f61e5833b05b211c407380bb0492074c28d807d04c10aa6230845f12450a9e52a819914210a8e1aa80cc83a70f2c0e941bd837a14a41dc41d3882210dc2b188c90a6a074a063c367018d0a7e1b383be818b08ac062428986ca0a2202dc36900b50a6e1b3832a82cf12440b3429986520c32147c37511a5054e1db8152851b114c079428b8a5e099613d828a818b0e341ce80c4842f08ac116821680930994024428b85762ab2142c2b50015095e19982bb04ad09ce35486ed04e61b92141c36d1529098e1a38262818b0314116842700150256230891c801f003c04a853081cf1044073427f8252299a10bc2b70015071610b8895038a03044754217842e1b7c13f8873038a23ac0f9883b11e2053c477427f838a23ac13f821703da1b7a13fc0c11129085e0e280bf11d5071600a81c50dbe085c38c8894842f23bc47888f304fe20ec4bf858f0a86085c4c084c91546232c19d8486838b02f444a81c5130202f444a81e7017a225447688f10f3a10241fb816b11de23c4233845d0c6909fe141827f0ff10a0e05e82070dbd09fe13f80bd0dbd09fe24684a9042e0304475864f13020224264806511de07bc17384711196239c20b80e684e702dc548891082ab0d140aa426f834a294a134c9d701b2286212ec22b045a0acc005417b86ca05ea062c423001603120c9c193139504ae51d812b149d093e503825f1421047e12e824f1415001e08f8007154d097e0928127145109765208a03024e28720c9c241024e274a07fc19301fe275a12dc3ed06b909661a982590342068c4eb425993f60694510411f87120e2c257811e84ab04a44f3424f94ae28da120c9db13b204ac4e442338672138a0cac2db09d9055604b80aa81c70d5c1ac80e3051503fe5108195143103d61f2849e81e70d04421406f85fe01ba057c3c712fd00961358aaa8043090449b8021004a04f41de895101ae03fc49581a3128d00861208937015e251c010810101ad00864a68155128a24940798241126e02bc4a38029027a08cc06b8141154e0ef41be80f5129e24ac1d289511292250c2198021078609fc1ea40af836a0c9c18f80ae82ab28b4120893702aa090409b893684830904127423385f208ca127c95105f2119a120c1a5125508ce12a825904b625241ef894a84130ec41a8411b8236227a0fbc44905e907561db835083a30be41ae40758022005c03a41ad83ae065a0bdc333130d04561ba8325055e0d72029c05302f504461b1833904de2ad2064c45b0229014e005822b045a06b417382b3081e0e0c2f5838d076a179c2f485e108e2123455a833508b60d9c2c6858f153613bc2a18305093e120c1f883c90222032402941ad801605ec0d685dd037f0b7c32741ad82f6179400585e90bce2c042e085e1086a176a0bdc5e302f602fc025859a82f7178c06085d881f30d9c07c40b786d202da0a7c1bb06dd05361b081f6829306bc0a641138c82002a088c5f10015041e0b28161008103e619a863c81e30d9c14d40e7896226340a440d98332067451540b7857a) (ReplayFast.packedGroup 6 0x64008806383ce003400b806300eb002c1ba82e100e604dc03c807480330044342866906be1a040f3800b07320e34203867d015e03b416e863f054a0782008c00d0032005c00880bf03f216ea057c1e70b91027e1c2806280ef19c403b85b480fb110c21d825c80f307b4074407380160b84211825c80d32824507819d13950116198804480bb05ac130404b80e6083c020c041009601cc0f9805d0ece07b43bc80690f9101760fc804180e602fc03986a900821a5c02e869900d3053c0a8405d8d52010434b8475037601cc0a883d305a20b5c16d82c700b9010603980c100820574025c0690082012c03e8073021a12ac0f180bf0d2e1a644cb858d0b2613bc2a880790d3e08dc0aa869c80f32c2422c807306c215640a8404b80960104034c0c100e5012e03c804a80cb123422f835f0b1a13bc251404b809607cc061869d0392026c474404b8096152429a80af01c5012e03984a70096030c03980bf05b60b4416381ed00bb1a842cb869d0b321a9c11c869e8097037c061807301c611dc03487750ed602fc34c805d0ede027c168876d01622a5c2078065074e1644279804a813f01cc19880b902a1017623b807306620d7c16380b700ba01ca034c0e308ee037c039833106be2b241638073018602fc034878d0a461a82034c07306be0cc423b8ac905a202fc4cb858f0a86030c04f810700d2148c353410784e21e5204fc2710f4101a6039835f066211dc5648081017e265c2c884f304a2103c18382630096133c03486948097012c131809e81c7030c0398757017e148c34b40df80e60cc41af80df0ea60b6c05f836b0d2e152429a84ad0095037e0a8847700e60cc416d80b880bb012c02e40c380f2030c35480c300e60d7c19882d706d6037c34b80e181c6153206fc0c300e60d7c16b81eb00e61a6409086a8818701cc1af833105ae0dac2a4853503e607b4057875302421d8a057c97f02a101e605f8073804a038403c8073041a037c083820b0ebe01040578773036e0864284850d09ea150c3dd897504e205b4585807c80f30384061804080e7038402080c3015e055c0708089012e019410880730f521eec3df80af0ee6055c3af89970b2214bc07089bf137601e43c84157815e1dcc07080410f7e055c35282070f76037c55881c1020e0f1a0abc46d01c302bc3b980e10d4a04340f981f900fa1d7c3df89970b1a13bc078815081c302bc3b987bb02a213dc3af84ab00fa03c42be8535156207d43df40b3816608fa057c1e30082030c10080df020e08143df81fd0ebe01040db80af02a1030e05e86a481730d8c36b409f80d2133a03ec7b500fa027c3d880b902a2030c3dc848d08e20cec1428aae80fb027c3d8804100fa1c64351407d81861ee404f87b10f6a02e40a8848d004e071432d87b300fa06fc3d340c3813e00543d8409f841e027c05f81ed0d45027e3b8820f017e1a8c04b81f3009607e43ae87b9132e061c2c7859309f215440aa878f013e133c07080c2813f073404f415585ae2ba40a84147817a16c208dc15902ae085a077c16b05a9038e2a18270819b032c5728196818b02fc140409591ba025448540c3837206a205bc4170a6d02c63b7876d04a21daa056c3a10189003e17f800e81230d34071407986ae033202ec0bf0d31016e10285fa808b0d8c0ca855e8077268c4db8199135500964c08015031e016c3278079004a087c022837b018607bc173853300760554077805d078a15f42c285350a761a2c44d888f02f622c201dc53300760224032809100ba0f64251857d0b0a14d429d80ad016202dc463824d112502de345897f105902c6044820709b102b644f889b15622182048c8b3112222a412b889c80b7009410f81e5008201143278079068a0dec06181ef0a660b9c0b3815501de123402e84a30afa16142c185350a4e14ec2a1805b12fe02b401380910136208a056c89b016e229a048c02708e207140a3870c80b7016c3624079802a0a84056405d86ce0ac202dc0790d9205ec3614025802a02b402e821f008a00ec25f83450c9e07bc0c7833d0572112417380250236016c233817306d202c443e891511b2240c38880bd04f615f437c88c901220222058c17111c6241c23082310162095a0b8c0bd02e21b0436e81d3053d05c61a2808900ca07041f58171039606c412b863708ea21220d8c87100a220e20b9c46711ca245c484823104ae0aa4058c07f14bd016e10f84bf00ba0d1419e811b0c9e11041738449031e07bc022803b03ca119c058805b0f7224541fe816908ba299202dc0450076017425f821f03de063c32782e7068a0cf408d81e501620ae40b987c9120e118402d4173808a00ec02e84bf043e07bc0c7864f05ce0d1419e811b03ca02c415c845b017a05cc356805b0ddd05ce022864f05ce059e10084d9011102c649188e5122e059c48440ad843e1322035c3f707fa1b8a02ec4a9043e13240b984a9043e089c10a80b102e62a8c32782ed05ce12a40c78045007601ac11382bb043e112421e8243068a084c04d80ad03620172121c0590355089e022803b016205cc551864f05da0b9c254818f00d612340f2827280d71c1447088f9120a01ac48941738952087c2648045011200c4032864f016212a401d8aa305da0b9c113818f15a2081c121897f02e6164446a88ff05160712121c84f107e)) (q (ReplayFast.packedGroup 6 0x4fa027c04f023d00d601a807c809f013c0c94059844a10fc02c407d822a094a03cc1ad031a065a005c07900160612014c865017e1aea005c17902ee002c0ad81790052070c065407585ae13c2014c17702f201d403e8029015a00942658a2101a6002a056c17702f201d40e781fb00e50266539819d13fd020651f89df033a294203ec07502f2080c039400b804a01f4060815b001501f60ad828c806300c400d4009843602040f1804b017205040cb80090321004e1db81b30aaa071c05c40098026002412a4037806e025a003c00700f90206056809e80f700941bb84cb021d01a6034807b13c2066c4f5407b833209ba03bca0713be0694528406388a6052202aca1113da0694535405389be24fc0cd89688087010c4e88a230346286a021c04313fa06844fb4043833e069453b4041854e27b2017c041143200bc53a401d803a288c50a819d13a1007600e8a71033227f2017c1a513e900760cd81a513e1002e012868d017a1cba002c02504821b82000c21d000a015400080a9138a03f4021809500e600e4584819700a607740ef807701aa0d74057818904fa06ac0058129033e290a005c9a90102288a000c005004a0154075809501f603dc0818a2d0016018c00080391612014c03b801d12f60214511802f145501de4ee812913a9014e062805c8073119c079866b08a200aa00ec1a5033202540948053147a02140ef8a49015e00740bb8ad28003002c0818a2d00aa025400081290072267c0cc81a5136226cc01ec0bb08cd0076012802f012a01dc01e8145130a28bc5258295003a291a01cc039012a04a403d8984807302540948025099600e4015866b08ce01ec0294001820603ec04c80cf00020262067c025005e01ec4be4099804a25b404289a7005e26aa031c0730129015619083290131002e0ec80ce800b0254002821d01bd001604a817d00e602240be817706f203ac04a802507e201340058255000a08140118a2d03b6015414784cb0895014e4c181a512e5002e026805302fa05dc00a8095004a017c10281d703b2002c26c80150152018c07d84cb08ce0364094826881b328fc06c89de81bf01cc1008076807b039c05e803c81a3009440540cd88b22c2402e40a186820282065c025151d030e4f68a55033a29aa01bc123006d001e09180068173048c11a404b83ce012a016c123005902de0918aa88163048c577400582460012057c123034d02b609181528057048c0154039824600e2050c1231595027e0a1804a813b04f402540978266012a04ac139009501f6097804a80f3048c0bf40778246060203ac175009501ce09181e880db29844f181a51419002e0058ae280d7002c04e406580160a62031c00b0479006e005801a80c31bc4013890a80bb009404a4059843e016202dc1a3127501660f3814b0366050412c405792ba049449f405383ae15c201ec06b0079013e0d18a04807b1c0c1fc86e6806f015c027825a802b00dc01e8629006e00f400a839f071e014c2328b090c3618b402c86310416016c0a785ee80b301943454053806e00f42d180bf00290116030804a807b030400a4017812e09dc4df8480802b005c01e80150ce602f42d88205041618142fa80510cdd00f601b8621002b005400bc037007a06d401286210cee19cc2468045002e17d403081e903fa051a00bc5190b2a143c10c8061002d01163398649080219ba020c0d913e6275a01ec025006e032c06884cb01fd00de10d80d10199006602c804a802f05a4025401194b629140938a78801b0794025400b95fa0094005822d0022005c00680190c5e18ac30e861708b60534309803d025a058c265840f006d00f600880190c5e18ac30e845b001a185c1ce838d08c60e6420284cd0d22189a01bc00d002e0e741c68463001608a45408037150604441728552806f0b4400b40198182005a006c00d00e6014c030804b02c2002c00682e101da0a9401e400d87320e3403682a5002213341ce838d08c62a2c006838d00c2012c02e8a6b0302046c5288129154e28aa00bc011073a0e3423186710cea00dc00b80190cda1334020806115160fdc02540418022188c00c866d02de19c401b839d071a118c2668a6b073204ec20340198022005c33880370c46002c114806100e61da4025805302be00f200bc0110cc619c401b8623073a0e34231800b045208b403b864b002e02b40298165007a006402084cb025a044c31c81f70462297a020c00b04522a04143823115060b9431c403d80220e741c68463007a01f4535403d89961104089401980220e741c684631516299426584490225005e3258671006e19d4008839d071a118c1cc866d080a1334348401180220064338803703ce0e741c6846300160e641c980af002e101c07682dd0bad005e005822b002d006633a81e70082002c11583f707fa19b43258017870a01d2008c1e707320e3400b84070022010401e84c70032173c031401987320e34203839d08c603b415c801907ee19fc33d86650142129c2a584ef09b500f60f38399071a005c20380110082002c05780ed007a0ae416e804507ee19ec332810b0c1101161b180450cf6199430480a1094e124407a404580f2199c022860a80f30d8c19c836b0a9613bc2af80ef0bfd018e1ce838d08c600661528a8a802f079c005800d0456005c04f80628023) (ReplayFast.packedGroup 5 0x1601281c104321424285850d09ea13bc2a1816d000a212c40e829110a90016012847504e22a4c43c4003804a009c26584cd017a001c00f80290dfe1bf4001816900661ad40e080bd004a06f42b5833506760ff437886d5046e0012019c1ff00e5000e01280bd001a1af40228025017a1bf437f80510d6a007c370800300660182001c025017a1bf40e086e1121a160c2a183130b0a14ec2be88c906d212442d985af05ee0cd418480c7060a0324046808f062e11cc237822f07561b541a3841f0dd60a0c13c82bd04f602d4033829d00060f8404840298182009e01284cb06ee009c01480f3092a010c1058016808700942834029804a132c014820b0a0d00a601288bb11660d7c462853f09961334003882f037611d40c18507040a12ec0398058803f1164584801e804f0094265802903fe016c0398043017e009445c8027008a0012019c09b05f219ac3858341014615d40e580ab00660122021c0730d761b3c01286cb06720d8c38885850aa2289c02282d10d8900a602d8025099613340038029008601cc02784bb00b1010e2308015004a003424b80430d961b3c35981bb08ea0a6c11d83fd0d8a017c1668065137e01d2021c497001a0d9c23082f7004a0dc405f861f117220a40138335037611d42438093000a1d5414d80f90ada15bc166808f07f60fcc23d84ef114609241258071094500a61bb80250052003424b8043014202fc3644043814222b2014c0250052219436588b909ee20a2014c36300862c2422c806900ba091c01482d1104500a6012814f005101a643486cf016620b202ec36306720dac2a5854d09de150c2ac82331035016e01284cb06ee1334003820b040a12dc25d8073002e016402780431159013e012804f10ca22e441480f10afe09c202cc09f05720254226404f8232129c43480e11035010e4588863029e209a00bc01703a100de081800a803b02ec00f4007843e010c0068247000e119c10f8025068219ac266826d13220f5c46d4007800e087c0218037004a1334222809d003a021c03440438086039410f8007041201ec01c404381ca087c003819700da039410f802500e6132c266843f040a2c2400f81d9140900de10f805c800f0474021822503c601bc027800700b600da027c04300b20884112804b023a039402740438086075c039406d888e04140c2405d804a113a021c11d161201740368025099a1114227811d013a010c0438a0f13d6067c52c406d823a2c2401284cd088a113c0d781cf02020424036805d8a66030402e406d80fa01b4042898a80b7016c4b2893d033e24c202dc05b03420694497405b80b624a203ec0870106))) (q (q (ReplayFast.packedGroup 4 0x6944ce4007800600440038259007a03fa008c007004e000c04e81350282004404e8141026a02dc00781a3002a004c09a800313d9005604e8141026a02dc00781a3000627fa009c09d028204d405b800f0346009c001812713bd003e013800314a22a2c0938a6a800f099c003804b0446002c00482970006003c0098125010e2892009c00300aa2b6c020400f800e099c02582230016009c001802112a6004c03b400b804e000c12780290255001e00782670046005400180a7014a002c01f803d021e001c04580190035002e007803d0016029413380150006022c020801d00fe00ca005c00b0129006601c8018803b008c0268030801f099c0118003005e00dc01d80a7014a011c0e580530006003400c818d03160e4422a8457006a00744b58213001e0cb41ae82ad097900d600a8089006a01aa01dc00304ce036c017403784ce008c01b8003005e009c03b805500ae00a4092894100e6077c0e381888067000c01d4029804e000c127825f04fd009e04b802703b201ca013c1e3026202c41c48397022e037410d81f100f100964c7819912ed001e0018961127e066449940058132000e10f8027004a132c1bb80030416083410284b7002e0304066800502ca009406888090fc201443e94005804a0014429888112162474122871d0521) (ReplayFast.packedGroup 3 0x2b6c005821d0009000622c80050002012a002c005013a001404a80070006004c006808312f90036009800d002a003a009c00d0026003c00180630081005600980070006018c0418024801f001c00185ca8003000c05b80d7028200040074013800e02a2006c00d000a0272006c00508b2000c04a805501060042002c00500e500060008a8a800b0034001800508ce0be433580f3005a02ec228810f0055001600380a90006078c009801f004e294400681d7000600bc00280d6802700340f18007004e000c1bc81fd03ae076c00b80a908ce073c040802f000b03ec0a080030186003c09380048023001c001897d12ee)) (q (ReplayFast.packedGroup 1 0x35c0e680a880030004002800304b20044111808300a90006002804b000600040068223001600241db81d515b60a4c08788de801b0014025800301fe) (ReplayFast.packedGroup 0 0x280070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16386 : (runProg 6 (evenMask 217) (s16386,get4 s16386 0) p16386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16386 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z5573,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u95 Z1612 95),(R (R Z7292 u64 64) u74 74),(R u95 Z1612 95),(R u95 Z1612 95)⟩,Z2757,Z4528⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5744 u124 124),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1939,(R Z7832 u64 64),Z1939,Z1939⟩,Z3067,(R (R Z4724 u124 124) u126 126)⟩,⟨⟨Z1030,(R Z5841 u126 126),Z1030,Z1030⟩,Z2155,Z3591,(R Z5307 u124 124)⟩,⟨⟨(R Z1251 u72 72),Z6812,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R (R Z2484 u80 80) u110 110),Z3875,Z5467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u95 Z1660 95),(R Z7452 u64 64),(R u95 Z1660 95),(R u95 Z1660 95)⟩,Z2821,Z4570⟩,⟨⟨(R u107 Z557 107),Z5768,(R u107 Z557 107),(R u107 Z557 107)⟩,Z2020,(R (R Z3180 u30 30) u64 64),Z5215⟩,⟨⟨Z1094,(R Z5871 u126 126),Z1094,Z1094⟩,(R u107 Z2227 107),Z3671,(R Z5325 u126 126)⟩,⟨⟨(R u26 Z1322 26),(R Z7041 u74 74),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u113 Z2520 113),Z4212,(R Z5485 u124 124)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5686,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1779,Z7593,Z1779,Z1779⟩,Z2880,Z4620⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5784 u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z2055,Z3299,Z5267⟩,⟨⟨(R u70 Z1140 70),(R Z6348 u64 64),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u107 (R u76 Z2272 76) 107),Z3722,Z5422⟩,⟨⟨(R u26 Z1426 26),Z7167,(R u26 Z1426 26),(R u26 Z1426 26)⟩,Z2574,Z4280,(R Z5503 u124 124)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5709,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1862,Z7676,Z1862,Z1862⟩,(R u26 Z2965 26),Z4672⟩,⟨⟨Z941,(R (R Z5814 u124 124) u126 126),Z941,Z941⟩,Z2078,Z3464,Z5287⟩,⟨⟨(R u8 Z1204 8),(R Z6530 u64 64),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u45 Z2331 45),Z3810,Z5450⟩,⟨⟨(R u95 Z1503 95),(R Z7227 u74 74),(R u95 Z1503 95),(R u95 Z1503 95)⟩,(R u49 Z2682 49),Z4400,Z5537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5578 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u95 Z1616 95),Z7423,(R u95 Z1616 95),(R u95 Z1616 95)⟩,(R Z2784 u126 126),Z4540⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5755,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R Z1965 u6 6),(R Z7848 u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R Z3077 u64 64),Z5198⟩,⟨⟨Z1035,(R Z5852 u126 126),Z1035,Z1035⟩,Z2178,Z3614,(R Z5312 u126 126)⟩,⟨⟨(R u26 Z1258 26),Z6825,(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u113 Z2507 113),Z3880,(R Z5471 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5667,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7485 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2833,(R Z4578 u124 124)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R Z5772 u126 126),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,Z2029,Z3211,(R Z5219 u124 124)⟩,⟨⟨Z1102,(R Z6176 u74 74),Z1102,Z1102⟩,(R u107 Z2237 107),Z3680,Z5374⟩,⟨⟨(R Z1381 u31 31),Z7080,(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u49 Z2524 49),Z4224,Z5489⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5692,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u43 Z1789 43),Z7621,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2886,Z4630⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u8 Z2059 8),(R (R Z3312 u124 124) u126 126),Z5271⟩,⟨⟨Z1152,Z6422,Z1152,Z1152⟩,(R u45 Z2299 45),Z3758,Z5426⟩,⟨⟨(R u76 Z1445 76),(R Z7189 u74 74),(R u76 Z1445 76),(R u76 Z1445 76)⟩,Z2628,Z4330,(R Z5507 u124 124)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z5714 u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1870,Z7685,Z1870,Z1870⟩,(R (R Z2997 u90 90) u126 126),(R Z4688 u126 126)⟩,⟨⟨Z988,Z5819,Z988,Z988⟩,Z2086,Z3500,Z5291⟩,⟨⟨(R u8 Z1215 8),(R Z6710 u64 64),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u45 Z2337 45),Z3830,Z5454⟩,⟨⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(R Z7235 u74 74),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,(R u113 Z2719 113),(R Z4416 u126 126),Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5582 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u95 Z1620 95),(R Z7433 u64 64),(R u95 Z1620 95),(R u95 Z1620 95)⟩,Z2795,Z4554⟩,⟨⟨Z512,(R Z5759 u126 126),Z512,Z512⟩,(R u70 Z1976 70),(R u45 Z3115 45),(R Z5205 u124 124)⟩,⟨⟨Z1042,(R Z5858 u126 126),Z1042,Z1042⟩,(R u43 Z2212 43),Z3620,Z5317⟩,⟨⟨(R Z1305 u90 90),Z6842,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2512 113),Z3884,Z5476⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1742,Z7509,Z1742,Z1742⟩,Z2841,Z4586⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R Z5776 u124 124),(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,Z2038,(R Z3237 u31 31),Z5231⟩,⟨⟨(R u70 Z1127 70),(R Z6228 u74 74),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u43 Z2243 43),Z3686,Z5378⟩,⟨⟨(R u95 Z1391 95),Z7096,(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u113 Z2550 113),Z4234,Z5494⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5698,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u107 Z1827 107),(R Z7632 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2924 113),(R Z4644 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5798,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u8 Z2064 8),Z3320,(R Z5275 u126 126)⟩,⟨⟨Z1164,Z6442,Z1164,Z1164⟩,(R u45 Z2307 45),Z3762,Z5430⟩,⟨⟨Z1466,(R Z7196 u74 74),Z1466,Z1466⟩,Z2648,Z4344,Z5526⟩⟩,⟨⟨⟨Z344,Z5724,Z344,Z344⟩,⟨Z1882,Z7721,Z1882,Z1882⟩,(R u43 Z3005 43),(R Z4700 u124 124)⟩,⟨⟨Z1002,(R Z5826 u126 126),Z1002,Z1002⟩,(R Z2097 u72 72),Z3525,Z5298⟩,⟨⟨Z1228,Z6746,Z1228,Z1228⟩,(R u45 (R u43 Z2395 43) 45),Z3860,Z5458⟩,⟨⟨(R u95 Z1603 95),(R Z7242 u74 74),(R u95 Z1603 95),(R u95 Z1603 95)⟩,Z2734,Z4480,Z5546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5586 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z7443 u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,Z2816,Z4564⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5764,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,(R Z1990 u110 110),(R u109 Z3150 109),Z5211⟩,⟨⟨Z1089,(R Z5864 u126 126),Z1089,Z1089⟩,(R u43 Z2223 43),Z3653,Z5321⟩,⟨⟨(R u26 Z1315 26),Z6872,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u113 Z2516 113),Z4196,Z5480⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5679,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1769,Z7576,Z1769,Z1769⟩,(R Z2866 u64 64),Z4604⟩,⟨⟨(R Z750 u31 31),(R Z5780 u124 124),(R Z750 u31 31),(R Z750 u31 31)⟩,Z2049,(R u95 Z3244 95),Z5257⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z6302,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,(R u43 Z2248 43),Z3712,Z5408⟩,⟨⟨(R u26 Z1415 26),Z7152,(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u113 Z2555 113),(R Z4244 u124 124),Z5498⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5702 u124 124),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1853,Z7650,Z1853,Z1853⟩,Z2946,Z4656⟩,⟨⟨Z925,Z5806,Z925,Z925⟩,(R u8 Z2068 8),Z3399,(R Z5282 u124 124)⟩,⟨⟨Z1178,Z6482,Z1178,Z1178⟩,(R u45 Z2311 45),Z3774,Z5446⟩,⟨⟨(R u95 (R u94 Z1494 94) 95),(R Z7215 u74 74),(R u95 (R u94 Z1494 94) 95),(R u95 (R u94 Z1494 94) 95)⟩,(R Z2675 u124 124),Z4384,(R Z5530 u126 126)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z5738,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1890,(R Z7765 u64 64),Z1890,Z1890⟩,(R u107 Z3037 107),Z4708⟩,⟨⟨Z1023,(R (R Z5835 u124 124) u126 126),Z1023,Z1023⟩,(R u109 (R u107 Z2129 107) 109),Z3575,Z5302⟩,⟨⟨Z1236,Z6787,Z1236,Z1236⟩,(R u109 (R u107 Z2421 107) 109),Z3866,Z5463⟩,⟨⟨(R u95 Z1608 95),(R Z7255 u74 74),(R u95 Z1608 95),(R u95 Z1608 95)⟩,Z2750,Z4500,Z5560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5574 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u95 Z1613 95),Z7413,(R u95 Z1613 95),(R u95 Z1613 95)⟩,Z2772,Z4532⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5748 u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1943,(R Z7842 u64 64),Z1943,Z1943⟩,(R Z3073 u64 64),(R Z4728 u124 124)⟩,⟨⟨Z1032,Z5842,Z1032,Z1032⟩,Z2175,Z3593,(R Z5308 u126 126)⟩,⟨⟨(R Z1252 u72 72),Z6816,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2485 u80 80) u110 110),Z3876,Z5468⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5664,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u94 Z1662 94),Z7477,(R u94 Z1662 94),(R u94 Z1662 94)⟩,Z2823,Z4572⟩,⟨⟨(R u107 Z558 107),Z5769,(R u107 Z558 107),(R u107 Z558 107)⟩,Z2021,(R (R Z3181 u30 30) u64 64),Z5216⟩,⟨⟨Z1095,(R (R Z5872 u124 124) u126 126),Z1095,Z1095⟩,(R u107 Z2230 107),Z3672,Z5326⟩,⟨⟨(R u26 Z1323 26),(R (R Z7052 u64 64) u74 74),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u113 Z2521 113),Z4214,(R Z5486 u126 126)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5688,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1780,Z7595,Z1780,Z1780⟩,Z2882,Z4624⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5785,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u8 Z2056 8),Z3300,Z5268⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),Z6350,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,(R u107 Z2273 107),Z3733,Z5423⟩,⟨⟨(R u26 Z1428 26),Z7168,(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u49 Z2579 49),Z4288,(R Z5504 u126 126)⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),Z5711,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1863,Z7680,Z1863,Z1863⟩,(R (R Z2993 u124 124) u126 126),Z4676⟩,⟨⟨Z958,(R Z5815 u124 124),Z958,Z958⟩,Z2080,Z3465,Z5288⟩,⟨⟨(R u8 Z1207 8),(R Z6532 u64 64),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u45 Z2332 45),Z3826,(R Z5451 u124 124)⟩,⟨⟨(R u94 (R u78 Z1548 78) 94),(R Z7232 u74 74),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R u49 Z2688 49),Z4404,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5579 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u95 Z1617 95),Z7424,(R u95 Z1617 95),(R u95 Z1617 95)⟩,(R Z2785 u126 126),(R Z4544 u124 124)⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5756,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1967 u6 6),(R Z7851 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R Z3078 u64 64),Z5199⟩,⟨⟨Z1037,(R Z5854 u124 124),Z1037,Z1037⟩,(R Z2202 u110 110),Z3615,Z5313⟩,⟨⟨(R Z1301 u90 90),Z6827,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u113 Z2508 113),Z3881,Z5473⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5668,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7488 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2834,(R Z4580 u124 124)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z5773,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,Z2032,(R (R Z3234 u31 31) u64 64),(R Z5220 u126 126)⟩,⟨⟨Z1108,(R Z6182 u74 74),Z1108,Z1108⟩,(R u107 Z2239 107),Z3682,Z5375⟩,⟨⟨(R Z1382 u31 31),(R Z7081 u64 64),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2525 49),Z4228,Z5490⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5693,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u43 Z1801 43),(R Z7626 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2887,Z4632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5790,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2060,(R (R Z3313 u124 124) u126 126),Z5272⟩,⟨⟨Z1154,Z6426,Z1154,Z1154⟩,(R u45 Z2300 45),Z3759,Z5427⟩,⟨⟨(R u76 Z1447 76),(R Z7190 u74 74),(R u76 Z1447 76),(R u76 Z1447 76)⟩,Z2645,Z4332,(R Z5508 u126 126)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z5715 u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1876,(R Z7687 u64 64),Z1876,Z1876⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),Z4692⟩,⟨⟨Z989,Z5823,Z989,Z989⟩,Z2087,Z3506,Z5293⟩,⟨⟨(R u8 Z1217 8),(R Z6712 u64 64),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u45 (R u43 Z2383 43) 45),Z3831,Z5455⟩,⟨⟨(R u95 Z1599 95),(R Z7236 u74 74),(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u113 Z2720 113),Z4420,Z5542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u95 Z1621 95),Z7434,(R u95 Z1621 95),(R u95 Z1621 95)⟩,Z2796,Z4556⟩,⟨⟨(R u43 Z531 43),Z5760,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u70 Z1979 70),(R u45 Z3121 45),Z5207⟩,⟨⟨Z1044,(R (R Z5860 u124 124) u126 126),Z1044,Z1044⟩,(R u43 Z2213 43),Z3633,Z5318⟩,⟨⟨(R u26 Z1309 26),Z6869,(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u113 Z2513 113),Z3885,Z5477⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1754,Z7520,Z1754,Z1754⟩,Z2853,Z4588⟩,⟨⟨(R u45 Z634 45),(R Z5777 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2043,Z3238,Z5248⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (R Z6230 u64 64) u74 74),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,(R u43 Z2244 43),Z3707,(R Z5379 u124 124)⟩,⟨⟨(R u95 Z1397 95),Z7105,(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u113 Z2551 113),Z4235,Z5495⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5699 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1833,Z7641,Z1833,Z1833⟩,(R u113 Z2928 113),Z4646⟩,⟨⟨(R u26 Z894 26),Z5802,(R u26 Z894 26),(R u26 Z894 26)⟩,(R u8 Z2065 8),Z3325,Z5276⟩,⟨⟨(R Z1173 u31 31),(R Z6448 u64 64),(R Z1173 u31 31),(R Z1173 u31 31)⟩,(R u45 Z2308 45),Z3763,Z5443⟩,⟨⟨(R (R Z1489 u30 30) u31 31),(R Z7198 u74 74),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,Z2650,Z4352,Z5527⟩⟩,⟨⟨⟨Z346,Z5726,Z346,Z346⟩,⟨Z1884,(R Z7729 u64 64),Z1884,Z1884⟩,(R u43 Z3007 43),(R Z4702 u126 126)⟩,⟨⟨Z1008,Z5827,Z1008,Z1008⟩,(R Z2098 u72 72),Z3540,Z5299⟩,⟨⟨Z1229,(R Z6751 u74 74),Z1229,Z1229⟩,(R u109 (R u107 Z2409 107) 109),Z3861,Z5459⟩,⟨⟨(R u95 Z1604 95),(R Z7246 u74 74),(R u95 Z1604 95),(R u95 Z1604 95)⟩,Z2743,Z4488,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5653,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u95 (R u94 Z1652 94) 95),Z7447,(R u95 (R u94 Z1652 94) 95),(R u95 (R u94 Z1652 94) 95)⟩,Z2817,Z4566⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5765 u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,Z1996,(R u109 Z3151 109),Z5212⟩,⟨⟨Z1090,Z5865,Z1090,Z1090⟩,(R u43 Z2224 43),Z3654,Z5322⟩,⟨⟨(R u26 Z1316 26),Z6876,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2517 113),Z4200,Z5481⟩⟩,⟨⟨⟨Z141,Z5681,Z141,Z141⟩,⟨Z1772,(R Z7577 u64 64),Z1772,Z1772⟩,Z2870,Z4608⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5781 u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2050,(R u95 Z3246 95),Z5258⟩,⟨⟨(R u70 Z1137 70),Z6312,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u43 Z2250 43),Z3713,(R Z5410 u126 126)⟩,⟨⟨(R u26 Z1417 26),Z7161,(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u113 Z2556 113),(R Z4246 u126 126),(R Z5500 u124 124)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R Z5703 u126 126),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1856,(R Z7651 u64 64),Z1856,Z1856⟩,Z2958,Z4660⟩,⟨⟨(R Z930 u90 90),Z5807,(R Z930 u90 90),(R Z930 u90 90)⟩,(R u8 Z2069 8),Z3460,(R Z5283 u126 126)⟩,⟨⟨(R u95 Z1182 95),Z6486,(R u95 Z1182 95),(R u95 Z1182 95)⟩,(R u45 Z2312 45),Z3793,Z5447⟩,⟨⟨(R u95 (R u94 Z1496 94) 95),(R Z7223 u74 74),(R u95 (R u94 Z1496 94) 95),(R u95 (R u94 Z1496 94) 95)⟩,(R Z2678 u124 124),Z4388,Z5531⟩⟩,⟨⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5741 u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u45 Z1892 45),(R Z7768 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3042 107),(R Z4712 u124 124)⟩,⟨⟨Z1026,(R Z5836 u124 124),Z1026,Z1026⟩,(R u109 (R u107 Z2139 107) 109),Z3578,Z5303⟩,⟨⟨Z1240,Z6791,Z1240,Z1240⟩,Z2435,Z3868,Z5464⟩,⟨⟨(R u95 Z1609 95),(R (R Z7256 u64 64) u74 74),(R u95 Z1609 95),(R u95 Z1609 95)⟩,Z2752,Z4514,Z5561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5575 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u95 Z1614 95),Z7421,(R u95 Z1614 95),(R u95 Z1614 95)⟩,(R Z2781 u126 126),Z4534⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5753,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1949,Z7844,Z1949,Z1949⟩,(R Z3074 u64 64),(R Z4732 u126 126)⟩,⟨⟨Z1033,(R (R Z5850 u124 124) u126 126),Z1033,Z1033⟩,Z2176,Z3596,(R (R Z5310 u124 124) u126 126)⟩,⟨⟨(R Z1253 u72 72),(R Z6817 u64 64),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u49 Z2505 49),Z3878,Z5469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1664 94),(R Z7478 u64 64),(R u94 Z1664 94),(R u94 Z1664 94)⟩,Z2827,Z4574⟩,⟨⟨(R u76 Z599 76),Z5770,(R u76 Z599 76),(R u76 Z599 76)⟩,Z2025,(R (R Z3182 u30 30) u64 64),Z5217⟩,⟨⟨Z1096,Z5978,Z1096,Z1096⟩,(R u107 Z2232 107),Z3675,Z5363⟩,⟨⟨(R u26 Z1327 26),Z7070,(R u26 Z1327 26),(R u26 Z1327 26)⟩,Z2522,Z4216,Z5487⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5689,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1782,(R Z7596 u64 64),Z1782,Z1782⟩,Z2883,Z4626⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5786 u124 124) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2057,Z3310,Z5269⟩,⟨⟨Z1148,Z6402,Z1148,Z1148⟩,(R u107 (R u76 Z2275 76) 107),Z3735,Z5424⟩,⟨⟨Z1431,Z7170,Z1431,Z1431⟩,(R u113 Z2616 113),Z4296,Z5505⟩⟩,⟨⟨⟨Z300,Z5712,Z300,Z300⟩,⟨Z1867,Z7683,Z1867,Z1867⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4680⟩,⟨⟨Z959,(R Z5816 u126 126),Z959,Z959⟩,Z2081,Z3467,(R Z5289 u124 124)⟩,⟨⟨(R u8 Z1209 8),Z6564,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u45 Z2334 45),Z3828,(R Z5452 u126 126)⟩,⟨⟨(R u94 (R u78 Z1553 78) 94),(R Z7233 u74 74),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,(R u49 Z2694 49),Z4408,(R Z5539 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5580,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u95 Z1618 95),Z7428,(R u95 Z1618 95),(R u95 Z1618 95)⟩,(R Z2786 u126 126),(R Z4548 u126 126)⟩,⟨⟨(R u26 Z469 26),Z5757,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1969 u6 6),(R Z7852 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u45 Z3108 45),Z5203⟩,⟨⟨Z1038,(R Z5855 u126 126),Z1038,Z1038⟩,(R (R Z2203 u74 74) u110 110),Z3616,Z5315⟩,⟨⟨(R Z1302 u90 90),Z6833,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u113 Z2509 113),Z3882,Z5474⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5669 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7489,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2839,(R Z4582 u126 126)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z5774,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,Z2034,(R (R Z3235 u31 31) u64 64),Z5221⟩,⟨⟨(R u70 Z1124 70),(R Z6186 u74 74),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u107 Z2241 107),Z3683,Z5376⟩,⟨⟨(R Z1383 u31 31),Z7083,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2528 49),Z4232,(R Z5491 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5694,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u107 Z1815 107),Z7628,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2889,Z4636⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5792,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2061,(R (R Z3316 u124 124) u126 126),Z5273⟩,⟨⟨Z1155,Z6430,Z1155,Z1155⟩,(R u45 Z2301 45),Z3760,(R Z5428 u124 124)⟩,⟨⟨(R u76 Z1456 76),(R Z7191 u74 74),(R u76 Z1456 76),(R u76 Z1456 76)⟩,Z2646,Z4336,Z5521⟩⟩,⟨⟨⟨(R u8 Z310 8),Z5716,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1879,Z7695,Z1879,Z1879⟩,Z2999,Z4696⟩,⟨⟨Z990,Z5824,Z990,Z990⟩,Z2089,Z3517,(R Z5295 u124 124)⟩,⟨⟨(R u8 Z1220 8),Z6733,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u45 (R u43 Z2393 43) 45),Z3858,Z5456⟩,⟨⟨(R u95 Z1601 95),(R (R Z7237 u64 64) u74 74),(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R u113 Z2725 113),Z4472,Z5543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5584 u124 124) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u95 Z1622 95),Z7438,(R u95 Z1622 95),(R u95 Z1622 95)⟩,Z2797,Z4558⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5762,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,(R u70 Z1982 70),(R u109 Z3143 109),Z5208⟩,⟨⟨Z1064,(R Z5861 u124 124),Z1064,Z1064⟩,(R u43 Z2214 43),Z3639,Z5319⟩,⟨⟨(R u26 Z1310 26),Z6870,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u113 Z2514 113),Z3886,(R Z5478 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5676,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1755,(R Z7566 u64 64),Z1755,Z1755⟩,(R Z2864 u64 64),Z4592⟩,⟨⟨(R u45 Z638 45),Z5778,(R u45 Z638 45),(R u45 Z638 45)⟩,Z2044,Z3239,Z5253⟩,⟨⟨(R u94 Z1132 94),(R (R Z6232 u64 64) u74 74),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u43 Z2245 43),Z3708,(R Z5380 u126 126)⟩,⟨⟨Z1413,Z7116,Z1413,Z1413⟩,(R u113 Z2552 113),Z4236,(R Z5496 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5700 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1837,(R Z7642 u64 64),Z1837,Z1837⟩,(R u113 Z2934 113),Z4648⟩,⟨⟨Z906,(R Z5804 u124 124),Z906,Z906⟩,Z2066,Z3328,Z5280⟩,⟨⟨(R u95 Z1176 95),Z6474,(R u95 Z1176 95),(R u95 Z1176 95)⟩,(R u45 Z2309 45),Z3764,Z5444⟩,⟨⟨(R (R Z1490 u30 30) u31 31),(R Z7200 u74 74),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,Z2651,Z4356,Z5528⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5731,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1885,(R Z7732 u64 64),Z1885,Z1885⟩,(R u43 Z3009 43),(R Z4704 u126 126)⟩,⟨⟨Z1017,Z5831,Z1017,Z1017⟩,(R Z2101 u72 72),Z3572,(R Z5300 u124 124)⟩,⟨⟨Z1231,(R Z6758 u74 74),Z1231,Z1231⟩,(R u109 (R u107 Z2419 107) 109),Z3862,Z5460⟩,⟨⟨(R u95 Z1605 95),(R (R Z7247 u64 64) u74 74),(R u95 Z1605 95),(R u95 Z1605 95)⟩,Z2748,Z4494,(R Z5548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u95 (R u94 Z1653 94) 95),Z7449,(R u95 (R u94 Z1653 94) 95),(R u95 (R u94 Z1653 94) 95)⟩,Z2819,Z4568⟩,⟨⟨(R u107 Z551 107),(R Z5766 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,Z2017,(R Z3153 u126 126),Z5213⟩,⟨⟨Z1091,(R (R Z5866 u124 124) u126 126),Z1091,Z1091⟩,(R u43 Z2225 43),Z3656,Z5323⟩,⟨⟨(R u26 Z1317 26),(R Z6883 u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2518 113),Z4206,Z5482⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5683,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1775,Z7586,Z1775,Z1775⟩,Z2874,(R Z4612 u124 124)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5782,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R u8 Z2053 8),Z3258,Z5263⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),Z6344,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,(R u107 Z2269 107),Z3716,Z5419⟩,⟨⟨Z1420,Z7164,Z1420,Z1420⟩,(R u113 Z2557 113),(R Z4248 u126 126),(R Z5501 u126 126)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),Z5704,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1858,Z7667,Z1858,Z1858⟩,(R u26 Z2959 26),(R Z4664 u124 124)⟩,⟨⟨(R Z933 u90 90),(R Z5809 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2076,Z3462,Z5284⟩,⟨⟨Z1197,(R Z6490 u64 64),Z1197,Z1197⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3794,Z5448⟩,⟨⟨(R u94 Z1497 94),(R Z7225 u74 74),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R Z2679 u124 124),Z4392,Z5533⟩⟩,⟨⟨⟨(R u8 Z359 8),Z5742,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u109 Z1918 109),Z7825,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3044 107),(R Z4716 u126 126)⟩,⟨⟨Z1027,(R Z5837 u126 126),Z1027,Z1027⟩,(R u109 (R u107 Z2140 107) 109),Z3579,(R Z5304 u124 124)⟩,⟨⟨Z1245,(R Z6792 u64 64),Z1245,Z1245⟩,(R Z2456 u64 64),Z3873,Z5465⟩,⟨⟨(R u95 Z1610 95),(R Z7281 u74 74),(R u95 Z1610 95),(R u95 Z1610 95)⟩,Z2754,Z4516,(R Z5563 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5577,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u95 Z1615 95),(R Z7422 u64 64),(R u95 Z1615 95),(R u95 Z1615 95)⟩,(R Z2782 u126 126),Z4536⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5754,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1955,Z7846,Z1955,Z1955⟩,(R Z3075 u64 64),Z5193⟩,⟨⟨Z1034,(R Z5851 u124 124),Z1034,Z1034⟩,Z2177,Z3613,(R Z5311 u124 124)⟩,⟨⟨(R u26 Z1255 26),Z6823,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u113 Z2506 113),Z3879,(R Z5470 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7484,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2830,Z4576⟩,⟨⟨(R u76 Z611 76),(R Z5771 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,Z2026,(R (R Z3184 u30 30) u64 64),Z5218⟩,⟨⟨Z1099,Z6122,Z1099,Z1099⟩,(R u107 Z2234 107),Z3677,Z5373⟩,⟨⟨Z1360,Z7076,Z1360,Z1360⟩,(R u49 Z2523 49),Z4220,Z5488⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z5690 u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1784,(R Z7617 u64 64),Z1784,Z1784⟩,Z2884,Z4628⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5787 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u8 Z2058 8),(R (R Z3311 u124 124) u126 126),Z5270⟩,⟨⟨Z1149,Z6410,Z1149,Z1149⟩,(R u107 (R u76 Z2277 76) 107),Z3756,Z5425⟩,⟨⟨Z1444,(R Z7172 u64 64),Z1444,Z1444⟩,(R u113 Z2617 113),Z4300,(R (R Z5506 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u8 Z307 8),Z5713,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1869,(R Z7684 u64 64),Z1869,Z1869⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4684 u124 124)⟩,⟨⟨Z986,Z5817,Z986,Z986⟩,Z2083,Z3488,(R Z5290 u126 126)⟩,⟨⟨(R u8 Z1211 8),Z6682,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u45 Z2335 45),Z3829,Z5453⟩,⟨⟨(R u94 (R u78 Z1559 78) 94),(R Z7234 u74 74),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,(R u113 Z2718 113),(R Z4412 u124 124),(R Z5540 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5581 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u95 Z1619 95),Z7432,(R u95 Z1619 95),(R u95 Z1619 95)⟩,Z2787,Z4552⟩,⟨⟨(R u26 Z479 26),(R Z5758 u124 124),(R u26 Z479 26),(R u26 Z479 26)⟩,(R u70 Z1973 70),(R u45 Z3111 45),Z5204⟩,⟨⟨Z1041,(R Z5857 u124 124),Z1041,Z1041⟩,(R (R Z2204 u74 74) u110 110),Z3619,Z5316⟩,⟨⟨(R Z1304 u90 90),(R Z6838 u64 64),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2510 113),Z3883,Z5475⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5670 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1731,(R Z7500 u64 64),Z1731,Z1731⟩,Z2840,(R Z4584 u126 126)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5775,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,Z2035,(R (R Z3236 u31 31) u64 64),Z5225⟩,⟨⟨(R u94 Z1126 94),(R Z6196 u74 74),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2242,Z3684,Z5377⟩,⟨⟨(R u95 Z1387 95),Z7095,(R u95 Z1387 95),(R u95 Z1387 95)⟩,(R u49 Z2529 49),Z4233,Z5493⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5695 u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u107 Z1819 107),(R Z7629 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2921 113),(R Z4640 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5795,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u8 Z2062 8),Z3318,(R Z5274 u124 124)⟩,⟨⟨Z1161,Z6434,Z1161,Z1161⟩,(R u45 Z2306 45),Z3761,(R Z5429 u126 126)⟩,⟨⟨(R (R Z1461 u90 90) u124 124),(R Z7192 u74 74),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,Z2647,Z4340,Z5522⟩⟩,⟨⟨⟨Z341,(R Z5723 u126 126),Z341,Z341⟩,⟨Z1880,(R Z7696 u64 64),Z1880,Z1880⟩,(R u43 Z3002 43),(R Z4698 u124 124)⟩,⟨⟨Z999,(R Z5825 u124 124),Z999,Z999⟩,Z2092,Z3519,Z5297⟩,⟨⟨(R u8 Z1221 8),Z6742,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u45 (R u43 Z2394 43) 45),Z3859,Z5457⟩,⟨⟨(R u95 Z1602 95),(R Z7238 u74 74),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u113 Z2726 113),Z4474,Z5545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5585 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1625,Z7442,Z1625,Z1625⟩,Z2807,Z4560⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5763,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,(R u70 Z1985 70),(R u109 Z3147 109),Z5210⟩,⟨⟨Z1065,(R Z5862 u126 126),Z1065,Z1065⟩,(R u43 Z2222 43),Z3652,Z5320⟩,⟨⟨(R u26 Z1311 26),Z6871,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u113 Z2515 113),Z4194,(R Z5479 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5677 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1768,Z7568,Z1768,Z1768⟩,(R Z2865 u64 64),Z4596⟩,⟨⟨Z724,Z5779,Z724,Z724⟩,Z2048,(R u95 Z3241 95),Z5254⟩,⟨⟨(R u70 Z1133 70),Z6298,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u43 Z2247 43),Z3710,Z5396⟩,⟨⟨(R u26 Z1414 26),(R Z7127 u64 64),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2553 113),Z4240,(R Z5497 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5701,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1841,Z7648,Z1841,Z1841⟩,(R u113 Z2937 113),Z4652⟩,⟨⟨Z922,(R Z5805 u126 126),Z922,Z922⟩,(R u8 Z2067 8),Z3337,Z5281⟩,⟨⟨Z1177,Z6478,Z1177,Z1177⟩,(R u45 Z2310 45),Z3773,Z5445⟩,⟨⟨(R u95 (R u94 Z1493 94) 95),(R (R Z7201 u64 64) u74 74),(R u95 (R u94 Z1493 94) 95),(R u95 (R u94 Z1493 94) 95)⟩,Z2673,(R Z4360 u124 124),(R Z5529 u124 124)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z5736 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1888,Z7757,Z1888,Z1888⟩,(R u43 Z3018 43),Z4706⟩,⟨⟨Z1020,Z5834,Z1020,Z1020⟩,(R u45 (R u43 Z2103 43) 45),Z3574,(R Z5301 u126 126)⟩,⟨⟨Z1234,(R (R Z6763 u64 64) u74 74),Z1234,Z1234⟩,(R u109 (R u107 Z2420 107) 109),Z3863,(R Z5462 u126 126)⟩,⟨⟨(R u95 Z1606 95),(R Z7251 u74 74),(R u95 Z1606 95),(R u95 Z1606 95)⟩,Z2749,Z4496,(R Z5549 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5659,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u95 (R u94 Z1655 94) 95),Z7451,(R u95 (R u94 Z1655 94) 95),(R u95 (R u94 Z1655 94) 95)⟩,Z2820,Z4569⟩,⟨⟨(R u107 Z556 107),Z5767,(R u107 Z556 107),(R u107 Z556 107)⟩,Z2018,(R Z3179 u64 64),Z5214⟩,⟨⟨Z1093,(R (R Z5869 u124 124) u126 126),Z1093,Z1093⟩,(R u107 Z2226 107),Z3658,(R Z5324 u124 124)⟩,⟨⟨(R u26 Z1321 26),(R Z7040 u74 74),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u113 Z2519 113),Z4208,Z5484⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5684 u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1778,(R Z7587 u64 64),Z1778,Z1778⟩,Z2877,(R Z4616 u126 126)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5783 u124 124),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z2054,Z3298,Z5264⟩,⟨⟨(R u94 Z1139 94),(R Z6346 u64 64),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u107 Z2270 107),Z3719,Z5420⟩,⟨⟨Z1422,Z7165,Z1422,Z1422⟩,(R u113 Z2558 113),Z4252,Z5502⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),Z5708,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1859,Z7671,Z1859,Z1859⟩,(R u26 Z2962 26),(R Z4668 u126 126)⟩,⟨⟨(R Z934 u90 90),(R Z5812 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,Z2077,Z3463,Z5286⟩,⟨⟨Z1203,Z6526,Z1203,Z1203⟩,(R u45 Z2330 45),Z3800,Z5449⟩,⟨⟨(R u94 Z1499 94),(R (R Z7226 u64 64) u74 74),(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R Z2680 u124 124),Z4396,Z5536⟩⟩,⟨⟨⟨(R u16 (R u8 Z361 8) 16),Z5743,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u109 Z1930 109),Z7828,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z3047 u124 124),Z4720⟩,⟨⟨Z1029,(R Z5840 u124 124),Z1029,Z1029⟩,(R u109 (R u107 Z2141 107) 109),Z3589,(R Z5305 u126 126)⟩,⟨⟨(R Z1248 u72 72),Z6800,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R (R Z2483 u80 80) u110 110),Z3874,Z5466⟩,⟨⟨(R u95 Z1611 95),(R (R Z7289 u64 64) u74 74),(R u95 Z1611 95),(R u95 Z1611 95)⟩,Z2756,Z4520,Z5572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16386 ok16386)
