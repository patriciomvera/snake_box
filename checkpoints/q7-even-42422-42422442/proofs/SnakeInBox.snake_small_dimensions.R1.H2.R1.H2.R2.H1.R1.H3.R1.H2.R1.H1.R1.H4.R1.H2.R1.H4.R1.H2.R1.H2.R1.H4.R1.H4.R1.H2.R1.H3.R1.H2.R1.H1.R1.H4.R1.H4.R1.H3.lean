import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s30469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 855777394937020458) (lf 57349)) (node (lf 123705863954577) (lf 1144016570873266234) (lf 123705863954577) (lf 123705863954577)) (node (lf 138001394393259) (lf 8265042157312772997160) (lf 138001394393259) (lf 138001394393259)) (node (lf 614427) (lf 1071972722408276028) (lf 614427) (lf 614427))) (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 9371702673355143708688) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356228145) (lf 7822284280641524072506) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547813) (lf 882793497290637324) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 846771849111306380) (lf 7600923333064909127704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 1004380791624548364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1958123) (lf 7674701299961603538964) (lf 1958123) (lf 1958123))) (node (node (lf 2080579607) (lf 116559171977244) (lf 2080579607) (lf 2080579607)) (node (lf 12550824083) (lf 1144037459110920220) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1004406082002976804) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 104464342941758) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1204359) (lf 3440925) (lf 936846584397103154) (lf 1204359)) (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 9371765739143089799212) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 6936606350433440595976) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957384) (lf 7822284257551779889168) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115489988768) (lf 8265042170506912530496) (lf 106115489988768) (lf 106115489988768)) (node (lf 15503777959) (lf 765688909715030028) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035244958226898321416) (lf 3506553) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16040583339) (lf 774706000279355420) (lf 16040583339) (lf 16040583339)) (node (lf 13960298636) (lf 1004399483456716814) (lf 13960298636) (lf 13960298636)) (node (lf 15973613744) (lf 792724804620124198) (lf 15973613744) (lf 15973613744))) (node (node (lf 31337759301641) (lf 1008895937332641822) (lf 31337759301641) (lf 31337759301641)) (node (lf 134153036398740) (lf 6863008537417445982238) (lf 134153036398740) (lf 134153036398740)) (node (lf 729111) (lf 1004407181648838694) (lf 729111) (lf 729111)) (node (lf 2056379) (lf 765702100364902436) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 1144037459110920227) (lf 15369347237) (lf 15369347237)) (node (lf 69823350956063) (lf 9371846803936382615596) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 1098966279136378888) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3359063) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 1116976278524887064) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 9371900862525073948744) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 87970460139534) (lf 15638241449) (lf 15638241449))) (node (node (lf 114909770817677) (lf 819744752043212816) (lf 114909770817677) (lf 114909770817677)) (node (lf 11215908654132547092496) (lf 864785690750451740) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8191291231262545068174) (lf 950362885400789012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675405039932047444) (lf 93469226663978) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 972865490711117960) (lf 819749701120606252) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220161174) (lf 9371846796239801221150) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826967) (lf 1071972721200316458) (lf 1826967) (lf 1826967)) (node (lf 8523817057) (lf 7231970443788607258660) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 837748699420655632) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117023) (lf 7822284278442500816950) (lf 140200686117023) (lf 140200686117023)) (node (lf 8929278100447367282850) (lf 8781496930589865377800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3228003) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 1004392885984198664) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 792721505279934484) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 900825483422728220) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448465) (lf 122608164274236) (lf 14027448465) (lf 14027448465)) (node (lf 16712130803) (lf 1044932980823097394) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164998020038557708) (lf 954863187500105782) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11511308769138242289688) (lf 8264916056523206393896) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101272277) (lf 116011093688376) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 8560136018197622521894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3227925) (lf 936845484885475376) (lf 90119)) (node (lf 123708011454617) (lf 927848738507571264) (lf 123708011454617) (lf 123708011454617)) (node (lf 9224227824150620029082) (lf 8265096200508301541416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 116011228299326) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209030) (lf 3350935) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 8264916043329066860560) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362575929) (lf 9150485882748046737466) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 1098966279404814348) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 3178869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879669903) (lf 9371810764144247308312) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 1004396184787566604) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 792723705108496420) (lf 17114718415) (lf 17114718415))) (node (node (lf 3691241495) (lf 136352529055772) (lf 3691241495) (lf 3691241495)) (node (lf 16443220147) (lf 6862945487022662680606) (lf 16443220147) (lf 16443220147)) (node (lf 102762974726248130400632900) (lf 1044957720103157796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 1098986071956291652) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597579) (lf 3408159) (lf 103361341259832) (lf 1597579)) (node (lf 1351717) (lf 1117005968225271886) (lf 1351717) (lf 1351717)) (node (lf 1548475) (lf 8264979109117012951084) (lf 1548475) (lf 1548475)) (node (lf 1827023) (lf 7674485120582419595272) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736881380184383522) (lf 9371846788543219826704) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004680) (lf 792710507479302156) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040386703) (lf 1116979577059786780) (lf 16040386703) (lf 16040386703)) (node (lf 44535523139599) (lf 950363984509779982) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679219) (lf 882796797167697958) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 1116979577060089886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772796951) (lf 9371765731446508404766) (lf 31339772796951) (lf 31339772796951)) (node (lf 974871) (lf 950356289807319082) (lf 974871) (lf 974871)) (node (lf 16779215036) (lf 765702103854563364) (lf 16779215036) (lf 16779215036)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192706764834) (lf 1144050655733727352) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 69823216672799) (lf 8265096202707324796972) (lf 69823216672799) (lf 69823216672799)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 7084261376612771282968) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 8265096221399022469198) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 6936714440123032567822) (lf 15638012073) (lf 15638012073))) (node (node (lf 114910844559497) (lf 954852740864573456) (lf 114910844559497) (lf 114910844559497)) (node (lf 1369129474381381648) (lf 1008900880973791260) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1712209) (lf 1044951121959649300) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 96767761121328) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959676955) (lf 900814494413422636) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558553) (lf 8265096195010743402526) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 950362887279837232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 211114689232960) (lf 8781496945983028166692) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 1116971880478375952) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819325087) (lf 9371846809433940754486) (lf 12819325087) (lf 12819325087)) (node (lf 7047258181) (lf 936823496532164616) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 3260777) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 7822194189957278826520) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135164195684672269221896) (lf 74772361183240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1639370194860933164) (lf 882793497827508244) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 1116998268757737500) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 127557510103144) (lf 15101206673) (lf 15101206673)) (node (lf 17114783987) (lf 107762877497400) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399822) (lf 1116992771199623222) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 67624193466427) (lf 7084369471799921393704) (lf 67624193466427) (lf 67624193466427)) (node (lf 15101272265) (lf 127557509644344) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 792726996664057898) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3375385) (lf 7231970450385677025328) (lf 548883)) (node (lf 1008911880453079192) (lf 1116998268757737507) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1548349) (lf 9371954888128416448552) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1044951125180874820) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 8264961079325340647440) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421857) (lf 8265096210403906191418) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040927463) (lf 6936714439023520940044) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 3309941) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040468647) (lf 9371873814539030609944) (lf 16040468647) (lf 16040468647)) (node (lf 1925323) (lf 1004406080392364044) (lf 1925323) (lf 1925323)) (node (lf 17114718415) (lf 855774099891798052) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282175639) (lf 878296495940796446) (lf 12282175639) (lf 12282175639)) (node (lf 12684927125) (lf 9371702681051725103134) (lf 12684927125) (lf 12684927125)) (node (lf 134704470204565) (lf 950352991003951142) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708339416) (lf 1099005863165591656) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 872488965) (lf 3522847) (lf 855787290541670460) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 1008922875703066708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 7600923344060025405484) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 747685508200841224) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 9150593946049359642640) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115941660810297348) (lf 9150539929242110165056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757367775272) (lf 8560136003903971360780) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 88520417992841) (lf 3539327) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071953479747289230) (lf 864783491727163420) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 61028197556239) (lf 1071972719321268238) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 792727003643379754) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 774711505823563816) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680295) (lf 9371783745845017919518) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 122606955462698) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 12282306727) (lf 6346364587667236257808) (lf 12282306727) (lf 12282306727)) (node (lf 12953575611) (lf 9371954890327439704108) (lf 12953575611) (lf 12953575611)) (node (lf 1892581) (lf 7674638242969750470664) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 6346436649659320827928) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 9371954909019137376334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 846754799298215950) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638247921714299016) (lf 1116999919636250640) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686289) (lf 864791188308672540) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 116009483894820) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 936845490254381104) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 1008900885470511148) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 9371954882630858309662) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 122607358541872) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 792724797640802342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 8264852992934283558928) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 8265096208204882935862) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 720657313635139596) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593089371192508422) (lf 3195245) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915728511141) (lf 7084369463003828371480) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 950363984107126792) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 1098966279941685268) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 1144021517937393688) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 1144024264971190300) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 950350791846445092) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 855787294031331388) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191075032088930599054) (lf 878307492936286266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576115755) (lf 9371765736944066543656) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 134154579509304) (lf 14564270233) (lf 14564270233)) (node (lf 3195149) (lf 846770192461004842) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 8781496952580097933360) (lf 1204357)) (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 35738221912093) (lf 7379517379178834346028) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321749) (lf 134154579509356) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325701) (lf 3195205) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 8264979093723850162192) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115624304816) (lf 9371954898024021098554) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577847527) (lf 6494019602851450667020) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175837705) (lf 3408249) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819194023) (lf 9150593950447406153752) (lf 12819194023) (lf 12819194023)) (node (lf 13624713357) (lf 950349690858405902) (lf 13624713357) (lf 13624713357)) (node (lf 15638077617) (lf 90170691780644) (lf 15638077617) (lf 15638077617))) (node (node (lf 12282159239) (lf 864780749256523806) (lf 12282159239) (lf 12282159239)) (node (lf 103366039732372) (lf 7379472335485979164702) (lf 103366039732372) (lf 103366039732372)) (node (lf 9002984002601856041108) (lf 122606687027238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833403) (lf 747687701855387684) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 936852083834486844) (lf 1409392645)) (node (lf 125905692598437) (lf 1144030864524427348) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 9371810775139363586092) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709957996704) (lf 87970057486344) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2885804043) (lf 3375445) (lf 2885804043) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 774702701744455704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495621) (lf 9372062987713613070400) (lf 13490495621) (lf 13490495621)) (node (lf 15638257833) (lf 738678309348737038) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520417976457) (lf 756694357259911184) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416605737) (lf 1116985074618007580) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929432590) (lf 950350790772703252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039932162148) (lf 855777398426681386) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 720660063086346376) (lf 1008898686447255592) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123407757334) (lf 9150449838557864919070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 950367284923760682) (lf 2023635) (lf 2023635)) (node (lf 1148555360443547838) (lf 936838887815708708) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 9371630615761105649680) (lf 15503646887) (lf 15503646887)) (node (lf 106115691372703) (lf 9150422830154240180278) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 7010609499510527197192) (lf 1892547) (lf 1892547))) (node (node (lf 9887652997286160605188) (lf 3490145) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59927477755949) (lf 7822176175558769311768) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 9372062998708729348180) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 8781496933888400261134) (lf 7181262891) (lf 7181262891))) (node (node (lf 1204243) (lf 774708756306296856) (lf 1204243) (lf 1204243)) (node (lf 1450153) (lf 864793387331960860) (lf 1450153) (lf 1450153)) (node (lf 14027448465) (lf 122606956314666) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 97867272749106) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020865789331144716) (lf 1144008874291871788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524279021593) (lf 7084324435803647606824) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 950373882530496562) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 846767993437749286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3391803) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 6715371526736136437776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 792721504743063564) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956871) (lf 3342701) (lf 9731956871) (lf 9731956871)) (node (lf 6936768500368374268044) (lf 7084387477402337886232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 950373879711924232) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740300103758) (lf 6936768486617095995412) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 14295408773) (lf 105564055535644) (lf 14295408773) (lf 14295408773)) (node (lf 11289920815357025861650) (lf 1008922871206674460) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 1004399484933111844) (lf 1745107) (lf 1745107)) (node (lf 66528440295481) (lf 103364831313980) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88521357598865) (lf 954870335869190202) (lf 88521357598865) (lf 88521357598865)) (node (lf 94905178124557991190806554) (lf 7600923341861002149928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 103361341448252) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 7674692304856976687146) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 936842188229836842) (lf 90117)) (node (lf 123708011454623) (lf 1144021520219095098) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911276715) (lf 9150485872852442087464) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 1071979319478042684) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760533807327459983364) (lf 3211583) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 6715389541134645952528) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592313) (lf 8265006138411358617658) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 936836692819181580) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3309935) (lf 113810124955787) (lf 113810124955787)) (node (lf 846773498580074636) (lf 7822284261949826400280) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8560262138234951729288) (lf 122606285062156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718439) (lf 9002947938064399990804) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691192343) (lf 123156241842204) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 1144050653250650140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 950363985986175012) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 1098982773421408318) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597575) (lf 3473693) (lf 855787287454646328) (lf 1597575)) (node (lf 1368227) (lf 1144024267454660680) (lf 1368227) (lf 1368227)) (node (lf 106115557187757) (lf 7084387488397454164012) (lf 106115557187757) (lf 106115557187757)) (node (lf 1040479) (lf 7674476113383164837896) (lf 1040479) (lf 1040479))) (node (node (lf 110512261243017) (lf 3375433) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915941000) (lf 8265006115321614434320) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 565315) (lf 9150485886046581620800) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 792710503989641228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16040419471) (lf 864777994168942620) (lf 16040419471) (lf 16040419471)) (node (lf 13557596300) (lf 116008006647822) (lf 13557596300) (lf 13557596300)) (node (lf 130857454665904) (lf 801732003874881574) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 1044951123167608870) (lf 680007) (lf 680007)) (node (lf 17114816699) (lf 6936741473815424745508) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1144037461594194016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 8265069181109560524844) (lf 34638576148511) (lf 34638576148511)) (node (lf 827459) (lf 6936714436824497684488) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416811) (lf 1143997876691763224) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 9150593976835685220424) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 846764700405825550) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114910844559501) (lf 878301992559493136) (lf 114910844559501) (lf 114910844559501)) (node (lf 1369129474381414440) (lf 900814488306286620) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8781650092566125297806) (lf 950363984912433172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114419) (lf 1071950180540858410) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269787) (lf 878301994438541356) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 8265069173412979130398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 1071979318270083114) (lf 2023623) (lf 2023623)) (node (lf 8523817025) (lf 7674692301558441803812) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 864770297587531792) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325111) (lf 8265006136212335362102) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 7674701293364533772296) (lf 1876069) (lf 1876069))) (node (node (lf 9731940485) (lf 3178857) (lf 9731940485) (lf 9731940485)) (node (lf 59927477723149) (lf 6862963498122637312024) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259970569) (lf 950352988990685192) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764498567338) (lf 801728704534691860) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1220629) (lf 927848735823216664) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 927847081589604380) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712329) (lf 122608298491966) (lf 1712329) (lf 1712329)) (node (lf 17114800375) (lf 1098976176351641650) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 954870335600754742) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9150359772062875484200) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 122608163455032) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 846767996659007526) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 1044931877552980016) (lf 155655)) (node (lf 123708011454609) (lf 954868685058244672) (lf 123708011454609) (lf 123708011454609)) (node (lf 9224227824150619963546) (lf 9150539916047970631720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 122608298065982) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209028) (lf 3375425) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 9150359758868735950864) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575921) (lf 9371846811632964010042) (lf 4362575921) (lf 4362575921)) (node (lf 7449927751) (lf 6272631652368769122316) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3195253) (lf 1187857) (lf 1187857)) (node (lf 16040468651) (lf 9150485864056349065240) (lf 16040468651) (lf 16040468651)) (node (lf 7181295691) (lf 1004399483322499084) (lf 7181295691) (lf 7181295691)) (node (lf 2089199) (lf 801730904363253796) (lf 2089199) (lf 2089199))) (node (node (lf 10268893331) (lf 139648916504604) (lf 10268893331) (lf 10268893331)) (node (lf 12013838485) (lf 7084306415907579953182) (lf 12013838485) (lf 12013838485)) (node (lf 102762089264516544363790356) (lf 116009483468836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708437736) (lf 1044949473497514064) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1071960072789655608) (lf 1597587)) (node (lf 24741763391493) (lf 1117005970372755534) (lf 24741763391493) (lf 24741763391493)) (node (lf 12685107373) (lf 9150422824656682041388) (lf 12685107373) (lf 12685107373)) (node (lf 2089183) (lf 720657313366704136) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793297612932) (lf 3539273) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736873683535806474) (lf 8265096187314162008080) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 846753699786588172) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583311) (lf 1144001175226662940) (lf 16040583311) (lf 16040583311)) (node (lf 44535523106831) (lf 1004407180038225934) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 936839992696242214) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252196339615170568) (lf 1116999920575774750) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 65424767508531) (lf 7084387480700872769566) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038938879508502) (lf 1004399485335765034) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2048188) (lf 792723698129174564) (lf 2048188) (lf 2048188)))) (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 1144050657881211000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11732696719620923932726) (lf 9150539918246993887276) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 876611) (lf 6936741458422261956616) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 8264852997332330070040) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 9150539936938691559502) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 6936723447322287325198) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844690577) (lf 954870333050617872) (lf 114910844690577) (lf 114910844690577)) (node (lf 11215908654132547092496) (lf 1116987273641295900) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 116008409726996) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 846773497706807344) (lf 2040053) (lf 2040053))) (node (node (lf 10671579283) (lf 900827139401121836) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023607) (lf 9150539910550412492830) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 1004406082808283184) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 855774096402137124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 1143993478645252112) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114325179) (lf 8265069186607118663734) (lf 17114325179) (lf 17114325179)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 8264916047727113371672) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877768) (lf 74773166489608) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 200118431989804) (lf 936836693356052500) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 46731190509573) (lf 1116982327987077144) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460905) (lf 1144019866924613660) (lf 12953460905) (lf 12953460905)) (node (lf 1712273) (lf 127558315409512) (lf 1712273) (lf 1712273)) (node (lf 16577880247) (lf 114359947362360) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777367054) (lf 1116999922186387510) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064487979) (lf 7822239234749645635624) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711950553) (lf 127558314950712) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 6936768498711723900970) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 7674692308155511570480) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 1116998271643877440) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738222026797) (lf 9372062974519473537064) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 127557509677160) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3506497) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121808009) (lf 9150404794865009737744) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691323553) (lf 9150539925943575281722) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577798375) (lf 7010501415318493364236) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854089) (lf 3342709) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819243151) (lf 8265096191712208519192) (lf 12819243151) (lf 12819243151)) (node (lf 1663115) (lf 1004407179904008204) (lf 1663115) (lf 1663115)) (node (lf 16040927441) (lf 882795697656070180) (lf 16040927441) (lf 16040927441))) (node (node (lf 10671546515) (lf 819744752982736926) (lf 10671546515) (lf 10671546515)) (node (lf 16443220133) (lf 6715389548831227346974) (lf 16443220133) (lf 16443220133)) (node (lf 1098997070630109380) (lf 1004399485067329574) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905574121688) (lf 134151156957292) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 8781505966376422457404) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 1008922877850550356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1548461) (lf 7822284272944942678060) (lf 1548461) (lf 1548461)) (node (lf 123709622460577) (lf 765699906710355976) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 9371954874934276915216) (lf 11611234443) (lf 11611234443)) (node (lf 11953940565910645915652) (lf 9371900858127027437632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757233557544) (lf 846753703007846412) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 97316511015049) (lf 3211649) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071961176731369614) (lf 900812289282998300) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465414) (lf 1071979316391034894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 801734202898137130) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520954929289) (lf 878296496611885096) (lf 88520954929289) (lf 88520954929289)) (node (lf 65425170161703) (lf 7379562407478526738462) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023641) (lf 950362886877184042) (lf 2023641) (lf 2023641)) (node (lf 8523735103) (lf 792723701618835492) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 7084234350616960499728) (lf 11342766215) (lf 11342766215)) (node (lf 106115691405471) (lf 9372062976718496792620) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 6715371531134182948888) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9372062995410194464846) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 7231970431693979353102) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638256168252850316) (lf 1144021517400522768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450157) (lf 1008906378532012060) (lf 1450157) (lf 1450157)) (node (lf 14027448521) (lf 122606553661476) (lf 14027448521) (lf 14027448521)) (node (lf 2007269) (lf 1044931881311469616) (lf 2007269) (lf 2007269))) (node (node (lf 12550627467) (lf 1008913530458210348) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 9372062969021915398174) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 116010422566962) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 6936768496512700645414) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 9150296708473952649232) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551833759) (lf 9150539923744552026166) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 738678309214519308) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390243469) (lf 8264961083723387158552) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1004407179635572744) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 6936714443421567451156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295408787) (lf 89620801110044) (lf 14295408787) (lf 14295408787)) (node (lf 11289668611578869858322) (lf 1008919572671741980) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101206673) (lf 1004393987374891044) (lf 15101206673) (lf 15101206673)) (node (lf 9372063017957968363702) (lf 882808891795603516) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140627843104918) (lf 900827140340645946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 32439015923739) (lf 7084387486198430908456) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 950363987596787772) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 93465736577066) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 9002857881465015205936) (lf 1335429)) (node (lf 319523) (lf 1144021520621748288) (lf 319523) (lf 319523)) (node (lf 11658630518499585654812) (lf 7822239236948668891180) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6510321693) (lf 134155384815724) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3227973) (lf 110511187370117) (lf 110511187370117)) (node (lf 792726454291169416) (lf 9150422809263519252496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115624304800) (lf 9372062984415078187066) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911047) (lf 765688906225369100) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 11476983951) (lf 9371954879332323426328) (lf 11476983951) (lf 11476983951)) (node (lf 14027366541) (lf 1004392886386851854) (lf 14027366541) (lf 14027366541)) (node (lf 15973810384) (lf 1071946882005975076) (lf 15973810384) (lf 15973810384))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 134153036513444) (lf 8264916051025648255006) (lf 134153036513444) (lf 134153036513444)) (node (lf 1098995421161226388) (lf 950362886608748582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 6936723459416915230756) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1044938474891575356) (lf 2483134469)) (node (lf 11342749829) (lf 1144030866671910996) (lf 11342749829) (lf 11342749829)) (node (lf 69823350956091) (lf 7600959372857044434988) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976446263456) (lf 846764700003172360) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5033287691) (lf 3391829) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 837753097467166744) (lf 1417261) (lf 1417261)) (node (lf 15369674949) (lf 9371873840927309676616) (lf 15369674949) (lf 15369674949)) (node (lf 136904835915945) (lf 747685508603494414) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97316510998665) (lf 878294295977984016) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941055115281) (lf 1144006672784883740) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405666967695) (lf 950352989795991572) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675405039932162132) (lf 882798996190953514) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 972865490711134356) (lf 1008913530189774888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841255) (lf 9371810767442782191646) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 950373881993625642) (lf 1728663) (lf 1728663)) (node (lf 1148555359906676926) (lf 1044925280483213348) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 711647907975233552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117047) (lf 9371783759039157452854) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 7231970428395444469768) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 8264898033328603856920) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 9372063005305799114848) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 738678309751390228) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 878296495538143256) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 1008908577555300380) (lf 12953460881) (lf 12953460881)) (node (lf 14027448521) (lf 122607358967856) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 846774597218435122) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164980977407000588) (lf 1144021519279570988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11511056563710617518104) (lf 7379472340983537303592) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120901705) (lf 1044951123972915250) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 1044926379994841126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3178813) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 7084306408210998558736) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260921) (lf 9372062982216054931510) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 801728703997820940) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671497359) (lf 3162479) (lf 10671497359) (lf 10671497359)) (node (lf 846773498580123812) (lf 9150422813661565763608) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107668906121) (lf 936823495659749384) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648386740300070990) (lf 846758097833099284) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 954846693886673028) (lf 107215269134364) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550856883) (lf 1117009263874179100) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 116009483042852) (lf 1728707) (lf 1728707)) (node (lf 8121131113) (lf 1071960076145508412) (lf 8121131113) (lf 8121131113))) (node (node (lf 106113677910169) (lf 1008908582051905594) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559987) (lf 8265006128515753967656) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 116011094081596) (lf 1007709) (lf 1007709)) (node (lf 3293455) (lf 8560136020396645777450) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 6936777509209513541680) (lf 155653)) (node (lf 106113677861009) (lf 900825489529700416) (lf 106113677861009) (lf 106113677861009)) (node (lf 7010609527555859234970) (lf 9371846801737359360040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 1098994320172548156) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605864921497911300) (lf 3244351) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 7084324422609508073488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4362592305) (lf 9150449853951027707962) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1044923083876270092) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 3342703) (lf 10671480967) (lf 10671480967)) (node (lf 11879669927) (lf 8265006119719660945432) (lf 11879669927) (lf 11879669927)) (node (lf 8560262142083443769480) (lf 1004392886252634124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911055) (lf 747687708834709540) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080563219) (lf 123158389325852) (lf 2080563219) (lf 2080563219)) (node (lf 12685041829) (lf 6346436652957855711262) (lf 12685041829) (lf 12685041829)) (node (lf 64327672045589) (lf 1004407181514620964) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 1044942876427747396) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1204363) (lf 3522845) (lf 882808885621522488) (lf 1204363)) (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 12953559227) (lf 7379535393577343860780) (lf 12953559227) (lf 12953559227)) (node (lf 778271) (lf 720654014831771656) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 9150449830861283524624) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 9371846814931498893376) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 6936768482219049484300) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819161231) (lf 900806791724777500) (lf 12819161231) (lf 12819161231)) (node (lf 13960249484) (lf 122605076414478) (lf 13960249484) (lf 13960249484)) (node (lf 15570960560) (lf 91270202982438) (lf 15570960560) (lf 15570960560))) (node (node (lf 10330428896601853558792) (lf 1116979577059827742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930803) (lf 8264961087021922041886) (lf 34638441930803) (lf 34638441930803)) (node (lf 778311) (lf 116009617686566) (lf 778311) (lf 778311)) (node (lf 16846332093) (lf 7010528450110397169700) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 9150512896649229615148) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 7674584199774221926408) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3539287) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898341) (lf 6346391613663047041048) (lf 33538124898341) (lf 33538124898341)) (node (lf 4899528711) (lf 9371954905720602493000) (lf 4899528711) (lf 4899528711)) (node (lf 16712016073) (lf 936836692953399310) (lf 16712016073) (lf 16712016073))) (node (node (lf 97317584773257) (lf 878304191582781456) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369121227708629008) (lf 927836086473162780) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8781650092566125265038) (lf 950367283447365652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007283) (lf 1098971778305130538) (lf 2007283) (lf 2007283))) (node (node (lf 2080612379) (lf 864785697394393132) (lf 2080612379) (lf 2080612379)) (node (lf 1107989974220062870) (lf 9150512888952648220702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630359) (lf 1098994318964588586) (lf 1630359) (lf 1630359)) (node (lf 8523620417) (lf 8560136017098110894116) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 927820693310242832) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611021453) (lf 3211625) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 7084324427007554584600) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 1004399483054063624) (lf 57729796874249) (lf 57729796874249)) (node (lf 200118431989860) (lf 87970862792724) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 46731190509587) (lf 954852741401444376) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686313) (lf 954868679756480540) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 114359947386960) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 103364830920760) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960965571011592206) (lf 1008906383028650038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638710399027) (lf 9371720700947792756776) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885013) (lf 116011227922488) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 8781496947082539794470) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 96764271460400) (lf 155659)) (node (lf 864779649745617040) (lf 1008911880586788928) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9224218816401005428890) (lf 9371900844932887904296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 1071972722542493758) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3408193) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824393) (lf 9371720687753653223440) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362543153) (lf 9150512904345811009594) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 6493992581253686394892) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3228021) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819243175) (lf 9371846792941266337816) (lf 12819243175) (lf 12819243175)) (node (lf 12175328513094792527882) (lf 122604942196748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1958095) (lf 90170691354660) (lf 1958095) (lf 1958095))) (node (node (lf 10671562903) (lf 139651063988252) (lf 10671562903) (lf 10671562903)) (node (lf 16443138213) (lf 8264898036627138740254) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 122606553235492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437720) (lf 1098992669026058320) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 1098981670956531768) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 1144027565989544014) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953559213) (lf 9371783753541599313964) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399558) (lf 3244363) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 9150539902853831098384) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 9371873836529263165504) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 76973062160396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520417992845) (lf 3383707) (lf 88520417992845) (lf 88520417992845)) (node (lf 855780697633505422) (lf 774711497837576220) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 61028331806735) (lf 116008007073806) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846348531) (lf 1044926383753330726) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028832560988168) (lf 1144003926154002462) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638441930791) (lf 8264979101420431556638) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 950357389318963242) (lf 1777875) (lf 1777875)) (node (lf 16779215036) (lf 6936768495413189017636) (lf 16779215036) (lf 16779215036)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 684626310076760080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732696719620923932702) (lf 9371900847131911159852) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 942147) (lf 7674611221371986198536) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 9150296712871999160344) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 9371900865823608832078) (lf 15503843527) (lf 15503843527)) (node (lf 9150634525732254580904) (lf 6936741461720796839950) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6493974569610265067656) (lf 1008895936393117712) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686313) (lf 1144008871808172060) (lf 11879686313) (lf 11879686313)) (node (lf 44535523123217) (lf 1071972719723921428) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205973) (lf 855780696961564720) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671579275) (lf 954857689941966892) (lf 10671579275) (lf 10671579275)) (node (lf 31339772715033) (lf 9371900839435329765406) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 1004407182319927344) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 936838889694953508) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 7084261372214724771856) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551866527) (lf 9150512902146787754038) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 9002947931467330224136) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 9150359763266782461976) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485861384) (lf 122604673761288) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639370194860933164) (lf 1044923084413141012) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10182728842672787832836) (lf 1116999920173121560) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879653521) (lf 1008916274136809500) (lf 11879653521) (lf 11879653521)) (node (lf 15101206729) (lf 14161281132) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 127554087092280) (lf 17114783975) (lf 17114783975))) (node (node (lf 86441664369572064459407374) (lf 1144014371850010678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064422427) (lf 8264961092519480180776) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272217) (lf 14160855096) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 7010555475006696325162) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 8560136023695180660784) (lf 1106053)) (node (lf 8265006124671624741008) (lf 1116998268757762112) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026781) (lf 6863008545114027376684) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056347) (lf 1099005866588143720) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370119) (lf 3547567) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289445) (lf 9371765723749927010320) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557105825) (lf 9371900854828492554298) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257863) (lf 738667311950757900) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040583345) (lf 9150539907251877609496) (lf 16040583345) (lf 16040583345)) (node (lf 15772278987) (lf 122604942622732) (lf 15772278987) (lf 15772278987)) (node (lf 16040927409) (lf 936838893184614436) (lf 16040927409) (lf 16040927409))) (node (node (lf 10671546503) (lf 878301993499017246) (lf 10671546503) (lf 10671546503)) (node (lf 16443220117) (lf 6862963501421172195358) (lf 16443220117) (lf 16443220117)) (node (lf 972894631594852500) (lf 950357389050527782) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 1099009161700474990) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 882808888305942588) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1117009266760155220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 792721504474628104) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1812045835) (lf 3457359) (lf 1812045835) (lf 1812045835)) (node (lf 15772000427) (lf 9372062961325334003728) (lf 15772000427) (lf 15772000427)) (node (lf 14295834821) (lf 9150593972437638709312) (lf 14295834821) (lf 14295834821)) (node (lf 16712016103) (lf 855760902262603788) (lf 16712016103) (lf 16712016103))) (node (node (lf 114908697059465) (lf 89619861569552) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176731336846) (lf 927833887449874460) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100948774286038799349235726) (lf 122606285127700) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 93469226237994) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 864783498371137576) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 950363986388828202) (lf 1777815) (lf 1777815)) (node (lf 115457101795695841518534718) (lf 846766893926121508) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 8264825971336519286800) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117051) (lf 7084387493895012302902) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876163) (lf 846751500763332616) (lf 1876163) (lf 1876163))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 7084306412609045069848) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 9150593983432754987092) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 8560136005003482988558) (lf 7449960523) (lf 7449960523))) (node (node (lf 7674638256168252850312) (lf 89620398440472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953460905) (lf 1116992771199516700) (lf 12953460905) (lf 12953460905)) (node (lf 15101206735) (lf 122606687879206) (lf 15101206735) (lf 15101206735)) (node (lf 2007253) (lf 96767761547312) (lf 2007253) (lf 2007253))) (node (node (lf 837756402512576650) (lf 1116987276527599660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524816023593) (lf 6715389554328785485864) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 950363986925699122) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 8560081975002093977638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3326265) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 9371657637358869921808) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325151) (lf 9371900852629469298742) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 747685508469276684) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956875) (lf 3260781) (lf 9731956875) (lf 9731956875)) (node (lf 103915728511117) (lf 9150404799263056248856) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 950367282642059272) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648386740300103782) (lf 6936723450620822208532) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10268876933) (lf 100060054863900) (lf 10268876933) (lf 10268876933)) (node (lf 11289920815357227327522) (lf 1117005965339246620) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728595) (lf 950352990869733412) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 936852087324147772) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843072142) (lf 927848738104918074) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124558541550665754) (lf 8264979106917989695528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778333) (lf 1004407183125233724) (lf 778333) (lf 778333)) (node (lf 3260685) (lf 7010609518202224869418) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 7674701315354766327856) (lf 1597573)) (node (lf 352291) (lf 927851487487967304) (lf 352291) (lf 352291)) (node (lf 1423172670715281452) (lf 8264961094718503436332) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6241820701) (lf 1099009165123027054) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001391241) (lf 3260741) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 9371783738148436525072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 869299194305052832) (lf 7600959383852160712768) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040911015) (lf 6936741460621285212172) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040419495) (lf 9372062965723380514840) (lf 16040419495) (lf 16040419495)) (node (lf 13960298692) (lf 950352989393338382) (lf 13960298692) (lf 13960298692)) (node (lf 15973810352) (lf 1098968479770247204) (lf 15973810352) (lf 15973810352))) (node (node (lf 13745439023113) (lf 927848736225869854) (lf 13745439023113) (lf 13745439023113)) (node (lf 134153036513428) (lf 9150359766565317345310) (lf 134153036513428) (lf 134153036513428)) (node (lf 778329) (lf 1004406082137194534) (lf 778329) (lf 778329)) (node (lf 2056435) (lf 8560036937906308562980) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1071960072790048828) (lf 4630618117)) (node (lf 15369314469) (lf 1117015863829921888) (lf 15369314469) (lf 15369314469)) (node (lf 35738356211743) (lf 8265042159511796252716) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 936836692550746120) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3424597) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131685) (lf 864774695634042904) (lf 26941055131685) (lf 26941055131685)) (node (lf 15369543813) (lf 8265096218100487585864) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 765699907113009166) (lf 16712016101) (lf 16712016101))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605713) (lf 819749693805658140) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532684431) (lf 950357387842568212) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316500) (lf 936842191719497770) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 972861642219094152) (lf 1116999921246863400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855784546461073558) (lf 8265042151815214858270) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827015) (lf 1044951123436044330) (lf 1827015) (lf 1827015)) (node (lf 1148553160883421374) (lf 90167201693732) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 756683904920027152) (lf 1384489) (lf 1384489)) (node (lf 12953575583) (lf 7379562420672666271798) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 7674692286165279014920) (lf 1990851) (lf 1990851))) (node (node (lf 9731940491) (lf 3162467) (lf 9731940491) (lf 9731940491)) (node (lf 33538124849165) (lf 9150341748868272947224) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 116009886015530) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 747685509006147604) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422773267) (lf 878301993096364056) (lf 3422773267) (lf 3422773267)) (node (lf 1581233) (lf 1116994970222805020) (lf 1581233) (lf 1581233)) (node (lf 15101206735) (lf 14161281080) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 882803394237464626) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164998020038606868) (lf 878304194132918326) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11511308769138242404392) (lf 7600833269868454576168) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973286937) (lf 116010422992946) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 7231970444888118886438) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3195197) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061833) (lf 8264898028930557345808) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356260913) (lf 7379562422871689527354) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 87970325921804) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 792728653582860428) (lf 9371783742546483036184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443769540) (lf 1004417075240370184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718443) (lf 936830091722686484) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 109962102112284) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1144030862041055260) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 122606552809508) (lf 1990867) (lf 1990867)) (node (lf 8121131065) (lf 1098981673909780540) (lf 8121131065) (lf 8121131065))) (node (node (lf 123705863954585) (lf 1008913531397734458) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648939) (lf 9150449844055423057960) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 103361341546556) (lf 761883) (lf 761883)) (node (lf 3326223) (lf 846770195682263082) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 846773490995888176) (lf 286725)) (node (lf 123705863905425) (lf 927847087293972544) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224227824150620029098) (lf 8265069178910537269288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 1044957721847988286) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869319544422404) (lf 3277119) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 7379472327789397770256) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222010417) (lf 9371810782835944980538) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 87970326347788) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892837519) (lf 3482023) (lf 13892837519) (lf 13892837519)) (node (lf 12819243179) (lf 9150449835259330035736) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443753096) (lf 950352989259120652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1958119) (lf 765702107344224292) (lf 1958119) (lf 1958119))) (node (node (lf 2080563207) (lf 136350381572124) (lf 2080563207) (lf 2080563207)) (node (lf 12685041813) (lf 6715371534432717832222) (lf 12685041813) (lf 12685041813)) (node (lf 64327135043605) (lf 1044951123033391140) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238745) (lf 107762877825092) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 3359007) (lf 1044938474622779448) (lf 1335435)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 7600896322462261133356) (lf 12685107373) (lf 12685107373)) (node (lf 1843423) (lf 6936615357632695353352) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994520700901422022666) (lf 9371810759746200797200) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 7010555458514021908492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457605750792) (lf 3219847) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040583335) (lf 1008893184392282140) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806795) (lf 1004406080526581774) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986913395) (lf 846768000148668454) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573011789929414664) (lf 1116982328389730334) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772796967) (lf 9150404802561591132190) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1098994318696153126) (lf 581655) (lf 581655)) (node (lf 2048244) (lf 7674611236765148987428) (lf 2048244) (lf 2048244)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 10846928731713944436742) (lf 1144037463741677664) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 69823216705567) (lf 9371873825534146887724) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 6936723444023752441864) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 6862900447727854010392) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 9372062992111659581512) (lf 13893181639) (lf 13893181639)) (node (lf 16712016041) (lf 1098966279539032078) (lf 16712016041) (lf 16712016041))) (node (node (lf 114909770817673) (lf 864780748316999696) (lf 114909770817673) (lf 114909770817673)) (node (lf 1369129474381414416) (lf 954857684640038940) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8781650092016033906830) (lf 936830091924209684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 801737501433020464) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 878307491996762156) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558569) (lf 9371873817837565493278) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023575) (lf 122607358115888) (lf 2023575) (lf 2023575)) (node (lf 8120967233) (lf 846766897147379748) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 1008885487810871312) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551866551) (lf 9371810780636921724982) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3228009) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511147) (lf 7600833261072361553944) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135754527527676485877828) (lf 950357387037261832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639370194860933164) (lf 846764700808478740) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 15944596496389) (lf 1008895936929988632) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953460909) (lf 1008911876090232860) (lf 12953460909) (lf 12953460909)) (node (lf 1843409) (lf 122609506451536) (lf 1843409) (lf 1843409)) (node (lf 16712130743) (lf 104464342564920) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960982613777399830) (lf 1008913531129298998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638710399019) (lf 6863008542915004121128) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 122608297689144) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 9002857875967457067046) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 7010609521500759752752) (lf 548875)) (node (lf 1008894837821472912) (lf 1008913531800387648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224227823600260169882) (lf 9150593959243499175976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 1099000917376532542) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454791) (lf 3440961) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289447) (lf 7084369458605781860368) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806208975238779568176) (lf 9371873833230728282170) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 738667308461096972) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 3277173) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879637135) (lf 9150512885654113337368) (lf 11879637135) (lf 11879637135)) (node (lf 1695947) (lf 950362884863918092) (lf 1695947) (lf 1695947)) (node (lf 17114718443) (lf 846766900637040676) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268893319) (lf 774708756708950046) (lf 10268893319) (lf 10268893319)) (node (lf 16443138197) (lf 9150341752166807830558) (lf 16443138197) (lf 16443138197)) (node (lf 102762974708232082422267924) (lf 1071972720797663268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121531563521933528) (lf 127554087125096) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1044939574134423608) (lf 1089541)) (node (lf 10773348923201055662114) (lf 1144027568137027662) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581245) (lf 7379562415175108132908) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 738678308946083848) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736881380117200906) (lf 9371900831738748370960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 11953940559313576148996) (lf 8265096213702441074752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 7010609501709550452748) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97316511015053) (lf 3506559) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176731369638) (lf 819747494782369820) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 61028197556295) (lf 122605076840462) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1098969579281874982) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 1144021518340046878) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65425170178103) (lf 9150422816960100646942) (lf 65425170178103) (lf 65425170178103)) (node (lf 1827033) (lf 116009885696042) (lf 1827033) (lf 1827033)) (node (lf 1999036) (lf 7010555471708161441828) (lf 1999036) (lf 1999036)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 6198790635077291409424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691405495) (lf 9150593961442522431532) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 6936768480020026228744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3318163) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964941) (lf 9371657641756916432920) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 9150593980134220103758) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 6936768483318561112078) (lf 1925227) (lf 1925227))) (node (node (lf 7674566190327676371080) (lf 1008913528579162128) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953460909) (lf 837769590141796380) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412305) (lf 1098994317488193556) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114389) (lf 882802294725836848) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550660251) (lf 954870334929666092) (lf 12550660251) (lf 12550660251)) (node (lf 66524279136297) (lf 9150593953745941037086) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 1044957720908464176) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 6936741474914936373286) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 7822131135164449013776) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 9371873831031705026614) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 6936615359831718608908) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 3178861) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915460059277) (lf 9371720692151699734552) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595147913) (lf 950362884595482632) (lf 128106595147913) (lf 128106595147913)) (node (lf 200118431940652) (lf 87970863218708) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 10182981044251920580612) (lf 1144003925751349272) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953460881) (lf 1117002666804314140) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 14966587500) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 134151156957240) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014166282383) (lf 864793393975787578) (lf 105014166282383) (lf 105014166282383)) (node (lf 67624059232299) (lf 9150404808059149271080) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885001) (lf 130856044576824) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 792727000153718826) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 846773494217146416) (lf 1138821)) (node (lf 1008911880453030032) (lf 1116999922857476160) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 33539064438813) (lf 7084369473998944649260) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126021966727823514) (lf 130856044576876) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 7084387473004291375120) (lf 128104447385737) (lf 128104447385737)) (node (lf 869299194305052832) (lf 9150593969139103825978) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257831) (lf 6936723446222775697420) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398543) (lf 3375481) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040468623) (lf 9371900836136794882072) (lf 16040468623) (lf 16040468623)) (node (lf 14027415693) (lf 122606285078542) (lf 14027415693) (lf 14027415693)) (node (lf 16040730801) (lf 1044925284241702948) (lf 16040730801) (lf 16040730801))) (node (node (lf 12282224791) (lf 878304192522305566) (lf 12282224791) (lf 12282224791)) (node (lf 16443023509) (lf 7084324430306089467934) (lf 16443023509) (lf 16443023509)) (node (lf 1098997070630109332) (lf 116009617260582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523833451) (lf 6494001601647080685604) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 8781532987974186729532) (lf 4630585349)) (node (lf 11611218085) (lf 1117009268907638868) (lf 11611218085) (lf 11611218085)) (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 801728703729385480) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 2885787659) (lf 3539279) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 756688302966538264) (lf 12550758539) (lf 12550758539)) (node (lf 15369576645) (lf 9371954901322555981888) (lf 15369576645) (lf 15369576645)) (node (lf 15638257865) (lf 720657313769357326) (lf 15638257865) (lf 15638257865))) (node (node (lf 97317584773263) (lf 878288798419763216) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 1008898681950502940) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 950349691261059092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 846770199171924010) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 119307817394313) (lf 878307491728326696) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104703966975552176150) (lf 8265006123018195828766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 1004407181917274154) (lf 1728711) (lf 1728711)) (node (lf 1148555360443678942) (lf 855774093315080228) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (node (lf 12282290311) (lf 9150269686876188377104) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 8264979114614571089974) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 936823494652919816) (lf 1925351) (lf 1925351))) (node (node (lf 9887652997285959254020) (lf 3473761) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 7379454317788934766616) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259987013) (lf 9371954912317672259668) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 846754802519474190) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638256168252833928) (lf 878288798956634136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879653521) (lf 1144014369366392860) (lf 11879653521) (lf 11879653521)) (node (lf 1712335) (lf 116009886548010) (lf 1712335) (lf 1712335)) (node (lf 2023543) (lf 1098975076840013872) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 1116999921515298860) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524816023577) (lf 6862963506918730334248) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 950367285460631602) (lf 8120967257) (lf 8120967257)) (node (lf 3285391) (lf 6936777503711955402790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 6346436645261274316816) (lf 57727649128485) (lf 57727649128485)) (node (lf 9371810785588751548574) (lf 9150593966940080570422) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6778560549) (lf 765699906978791436) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3309933) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915460010125) (lf 9371765728147973521432) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 936823494854443016) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648378493627318350) (lf 792714902036152340) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 14295441557) (lf 107214866432028) (lf 14295441557) (lf 14295441557)) (node (lf 11289920813158002606098) (lf 1144027563506122780) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 1004396186398179364) (lf 696403) (lf 696403)) (node (lf 66528440393785) (lf 1044938478381236284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140077751713934) (lf 954865386523361338) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 9371783751342576058408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761939) (lf 1044951124644003900) (lf 761939) (lf 761939)) (node (lf 3293453) (lf 7231970447087142141994) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 855780693471903792) (lf 1138823)) (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 1423172670715166748) (lf 9150404810258172526636) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 794719) (lf 720652915320127496) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 7600923328666862616592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115624206496) (lf 7822320312737077985344) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577781927) (lf 7010528436916257636364) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819193999) (lf 756691601501437980) (lf 12819193999) (lf 12819193999)) (node (lf 114362766885004) (lf 1004396184921784334) (lf 114362766885004) (lf 114362766885004)) (node (lf 130857454665904) (lf 765703206855852070) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 31337759301653) (lf 954870333990141982) (lf 31337759301653) (lf 31337759301653)) (node (lf 134152365310100) (lf 9371720695450234617886) (lf 134152365310100) (lf 134152365310100)) (node (lf 729159) (lf 950363986120392742) (lf 729159) (lf 729159)) (node (lf 2056427) (lf 6494019616045590200356) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 1117015865977405536) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956087) (lf 9150485875051465343020) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 1044923083607834632) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3539285) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350187) (lf 1008889885857382424) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 792721504877281294) (lf 15638241481) (lf 15638241481))) (node (node (lf 97317584773261) (lf 878296495001272336) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416572945) (lf 837764092583575580) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 116008409301012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675403390463279188) (lf 1044928582776586282) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 972865490711134344) (lf 1144006675268616232) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220161190) (lf 9150485867354883948574) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023647) (lf 116009886122026) (lf 2023647) (lf 2023647)) (node (lf 9408965512754617893054) (lf 7010609514903689986084) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 774698303697944592) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114341567) (lf 7600923349557583544374) (lf 17114341567) (lf 17114341567)) (node (lf 1597603) (lf 846751503984590856) (lf 1597603) (lf 1597603))) (node (node (lf 11610988683) (lf 3195235) (lf 11610988683) (lf 11610988683)) (node (lf 59927477723173) (lf 9371702677753190219800) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 122606285029384) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 765699907515662356) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 1144016568389681180) (lf 1450129) (lf 1450129)) (node (lf 123709085573265) (lf 14966587448) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800631) (lf 936846589766008882) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606860) (lf 927848737836482614) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11511308765289750265880) (lf 7822194198753371848744) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901657) (lf 1098994319501459506) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 7674692302657953431590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3244349) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728186064937) (lf 9150341744470226436112) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362592317) (lf 7600923351756606799930) (lf 4362592317) (lf 4362592317)) (node (lf 16443547845) (lf 846764700271607820) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892722831) (lf 3244399) (lf 13892722831) (lf 13892722831)) (node (lf 846773498580123788) (lf 7379562404179991855128) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7969930299079227113608) (lf 1098994316682887176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943823) (lf 7231970434992514236436) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677910035) (lf 113262784528412) (lf 1677910035) (lf 1677910035)) (node (lf 16308953267) (lf 1117015860944044060) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 950362886474530852) (lf 1728659) (lf 1728659)) (node (lf 66528306077753) (lf 882809991307231294) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 106113677910161) (lf 1116999922454822970) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399583387) (lf 9371810772940340330536) (lf 103916399583387) (lf 103916399583387)) (node (lf 680011) (lf 122608163848252) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 8781496949281563050026) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p30469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f47368e23007242d48438e65094619cc2c390bf896642ae0ad8729043e225c44e87cd0fae2184405890f21560dda85ac3851ca621f4736821f05d6393473486d3016e19b4155884d0f9a23bc85150ab8e7a0f440b750a38dd239a253cc6d3043a42fa43ed0b52156428c1768e2314f20dcc7288397071a38b472b8e5303ae00e4243821f02b6106c43d887d10fe1f343e887d510c2216c404908b06860f340b64a79a156428c1768e2306e639441c68e571ca6121c1f28e63063e0c6471481511c92043c13383a714f2115c53d50b1924e216a851c6810442428a855c68106e639441108e4d043a42ac1218397071a0e4c0278e2d1cae394c72e8e23090e0fac85850ab9c9a087473486d30726397485590b7109a21441cb838d0f9a1f547168e5311de21940ad83790c821ba2855ce4d07d642aa85fc0b70dd223bc47cc7cd109a0aaa34dc7df11f114f6492883e89a31f54421406f895201bc29e869b09a142f636982a8a16f0aec85b50bb868620fc4928858a17306641e250b7855242663698e68901b249c4274373901a42644068373043a2212848c3e707e2394c47bc3851cb90dce84888f7101a0a1c8438e6506e639b472b8221216e013c121867d1cce1dfc71685870ce601042518741121e1f5c44e84b2a15f42bc20e50b791ee203414390870a490dce4068287212238b447b8e5704421a04121804f071a0e4c7118e531cba075c0ad83e5074a11ec1b988610f9a21ec20d82cb110b0c14726480d901a39b444290b587263972845c15b06e522168458e63101a39b444283e521570e3472948859c92422c73190ab1c9a395c23d83ad04360c2c1848e6b1c521a3402f824f10861f5444290b38f66112a433c7d710cd42ae47b8e572116398c23d8e49075a2034736868104364244716822107ce42c4711804f0486097414a838d1cce394c344815b215542c60eb80b70596106c857c2a7215b428443d508b901a39b4724821b212238b472b8e69072639741838e4d059a42b4017804f00ae388c73281d7016e19bc84580d71ca61fbc0ad83a707d61f344308372a15b203473683931cba0c1c72686811c92086c8488e2d11ee395c110824304ba0a541c68e671ca61a240ad83a707d642ae1b988630fa2210412450a9862638a2853c861214b249443748e986b20d745ec480d9c9223dc110880d11d2399c14a867d2147421c85148e99cae1dfc333826f0d1223a4355509d8b02161c7329075894e015c34184be91d3395c3bf8667075a398c84e8e5311ca1f44478890b0e7219241c28e5d1cd21bb416683071c992036724909d1ca642447168e57101a097414a8e670cce1dfc34490a50b02161c73284a700ae1a0c25f84d3070a1abc47487d710e641d41ee50a59c92203414a8e670d12395c3bf825d0436429c85245998bca1662852c66712121d02406d0911c5a23dc72b90871cca19cc2c390a51cce1dfc85487408fb71f6c40650a984de1a2410d8909214f1f3441f8248a14b23dc84382210cfa428e121804f0a494286492884ca13b086c8488e2d11ee395c0ad8729074e0ddc43087cd121242748438e650ce6161c84fc77d0e79427672b83a704361ca48488e2d02b60ddc43187d11082097414a8e670d120922848d0911cd1426e4209095924e218a848c05311ee395c11090911c460e441c583971cba394c736821f0e5219b484a82430ca619f4733877f0e7224243e6883f10c2141c724909b06ea0f8c1f58e4d01860ae284dc3a521330c347315097843e002c02c83770746096a283c21f04de0e9c28350958e52087c84a8e56a12323dc72b838b072e394c736821f0e5219b48489087212b097414382951c92399c1d3877f0e7224243e6883f10c2141e283909380160dda848c0cd0a49423e1828e48a11b144c29048f79cd20bc472e82f31c460b9472680b70da60aec8468e2d211e394c1c68e6d0cda38b401c81d7016e1b4c15d86ed01ae23dc3fbc8cf0fed423e01c81d7016e08741f582ad109a1f343f780d6a11b1b4c10e838b072e395c7298e6d07d619b439482ad109a21443e687d510f62424432841d0e720f2c1ba508b807a128c1c5838d1c5a39b40eb858701ae12cc3f99089922a226a843c22100ae1a0c12150858f02395a841c3a71cad4206479907f922a20da370c671007e08d2064c6e101920ae2470c7d511c2193a83ec28b0726399c73686670d0e1aaa83dc21d00be092a83cc92d104d41de2d5882b123a230a569c3d507960f5c56950759cba122472b507380ba1a2412550718c4e18cc3db86110a7d41be48f906d920e22a2835c6270bd618da834c6270aaa143c2a05067a09607dc832c1cd0059141e344824c8a03141c2d88500a0c717c40de50618be206fa359c92911751ac6359863d0d61417e30e858b03b6417645e891d1041416e30d81db0c62416640f892911a5415e3cf8660a0ab18a4263850f0aa61502829c7a1056210ac2055051898e1512827c7a30f754136287851c880f06b4200c827125a20421ffc82f11b624ba0e0c0c70572100430b41b9838216d40dc40c787fe031c15c4405880e1854202504b8326072c0fb5049a0922d6c2098b48a093105420c8c28a08f18940e285f4a08b073c0f945f5887a410a2cec5770b3a17d42c650438312079a820c61f0c42333a060c0c1018a185a81fc2190461) (ReplayFast.packedGroup 6 0xfae0018e570692393410e800704ba0dcc728848121220e9415483dd214a2132007c3eb1cba0e140078e528cc70d24726821d07220e4c7168e6d02b61ca43319082801f000c2cc828b1cce0d24726821d000e0e441c98e2d1cda1ca433390830f9a213446e82ab001e193a841c0030b32395c1458e670efe199c12e88e312121abc39e84d321390fae00185990516399c72b800704ba0dcc728848707d60e3473686670efe0d0c355885d19ef245447348f7864e166205ec3491c9a424405e43eb8692393472983eb017b0dcc72880bd1cad218e0e981d100591f4602c802c8b330d247248e4d043a001c001825d1cae420c2cc8e53074e092442087d1109e218c47b8e5d07d633ec32482a891ef0d24726821d072238b40ad83770e520e4c736459986e6395c7288599090e23da2ccccf7210616641a483731c923934003800304ba39441c28e5d04760e2c7168e690da6424c3e6885910f60d0484c841ea127087441f884d0496002415547f1924e1fc2841c003046e000c11d864700060d247248e4d043a097484190a31cba0e141c88e531c5a424c0ad80092159428e724868d1cd619141a48e4d043a001c85182a90556424405c90b71cc5428e1b98e511cae121c84180031c920d24726821d04ba213442787cd0fa221bc42083dd048e00248498e53071a1df473650838692395c3228e490d1a39ac1d68e631c9a087400390830f9a213415580b9216d420e1b98e511cae000c72483a71ca60e1472e8487216a38b42cc800704ba216443d83412106426608581d701d2388a05ec4870692393410e8007017a0aa22ccc007218621343e688ef218e166431e90a2a1070dcc7288487000e107a2ccc3731ca2395c8418e5300060e1472e84870692001c12e90c3109a1f3443d838b1c5a426472485991c99431e0018373218621343e6887b1ca2395c8418e53070a3974243838b1c5a42641a48e491c9a001c12e86450b3341ec71480bf0b31430e84c80b106923924726821d000e000c12e82a70556424432286d71cc641ec85fce6b216f0cac714509981620d24726821d000e21043e8884f21320aaa841c0b106923924726821d000e420c42087d1109e218c15382ab07d6192472e83911c5a395c0ad83a706ed420e05890930692420a849c3491c92393410e80070006097432286470556213c42887d10faa395c4208865074e424c12350839c92393410e800304ba420c12450b58716420c72950ad86ee426c12347cb8f96004a1a4c00304ba0dcc7288e57215a121c2408e5d1cc60e441c983851c5a39b4729815b0e52087c85a8e49074e0ddc43187d110820d2412450b59cae0dcc72890ad09020c6473150ada16a398c856821b216a398c72b8007000609741b98e51063e38a485d890ea16b42d43e6883f1cae000c12e837303823924145831d0e4542d6003800304ba0dcc728885906853996087834099f7086c1d3837499ef08dc001490f8382017c731834904951f3e3e7801290c3245443f45198436092412583b100be398c18f8e28800f0dcc72880071cba0b6473443498d1a0c8473541c184360eb412482470d1a017c73583231c51001e15d83731ca20e44716890f000a001c01780390082388c7328e69058639341c98e6d070a394c3948e57000609741b98e51044233e467e80c301d2042c28c8e6903821b3c36e8e6b19ee33ec1a488590f9a21841bb83a5074e398c856c3191c91243e15d83911c5a0dcc7288e6905b60b0c7118e4d009e030c074810b070a394c0ad83931cda39a43368e570186000c12e83731ca2088467c8cfd121e161c732851903821b3c36e8e6b19ee33ec1a4885b20fb1f4447886e499f71ca410f866d0dca1ce447783cb0cc533de1c98e6d070a394c394821f1cae000c12e83731ca2242448587cd0fa2218442d88e506ee0d241d383cb20fa3922487c7291cd219b4061822119f233f485588091cca14640e086cf0e7e23d6372890d10fb2454479481b9216249c4724809894619cc2c384b28fc7178c2cb46638f9a21841bb400386e6394411080030576198c121804f1c460b6c734466380060aec8438e6509460dcc72886630d0239a473682d91cba0e441c28e2d1ca6395c2c38041217d1f8649288608fb71f8440d40038006395a3ebc6110a411bb63ed89108b33388c72e81d7083d000e1b98e510b323974243887d1cda39a433680031c461f5c729838b1c5a075c20f86ed11011f5e43e8e6d1cd219b439487d711e61f5448685848faf21f47368e690cda1bba376c7d711ea1bba2c2c77d0e710fbe44e83ed9202243a001c3731ca2166472e8487009e42d41768e4d043a000c716838b1ca60fac85b80bda15a1072001c3731ca2166472e8487009e42d443e8e6d1cd219b41768e4d0da608740668cfb19ee000c2c286ed11de23c43e687d1109a216c85b82ab07da0fbc05e80b90c06231c3f187ff02460d1a001c3731ca2166472e8487009e42d443e8e6d1cd219b41768e4d0da6087486186e711de23cc3e687d5109a202448682ab0e82000c00683d902dd43161938e62a18721f47368e690cda1b4c1b98e5121831b9c1a190b111e142d61b98221048619f4392459990fa39b41b98e51044233e41c88e2d1cae42d402782f70486421c33e8e651cce161c13f877f17be16645f150b59cae0e1472983911c5a)) (q (ReplayFast.packedGroup 6 0x1f54726831f121e38a23eac41b1cc61b847248599055220cc4928e57000639140388e5104e6424c85290be8e5f17bc3c646e18836398c2cc82a91066249442680031c8a086418c8327064a431c726459980e21f54728441b9cae01c472884810006391413982191cd219c416a8343045e0d6e858883485cf21fc42742a99cae000c72280711ca209cc05e429f8f021aaa038c071000639141838e4d218601c41838e4d053e000c722830d062639248528e28853f01c40e0ce5700063914130830d1c9101c60e080710006391414f8e5d07fa430c726429fa10601c60e0837b00e101ce430883680e301c41aa807108f207041f18073084239742cc80bc80e70f8c1738e57044e000c722826104f63924733869704b60c141ad8015003e39343978851109a2454492883710f611e41f180031c8a08642108e5d083603a4711803b03ae08d48518e2c80e3398c1738e57044e000c7228cf919fa0a7c15486e1070e397423d8c1717b20f341d683cf04f62b947248c371cce17cc34b825b062201cc0388e6b0b921d8c3d98c388dc3000c72282e71cc60a7c15486e11cda19d40e083e31cae086471683a1007e0ff411a8e4d10662494426872f17b22f541e5843d07922f8c5c28ad1031a21c62f981bc8e5f395c0018e4504320984724830f1c5202e415346e19cae089c0018e4507120e3c72e847b182e2f641e683ad079e09ec5728e49186e399c2f981bd0d2e063c12d42a986f6070214fc1c11cc60b9c72b829f1c920eb41bd8e570906305a14fc25d213a39340e083e30006391410c828f1cce19ac1888e6b0dae0aa44288915106e08ba0e0ce6305ce395c370825d0382397423d9083017a20cc492883f06aa308c1f390a883830a7c3708e6303820e2472b8e671cda1dfc173878b090630dc24a8e3c853f000c3708e6303820a7c8428e688383097472b80031c8a0a3c72483ad215e070472e848307ba1df41c48e6c8383395c1d680031c8a086484180bd1066249441f891303823932370c72f1cc60b9c72b80031c8a08644388261211e3924726830f1c5202e43708e5d08f6420c1f38ae3054e0f344278311124e39ac44190b28dc31b8473448719cc60b9c0018e4510e239344428e5d215a430e1648e68a15b0b9c72b8e3d092a120c5ec4885a1060f9c5eb48719cae42b484e90831cba20fc49288330006391410c8389070e39b47168675007e08ca397ce6310e2397484188850e5e393484e908f9cae000c7228261211d1cbe8418e5708f60b9c0018e45043233e467e83e717ae098413d8e491cce1a5c1878e2901720a9c188884f1cd6249c441872f074642ca397cbd7044e305412d83cf004201cc0388c2b070617cc39785c8910b0d544388e5d2106395c731847b05ce308c1f38e4d110a097484ec0bd1066249441f909c910b395c173908308f6000c7228bd9184609841f388851c9121c64388e68a15f08644378873124a240441f88390492091c31e8001046521c67318e570006391410c86710dc221c44378873124a240441f8839045e08cc84280011c920eb412346e18006391472b821904c239241878e29210a0c1472686d301720aac4288915106e1b841c38e2ca10b000c72282c9110921c673188711cce42140018e450ce2066c7318e57043208bc4198925107e213484e8e4d0da642bc1d68e49061e42dc71450af89060f6a84ed0ad1cad42160018e451cae0b2472690ad060a210c724891511fe4272438c19b1cae000c722827b10e20b2472690ad060a20fc7248925075a21bc84283de90e3395c0018e4504f619c40cd8219045e20cc41a8925124e20fc4268871210a0f841ef8437217a42a68568e4c86930e1c0de42e7a1520b9c1a48e4ca153395c8548e4d0006391410c82bb1cd219c41748e23007608d44198925107e42b2854ce570006391415d90af1c92098486190a52151424e36b9092a15f395c0018e451cba0aec10c830f061a38a473180b9215d431e7358e29218b1b5c85b40bd8006391410c80bca15f11ec1f390aea14b017c10c90c5049618f4322822f214a42da862c219107e210449289271066213c117863f216d430e0018e4504c20aec10c8e63075a0d2472e8913124a20cc05ec0bd045d0d2615d80031c8a086417a8e690692388a851c38f214522064808880a16f02e415550938d1a424a85ac7670bde1b2c3c750ad8006391418283071c92398c13081c0922720fc42689128967128c25950a5a14220ca44fc8cf113d428e33a8e6c91f314f441943498da602dc47c8348a13b1c547358e690d1a1b4484cc7b30de9424634486aea107000c72282df1cd1244e1f382a9054e1914004824e91ef128c2c384b091cf20d443fd0b106851f7e0eb86628fab000c72287cd85aa39a23c9c6d10dcd198e059810f01a5166641b891510fe10721f5c2611cad0d2641980031c8a00ec1a443739ca209cc72b43498006391410c8235017b19c4734400f874a395a001c5990692393400786d71cd6191472b80031cba0e147298663074a4312003c7df1225000e1b98e511cae121c2cc800f0c8a18fc001828b1cce395c003825d06e639441a1885d0faa1e0447386aa801f000c2cc828b1cce003c3438e6b07d6397405e88f71cc50fae00185991cae0a2c73383931cda1dfc1c28e53001e1a1c73583eb21891e2e3c585b30f25) (ReplayFast.packedGroup 6 0x23a488889b117c61c442d785b30b96437c53b90c7170a18940e28189222a2f842f485ed0bc22f6c5688bdf00f60f4430e81691ca244640d650c793622f8c1018be10f82431c5f250df83fe437c5c24711a22e2e1486f8a77222a2f841048ad113622f8c1e885df222a2f843138189038a189431a912117ca1e6c88e81a9102224b4413904303ca10d407687110f7544864d88be307a2177c0c486250892410c413856d125a2f6c408911f80f606b286fc9b117c6082c1028be115a21f041e88be50f3618ac88e90df17ae1154885511d82d22f7c217911b8eaa1ea288bc9b117c618b41018be10f822f943cd8461221544465968bd517b2445c8888b850b6626c45f18bd90f8602bc5f2511793622f8c5ec87c717c2411631390ca91d32cb45ea89b117c641145c28625038a062447485cb22222f6488b8be10bda17845688bdf07a205a430e81a91ca244664088735125a209c8218e4908862f5a88bd11117b244564d88be30f822f94889c79b085e1eaa888c5cb031226c45f183cb208e209c49688110f8e2f842f685e115a22f7c887c16903514416313863691d34414474910517b2441e21784a0a20b26c45f1910317ca18ac3e39104a20726c43e18be2a08b2cb44d88be317aa440c2da85cb220e2f842f685e115a22f7c0c183d10c3a05a4728873521e22f54568818313622f8c1e881a9102624a440f8bd9219a2f5c82287c317c9441e2da85b313622f8c88387c121c62f92884c5730c71440e884910317ca4436230862d0f36442e38587baa21318b4882910793622f8c3e38bd8a20718b488191058c6e2f82881c9b10f822f8a880c9b117c61f0c5ec50458c5a11b482250ff82ee165a2a2c5610a8943f63b3878c9c93109472450578d7a415a87dc78b0d7a1ad487cd0f70cc21e743d350f78f3e1e9a877c62d21dd43d62ea85510c6126c64d890f38e9643c621787aea1df114c822487f8af221fa5eec171005920c644a8830936711bc1e049b197b21d2c3c58bdd17ca26c44d987c517c217ac35e86b50f1a1d8482bd0570f4d43b630a87a8a1d720ac1da90e9923a21b2873c8d521bb247440a50db8eca1d8433050cb8ace18d2724c7a10f51243648a890c97bb2cb43a590cb17b21d8c3c685eb17c2187c2f98ad10b6217bc5ed8bdd0bca2f7c30c8e4917ae21344698929103e071c86d90dd03b92f7631585490a962f7428790e58e1214fa871c62b08c207cc30a87b8a1bf060c22190dea1c318c4852d0a5104d437e2ec861f039242bc0f350dd8e9610443d750db8ec61d2c3c685f30bca2b440b48bdea1b315e42cb4593896a164a86bc1891ccd43564498cf903d13d367b384871e99434e06681de829b03340a650d18af2164a867c8db11b1432e3a5876321961e32866c1c7082a0772865c7630c561d2c2e585f30bca17ac5688bdf17c2186430f879b0f521ee42088435165a05a44738b8508e611b45ea8bd70792060c0e381a921930774859c9131025239e0e2818111ce079a857c40103511d1e0c08e66815f18ac23a90b2815b02b400a80ae824f03ac09347438ec618ac3a187470f3642ba863c46121651c463888bdca18705a4714c5771c5142fe3b190bd8c5642ce3cd87b8a1630dec20450af8f6e42b637e87030cc142a62f981baa14b24b446850a3839a03cc0f84e518ba615dc728509d91b2424e46d8892a11f17bc3628790a10b24b44955083821a076a736c7a10f5539ae2328197208920fe233883e9ccf189421c81c903cd397645d8929114922f648e88bc9ca316340d48e4d917624a44094e498f461d8c31584550f7138a62c688bd123a20840ee4e23832206ea67ec7430e8e198267cc8db105d244e494881e921f209c496888a91ff10f41e58f6691fb071482388e783ba2216413892d1039220e0c6904490ff17942cb487b8ec621863a7884f8bca1e32426c5d90c6108c60218230908712d42ca46a187ae177c0d6469f8d421a7c2e4483f8f461f363b787b88383199c3bd86aa801f003c72880031c8a1f340e048378ce21ba23eac2b50cc11b8646d88188383003c72881c11cc6000c7228e5704e6120447380bc8b33030c07445198fc220ca1f5c835124e216c1a242ef906e245447986e6855f089406182ef0571003e0078645055e39ac2cc8e68855f1b44734400f8382398c0388e530a32003c0e08e6300e2394c0018e4504321b84735830b06220c5c7268e491c520fc402f80b9055e214448a884307d6091a370c6470382398c0388e530006391410c868d1c920c141878e4d1c520fc405c82af10a2245443283748a3339a42cc85191cd516660e08e6300e2394c0018e4504320c2c18883171c9a392471485990762017c42884d1049d146673481c11cc601c472980031c8a086428c8927109e16647268309060a38a4724805f07620aa4127459984320fc416490bc8a33070473188fd21310dce09780e88553210c3d9891511fe1bd20e0c2a9000639141b981c10553000c7228219055239241868319064e0c947288e4d1cd638a415e90c510a2106e48a883701790aa60018e450552393473482c9055239340018e45017a42944198e29124a0cac8498e6a855301c472980031c8a0c1c1908e511cd61a3428c883f124a20cc3e680bc80e3000c72282191cae01c472882730b320aa44198925107e1b84724841b1cc6))) (q (q (ReplayFast.packedGroup 6 0xefc5728c23038e24ac61c862b0f361d8c3db8709186233ac2f285ef186630bc2a588ba99d71d8c4e389c519d524ae57285d9038e24ac60b91730bca17bc6198c2f0aee05a445d85490a9630c4287851d0a4212b4066905e917705a42bb85d90c36187c42688d31252207c45d81dd0b1a10445f2c7350f5d24ae3cc8ae50bb2186c30f8445079a1d7c0c18be510222054496891d125623543da884d0de215248b5835f150a43d461786c50e3541963b190518be645c2675c7430f1922a645481cc99d31b1446048d98ece1e42460c74b0f1522a62f989c5138e20663a58097a2021e343c5876120ad02360fc818d0c5a0d7c07d815503e2023404b81cb20c907361df913f186e073446c8c350c4e2b941ec85df17aa30bc03f905118721e6c40c8b970f9a2cb460b8a85015a1d6c0c18ceb19d22f9471c8811102e24b448388c1115216ac8bb912f098218d461885b30e1241c2828d13f186e073446c8c351846071c311879915ca0efc5ea8c2f00fe0f642ef85670c4e18d42f08c330aee18740b481a51022204c4968929118e207c45d860303b6162c28480cd095a147a596c6270402442246ccae50bbe308c3e08c390f36186c0e387118f561e9c20887350eaa430c61941cd839a30dc89f83bf0e22453461a47119846071c30d8b970f8230e43cd85d70c4a27144e388d9150a45646178b2d1862153c8708710965b18ac38484c70ab61edc3dd90510a7e145418990c70d7e1c8a46cc79b0c562e5c31289c5138e133c6188711104e24b446886310a9630bc3d5809f0f4e1d143a98395215a418c2e387b68e231e6c3159157182e15163b78b2c899f18ac38487b70b8603fc2a241cd839a445c61a41cd986e1c4461c879b0f9a305c3ad83bf079e175c30d861f138a271c0e68a85229230bc2678c310a9e18c446c88db12421e9c39a87450ea61e0c85686a50ac61c6a267c7090ab6133a8a4c5d70c3e1e6c35390f522922362457c6a50f0507360c681f920c207e461b85d70c3e063461781cd0ad622ba8aec5e722cd22be3cd8c370f9a305c3ad83bf079e462c45747cd8c5a11cc3e648af8f36460c6188c2f098630dc1df86a723121bc429988af125a245c8ae518b938e1424290851d0f4e038c3aa8753097d46263cd862d230f11d43dd51858ea61e9a8c1c62d0e1203f43db85c30a8945fe092827d0245133e316917e839b152431689c5138e152c61880fd0a1e07c42a0852103960734267918181c600b28bfc10720a145f62bb858a8e2330dc88b871088d711ac3dc517b8c4e18dc31a85730419454e1ea83d315d9450e0b48e50a283244c44650d5867e03b486a848e90332b940c081c50c4a078c2ef91531022204c40b8819125a24a448388db104e207c454892103ce10d457283d90bbe450c313917b0b6617843dc8c33187218740b49141082207728bdcae50c4e18dc31a820d0a9215bc2af8c2f186201fc8bcc4c309d545de5ea855d185e44bc618517582c62f5a714c61d1c5145ce3b391718e961e328b7c7630f1945b6029817aa2d715243905169905643a41dc47d98026233c3ec51638f42458a895c37b08c642c40e881d32255459e3aa8a76a2cb06040d4516388d6442a8b0c6250892410a41fc62b107d457e38587b6a2bb1e0c8adc7350f4d455e3129156a2b3175c31286a700fa43d42a888d111aa24b448e8827114e13ac2d381e7086a442c87f5157a086455621a910aa2a706041ec8be4a2a303340ed50e5898e43928a7c9131001453631385ed2195452e49688aea1631e8421490b0a293236c3d38921228f1cd43c15145808a03a20d7c7a10e961e9a0d2c1af0b4206928a1c6a717aa30ba8a0c7590f521cd45ea87830d4e30ba88bc62703fa445a885c62b221544fe2148e6ca27b437444745978af2165a2c9c5790b25210e2bc8842a25f1a9c2ed807d0986153427551278f86314288ac7c7221f1f1462951038b6a171c3c651018eca1ad43c450ff8f8230e25f2c1a9035a058c0b4807f186630bc3f1c5790eaa1f8a2cbc7490b2d2f8e07d821697c3174c8874b85831a18b40fc81f1037e06ec0798b8497bf1d2c3d74bdb8d6a1d2c3c44bd999fa1eba5ebc74b10fd2e160b891228e231f0461a43bf8e2210bc1df471197b22f84313871122062f943b7879b165b11c43dc4ad182d2077253bc57921fd0efe1df8be513631e6c3d543bf97c22f7c4d88be30c464404104820b04062cb45688a77170a177c0c081c51cda2f5c22381e7104e24b44088bd517b601ec0d38169077e44ba5f0cbe1222a449a0b9c17902e600b289dc62d032e073c0fb51398b8a170c1e0513786ba1262895c191077a0f042d9912304ae06f40ba802c97bf2f7c217912a97bf44ac24d871108ae44aa1dfc5e117bd0ef61de85c7077d44d630e81692267060472851318ede42f2897c16302d22f7c896c5790eaa165a735c62d1cd544ae5ec89b117c644ac56883d7224e44b453b91050bd22f6c056807b1c7144b68929126a257449c894c627222d449e5ec89b117c61f1c5f05061813e4182892c6272211448e04b808d005944861b784a088b718ac3cd876f08b61ee288ec5f103754466494887890d724b443551178bda18da387c70f218d444626190df925a23042d550c78ed21db43304bd58c4e15b42f48634916b241c45a48e98ad61482388cbd5165a) (ReplayFast.packedGroup 6 0x188429945378c4214da119c219046508b610c822c8fa724543e947e9922a1fa2463c927118d1f3e49387ce91bb249c4854899924e226241ac9271069233e49388f0900b241c40247dd923a1f72466c91d123522b649488ac918724b44614877925a21da444c8891209232e44488ec9143222445047fb919e1fea3f5c8cf0fd5221e480888690e72404439480b9202202a327c9250c9d1f2e49287ca9193249447d47f9924a1fe2327c8dd0c9d231e46f864e8c07233430148c59196180a461c8c70c0522b646486028b5723142d547dd918616aa286c8ad0a19004e3ee80128fa71f4c009518f8d12093610d824ca31b06240f3c62503cd461e2ec86318c3e18c22c9c5e30b2517d631285f491b317cc46c516b8f36442a8b3c20b224918de31586369013010440450c5843a4312827c62b209d12fe25384be8e6715f439940c7844a031a0b0c57f02c1090e110824284b7088c12d46398c4e18e231ac6270c69166e2bc859a8b2b15e42ca45418c52150231dc6270c750ae611282b88a8718a42a1453f8c5214fa2a3c6290a8d1efe31587be8f6f18ac3db47bb8c561eea722c0031c89394e0388e528707089c1c141f58c5a07d20f8c62d03e107ce31681f28f7318ac3dc47bd8c561ef289dc4652275032611280c8a09718b4825515f81fe41a28abc6a50f1507de31681f6a2a710d446d514983ca180429a50e7830621362ec861f035a439c42651158a1e1482887c045014943863cd87cca1ab1a4c36650cb8ea61eba851d1191051424e3b180aea0e318b485144ef89de172244dc6e910fb21f444d505f8e6a1e2a82ec191037911ae31587a308d5399e86481a4987b07f473548838c4e07f444148db8c4a06040f348958c3a05a4866486d8a9645e22a2c79f0f3a1982142c1cd227e0efc2a282850b5e16cc2f985e50bd617bc44a907110d9229e48e88a68b1715dc0b490cd20ba162a44acc3d18523124575887980fe0f4c821486d90da0f4c3e28aee90db22543e2910e850b151414288278f36207e3b190e0902b1b142b8835f0e49165e247913d03590a161428ce90a890a162a281cd227e0efc1428879104e236c43681cd0a8a0efc2cb917b0c5a432a2cbc43b082a071c43c8c3d15d601fc8218c490e92165c0b181a510262054494891d103e223c0ec848f019a0cfc5448ceb8f4e15ac3eb48db839a151414283bf227e21e46758827904e225243cc3c707a645cc57048278c361f146208aef221e01fc2cb81631ccd0a162a281cd227e0efc4138285078e41148b98c1c850b0efc89f81cd0a8a209c142886da08a3142142c3bf227e07342a2882719d60a14822843b0c4610540e38b9b22e6307443685f5066e20be4179093091d21b65cd843b0f32188c23b8c1d0ebe17d40c48829105620bc494891d11b621e4436892f07ee0ee43da82a510970914378832e850b07341df913f0a8a209c675843b0f3210540e39117187a27444e9892b15120cfc03e848f11162234447892d1252247443b881f10960fd41b8874b22ce230462486a50c3a0a14866822902c60e7a675d0451851209e41383c70f8a417a413c895222a105430d861f19d61f146208b9f0baa4354546835f229245ac31888d1125a209c823905ea29317544ec89db0c36187c380870d0e0e311c67e854b0c6223444968827208e43f46105115887610dc82fd173184133ae82f84150c361f144ed89d919d6435630f833f21ea427424748958f8a30b22a2c1cd227e0efc2a285af0b662254838c79b22bd22a68a0848e912b22a42f48c24904b225441248a9915244548a490710bc2454c88787c315da30fc86a8c4aa21f2bbc6208c4d21ab01fc821c61d02d2399e0d290b3219922a62f68c248a8b073489f83bf0a8a454c4548bd52086399c6149049038e45dc8874e67a086454c30f87c71856071c20a9177173a10e48c34a8788221ea2454c3bf039a15148a9913f150e4354454917b187a30a45cd8aeb0bba01fc0c081ad0802399a86ad11522f641c2543d177039a445431690cb20e115160e6913f077e2a1c82190d50a8a2f546149049038e443c1ea8c4ea21f2f546148b9b087218943cd862b0e161edc3b78c1d22ae17d4544910f104d15163cd862b0c3e1f1c6158b9d038e105421c9187078e151460f5187973a1e6c885870b08e2307c2fa9157104e2a2c887c92d067e443a8abc571224f0d7c390510f9116123a86ac1cd150e45dc821cbd5184b309461dd10f189d30963e39126950f073489f83bf2086455c3159187187a30fc61286370c6a445c1ea81c7082a081c2ae8b99150e30ec312843921a9461e8ab862b2196461a8aac79b22a946263cd90e0a30f455c3cd862b077e44fc0e690431852412462783d50bb645dc5cd862508721c2c3db87570ede307486b8189104e20ac496891d1116230c247833f1512459c2678c49188615dc26185aaa2ef1e6c88451718e8a45663a990aca2af44fc0e69043039a4114838514998561f0c6165071a24e313a821d11511531e6c45487c7187d22a63e388a9038e43843b7861b0c3e307c21b9109173a410c413892d11a243d483884cf15154426315870b230d4386315915ea0e3175430d861f0f8e18c42a58c44a0bf1f146204ceb951a24ae2b5808c90cb245443248a98f8e30aa0e6c1cd115230d445dc5eb208922a645481cd227e)) (q (ReplayFast.packedGroup 6 0x1e3a0cfd0f5185d059e5728c350bb2187c1d78003039a068c0cf8e3d014230bc28f83d1168246440b388d1098a2174085825d06da0d2c7a844c59aca097483f84d1045a3c5414b82891f163cac3bc918f098a437a28fc16307ba30cc5eb8c3687bb30d457285d90a3e0f741d786190c62234c359909887bb30d461b83dd0a3e186457285d90006073471e86310142234c46a8c2f0d771acc45390dd0b1a069c39a85a7216d0f7661b851f186a18642bb8ae50bb2187c1d78003039a27144e38077034218c477588d111a61acc2c6917d0e6a12b43399073185e136427190df1f161c9c35d86c30a8a0f741d58f5f070e1ea21eec1cd04ba1ce41ee800710e9053e0e2891503ca0334075814e8eef143c29f47378bd618ea28fcae502d22d021f4c6010a690ebe0018f6a833b064c0b040f39cba13a205ec1632259000e2b58b4115ca0ebc61b85df039a03cc0018201172e07140c080bd07a2305c0ce88db105643740d3816302d230cc07bc5e1225902f60018b4101e60ebc61b919304022e5c0e28ae50302177c0d6881120f2079c0f288130d66244c86e8625021607342bb861d02d245f473380f703b612b401e81390166035428f87f50a12220446283e90839000e0798b4115ca0ebc61b85df039a30d4108861b2322234446988d52296244c35988a721ba1ddc1e88c171a8e069c2d3817f017a30cc2bc87552276308c0e381dd0822000c0508c2f00e31e04275400380e2000c1cd40bd84ba163439b877f09d630bc0508e53017a14641bb4d4795ca0ebc61b8c351682464446a88a7042203cc2ef816302d230cc3aa90d90b36178c2568c2f21ea13a23bbcae51682464446a90dd114e186c07983af186e177c0e6884d034a169c0b1816918661d542cd8e57095a02842748c2e81e72d041d78c3701e608045cb919315ca06040e2862500ee177c0e685770c3a05a407b8be107a2305c2398c2f033a236c41488310d6645f42c684d90eee16aa0cec435033a44c461c44738bd218d20cec435088e455c61140f7838a204440990791226422a079cb4115ca0ebc61b81cd138a271c61a82110c3e46447dc8c3301e60f4460b875501ee05e40a8c47321fd03de57281a1034623442ef8d470fc63c0c617877721ea437a079c1cd06da3ee4619857915ca2d0461a919111a2452c1088077075e30dc2ef89c5138e40842d3819d0306305c89d8c23038e245406681511dfa03dc079513b8c5a073c3d0913b0c2e03ac07e85090a6a30c2810cfb918662b945a08c352322235486e88d1229608441d78c370bbe06a40b187e30eaa43642d98c2f0f8230e43cd91830f6e30c437884c3231614ca239c19708e61dbc12a891b01e703cc0b94fb995ca2d0461a919111aa437446986b311a2186c30f8077075e30dc2ef810b039a15dc0b4917d0b1a12b401b873706da3ee40d0877721be136461786c90a013ee65728169039a09745f0818302fe3bf4804834b10ba41fc432822d06ee3ee41c59020a32b39340d35193a29230ca85cc2510789095612a90b883a7074c0b951498bc218d284cc77d0b19425e36e82b88acb1e6c3db44cf8f36133a1d7d097229215941d78b4115ca17648c888d5114e43748ba9098a323186c8c35097875e179484b9190a2af094485ac37b0779425e5a083af2326159457285d9230e235445390dd212e426685a81a6a12f45d41d746cb81421b2c84c85048acb425c2b291498ad230d285ac1cd15ca169c0c18c170e9e42d48ab8c2e8acb2d041d7909715ca176430d918711aa229c2f285650ab230bc61884c32291455e2f287670e9e43443c784ad0d4a139a84bcb41075e464c03b81cd15ca425c61785dd22ad464e2f2861b2321455e1d785e522ae464631a8c34a2af01dc0e683af212e30bc317821121ea2b948c388d5114e17948a4c74f21a212b427386a5218543d626084c3186203f4873c50f0a81430e3a4878aa12f12d483943afa12e052c0a383af16822b9461981690c3a174c0e685690aca156461a8c2f1862461c26188d5114e437427581a70d4a060c1508251182d425e8619096a1cb09441de50c3875e2d045728c3302d218742e981cd230e234c46a86b3114e43742c681a70e6a169c0c18c17216a30bc85bd15709d542662e1878ea11707940ed80eb019a422a1d7c56b075e425e61a8f018bd618d21d7c07716822b9461981690c3a174c2bb81cd0c3e18bc8c3821111a2234c46a86b321ba45f42569073185e136484b80cd01c604b448a81c7184644ec60b818317c2437c1d7875f187211b4825817b1e01425e0e680770c5e084407d908b86ae0542839c6cb0a01419e26384fc839b07345a0505b879a439a82bc06b0b9124b625d90d092531ad482b49278c424522473c62511cd249630e90c2923b088c84b491b8c5a419a48ac61f20b5242e3439098920f0b3c53c49058ab64392480c61f21e908c633b823091f7086c85b48f18cde12ca476c21f2115237e138907283d318940f442478436091a1bbc21f06ed0dd610f837486f3087c1bc424b8436092a127c21b049d092610d82488557087415542a7843a0a9a156c21d055912be25184ae8963128c258458f8aee163a117c219045d08d610c82348a6b188429a458d8aee16322c4c5770b1107b631281ec83cb18940f241eb8c4a07aa3dac6230f6914e631085388a67) (ReplayFast.packedGroup 6 0x41e446d905f086a057c6144b4391aa4374469891302d21874208842503ba071c5a14a8395060f445454b43985641cc60a4b3f98a641cc6104b2188c242fa497c1070a8d05560aa86ae8dc3000c8d3820b0406297c5908ab9168e15dc2e98bd5168622ec5a586e1167a116c5a68759125e460c59f492f8ba615dc0c086250f32417c223882b19f21f7449784c109861ed45a286f1235315743bb46e197aa2d0c03d81810c4a1d6c37083af0d4a1a9c40883bf21be0dac2618b450aba1c3439151838842460a8d3c003169243cc889919aa34b1d0c85f84910f5d468e2ab8720a33b467462651a18c22151426387050a7d467e22b91368d77234c35d88d4a33b1f04625519b96961f045a651998e1a465e2ab8542a21f01a488751958956185a26bc4d70f05464e4658012a317079c21a8498a3070d748b6c4510931458630c8630a2af1c2429f49218c322402370c3d10eb60ebc40886e120f2248412a8783167e1cd4724513b88be1eea898c61910860952896c6910cf21982858c1cf2161057e1bd90b1073a0e6c0af916ca1ff094414e50f5847a0a7286cc2530535434e83c905e86ab0d5424c50c7860a10120e6c0ed039a14da861c0ed03c9417e0e4905ea0b7060c0c08a8303fe2e4a574d05b15d21764624505b8ba6173457548b780f2416a0b3c8a11079000e001914d02cd1ee63db87b90de210d445b8538a0cf07148b04c39838a079a45bc8b7106207a20b3c16722ba000a61bc18f015130d605f80e88f471e8c3df4c33898e14fa618c1c503b930be2b587249847171c0dd49c58c2614820b3c167138a30d25a0c6c7118127166178c330c3217345a09067138a234c31885490a9630c42878ae50a4201444e3c67f097d271639a86190b9a27144e389130d661624256874b0e8a1d4c61b87c118721e6c85687ab0f6e104421490c7184614440e390d30a45419e00189c5138e1e9c3cd8c390f8230dc2f98096a09b03b40f44c178be61b1c3c84101820204140164ae58aae4132542c8e30d55210e85286308a031e6c3b187b682cf30d46198b41050a14040b38003014606e2280cb41050a1b2400180a3186a30cc4218ae502cf058c3648003014617c430c85cd0ac6141428084c7095a30c48be86b311a618c42a7816715092b96001884d8146418a421c5f10b8a0634282857104251806300858c8ed745f4300c6b311a618c22f1c41103c113b611d802c84ab110c0e4918c839b18040f240bd886a1ee2001c255000601c62b386388007000c5428c35182e30cc038855120ce178c6174071839a30dc5a08c3515ca17640018a852322235445390dd017a13b4617807b034e06942d3807089db000c60b8c33096b178c2b18843096a1daa05ecae51682000c5428c352322235445381cd186e305c619861b0bb2058c05e85e30eaa30bc2cd807b095a13a427685a70f0221320e6cc171866073436390c2982f30d40018a85182e15242a8854f185e30c482a850f0a42147485bc0bf1acb12e40744c179aca30dc5a08ae52322235486e9073182e43fc84cc79b21171dbc23887b89acb2d0457281690c36000c54281cd0d8e359440188d5232224042a4854f185e30c42f784c720aa143c39285210a0a03ac19b80cd00ee0482839c18307a22f82833c003150a07342a485510a9e30bc61886c9096a419a82fc44711b51b0e86e86c2a043171c0f94fb98d8e1e2a275c4c301da13ac3614f03a32a1632275c8a709d539a62f4910484ab000c12a8567042d39762d381ac9ca718442914d6595ca174c45e905f0b1921d684c81a48a3f0194053441b8a8a185a12ac0030a3e21d431a85b3229230cc5728a8517aa30bc03d8f01186e073412e8d65168218740b48e53182e106c12a804b008a149212ac003039a029c23782548837391473486710dde106c4794e538bbe060c1e883af1ca2204c39a86b30f4e45f43088e29895a14726b2c0030419351e3088521172f147402884be90eb18d42d88bd5185e2a142a68c310a1e41a4290851d017e01440744779950e07723b5c51d0a4a144c02680e88e9f11bc85c47278ed60dfc3994711856e102a365c1cf03ed1b0e41588b3124d147e001821689cf431c3db43dd8a8a1eaa1d7c18307a206b20cfc4c30a6905ce3558155918e2392001c1550006152431c8155000615240e68ae5138a271c1008b97168207141b68f01186e177c39286350d821ae42f0854518661eac3d3816908221cd47144155839a0db40b98c37186a000c2a48ae5033e30bc2a58c310a1e0f745a081550a4204ac1d744c5830207140f241558c3617640aa80fd172e07143e08c390f361c421eec003186a067c617854b1862143c0b98c370a92084407e83af8a861c2487f419f839a0db400185490d921c920bcc8d120f207920b9c0030a920734363816786da1c920a8c5e12209053e0c9802c800715ac001863902ce0f746198ae5186a17641d78003039a3bac0b98c3707a2305c5a0919111a2235483c90dd02a22e5c0c0814f00ee069a0a8c179138a271c0a8417382ce000c77583dd18662b9461a85d9039a27144e38b412322235486e819f1c7a069c047817d03022e5c8388172833f2b9461a8003075e0f7461981671682464446a88a711a241e42ec861f039a01dc0d0814f172e17943a786cb185e359486884ad033e437c27387570d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x425a89dceb31f8e0b1c7fe5133a2660b2c16e8fa8a2673a841628e9480430054010817a9d5f3abc899900105963ad2899c2cd05c63a7a757d0311fea0b3c7575131836a0292888d11122623f2c16c8fbea2630b4416a9030a2233ebc80f82df201d0d861b08498a20b10bc1a784988c03173430050e38f023aaa08dc5cd023542be2aa8634a1470824882509785c23e8a847c0c3212d416e5ae80d115353c0e82c81de818f032436e80c70c2d07861648eee83b307642fe81e09ca31a4c3b947518ea21e9a29bc5371acb17e431847ef8d921fba29dc7250a761c721dbc5630e49087e10d821f076d17fe41688b51056189407684c30fba17fc29a41a98bbe06a207ac0f501f200b2387c70f0f751c8e2ad87090e45351e35688cb107933e68c986ac915f1cd44574c198c2214725f2c51d0c221e9a5ccc2d51f492d1685183f49687072c0c981f282cf059c257419d8396067259fc7eb11d510163e08c74832b0ac4202414f832a053a574c07b034927060b485d3038a2702573d1050b6616d48714ae38c424442562c70b0e392a0e30e81832285272e2ef807b075d2726261907693830624857918c922f0af416a82d11ff9167616282c9202d136e30c913289af175c4e041ab8aee135c45c88bf0d66437c3ed89190356136c3c1458f830242bc46d44d78aee16742c78917035620443ed90df1246135a48bc4d909c6437c48b8782938706240c18acc938317442ef8b1293231a5434985c8931f2c542ec8cd4883f19e43d74073845e01cc20f495b8eb21d6c54a4959830606a249fc7590eb62bda49ec7590eb631e2499c55d0c71114622882b108151fe6406885a8fdf131c2ad85048d770ef41c5829a80c3000c03086bb0bc6000a370c74b0bd6025a35dcc4921e6312c35d87c118991aee3cd89cd139e10bc67c87690f5e1d4c856913a80c3000c03085e3885e135686584d48a57157457344d597aa159c6a387aa88ab060482f882b0efa43745f041db885e467a030c00300c210bc3d78ae915d6076c570845b15de115457544938d6a1e2a0edc42f03b62bbc3d784558f821d2c57641db885e25644ad879b19f21da43d791590f7611842498455158a1c8457185492261046e852916080c32ba4370800300c2046c0ed90f10e6a13542088425124a071c61444d582d2187457490f10e6a163445f87db03b6114c62784d503fe11645448355077e0f6403c81a489ab076c2298c4f15d2083c5cd836f168a1df48a944538e9627444e990fa83b705a4574861d21e6076c0ff842f0f5e1cd42c686b311a618c43e0854913ae275454589010a9e1eac61f8c45219646820edd0f3041e0dbc21787af0e6a454c3e08b9c823705a430e800303b630740c184530236313a229c18308a60f345a083be88a727444e981690c3a394439a90fa83b7000c0ed84d503fe1aec0b4861d0f9214ac2f183cd07a243c41df8735085e0dac2c68f03093222fc3598453104a234c61591af0c6114ae0b4861d17c214ac3e088130822109448981dd038e30aa3e4c7c115151aee0c185e38f82307a26ac00303b6083c085836f20b613542f19153173a0f445c945e38fde000a26acbe10f82204460f8b9d20f2419a0edc1690c3a076c0ff84d520b61aec3a585e289ab05a430e84d50d76178c39a858d1e061acc03c88d3077e18c41b586c70a921c922f1c78b0d8a1ad435e89cb139243e226ac74b127e24f487d41db841e042c82d874b0f161b1c35a86bd077e076c1e684d483b705a430e857717c2204440990dd0d6623548be863103b613564e089c321f1076e83c86230ebe419c86f84d5102a2e62030c6e102d22ba430e80030f92018422d8c5118a6076c0ff8a8d0fde163435988d30c6224042a4854f1882311c287905515ca14840818d6483b7083c5cf836f038a06040ed915280c305a430e8061183a313c0c1811b87a21fe2030c0610236060c8bb8c20823718740b48933131e163478188bf0d6601e43ed882511a60efc59f863106d6118408d85e30931263e39a8b211842314c1e8842f0a5524ce0ff905b15061fe672887ef8e6a43c2295c1690c3a2f94728406182d21874107810b06de416c0308b9f173a2e4c3cd83d122b63942030c1c522a6018460f81db8efa2f8421789331021018630e898f0c62454c39a8b21038a187c0b4861d0aee2cfc6298811102626443ad907921be244c3f781e500c214ac0ed87f9016603c2590c79b0f4d263e0e288d1168624ce83c918a8f93000c3708ae902d218743ba8c191642116c3b3908f18821aec54681ff06de263c0c091530f921cd4499878b0fe21b1c4c891b09833274c4e891a518a12c8600186e115d205a430e8c1903fe2c8454686bb19d2310260cc0030dc22ba43ba8169041e042c1b7905b131e454c3e4873512661e2c3f886c70d8a0efc4c881a717c201fc1e68c189323071430e8811102641e448986b303ca076c8be80b3007a03524c7cb9f131e26448d251b1a3620efa35dc07b1202154435d51b180fe069a8d7c11b038e076a8a9c1c502d218742c689251172104483c9153093146b63cd84250f5546ae22b8498a10706040e285d302d21874781858d117222fc83c8825210607928d3c8c3103933e622f90bc8ef3204c3cd873512261de2009c8a100252d1e02780e8968b06040e281690c3a2f8472888110e6a) (ReplayFast.packedGroup 6 0x19f45c4c04f04852b1e3d48479070a2b1a0a2cd851b9a09e40a28cf2958f18ac3168d631aa6357c23b8261077635523d4c13708f216fc31385c10c5a10d48f283c5078209441c38b8915121ea41e982111abd2a2631385c10c5a16bc90781ba8f5318ac3d4844108722bf23d4c62b0c5a2b1c21d8ace869311e48f5414588f247f209bc7a9026e469409b8d0d06921ea423c92210c12181c544814523be371c8dc41458c4e170431685af072208448ee8212826f34343d484790c4e18b40a281371a01051668684790c4e18b409b8d0d06921ea423c8d25028a120c69541459a16051468d4d0da43a0d263d48d0d0692345c6b18d5f062612346ad434988f2189c3168dab069204de09b8212869336ac68f8d0d0f5211e41a48d2a9b57347c68687a91b564696692848d1a4136ae23c86270c5a46946e68213026236aa8d2c4790c4e18b48d281310425469623c91a51b5710a48f6862b0c5a11dc8ed83bb070a35cc6bbc29b077d347e68687a908f2347c6bb91df2372472c30486071b56371e1c591db063e10326d5d1df23da33841df8325053535de6928d27090e348268fc47923c61ea409b8d250912349a686c7a9243e371c313862d08f2084c09b84831a49342e16383071a3d3426394837895132a246848d1b1af20b0418f8d769a130b4c1638d21063e36aa544cd011a16341415e831f1a111ea654487a91a1a18b43158479091648ac8ea842908ee16fc2e0825107860e14914829aa3ab11e431586270c5a16bc214847722e647543e1922d8f8a303a8eac62b0c4e30443e38c128f532a2423c91d108f22a2468683490f51383e70782328f5311e46868607237247541c787a8a3ab11e4304860724590516304860723aa478c0a291b9071648b66b38307081948ae8da8d0d245611e41a451d58c4e170431685af07224752915cd0d08f248ac12e862b0c4e18b42d784290426084423b9173245a35cc67086970776489c04f839f0cf21b32916d1ed0b8216bc1c89225037948ae3038d8907261e9a46dc1c911b548a6313862d0426027410852258cfa4892913c6270c5a06d410851b98c4e170431685af2371489614b92238092090a901c291240533b667682e105ba37fa1a4c6270b8218b42d78429042247441a48d66a3ab08448e881bc9acf16fc31585c10c5a4752686cd671a26120c6864d679ace48866e38dcd234b12346f34dc7890a120c6e34e0f80b635ae910883a9acf11e48f184790c4e170431685af021605146b58d670076383c8dc8d6b08f216fc2e08387078210a48f24e0f9ad6359c23c86270c5a379c679827900b6469470786750466084441d819b24431fac04051a58c4e170431685af072a46e26b5cd6b1bea12246f34d6b88fe120c6f14d6788f216fc31385c10c5a16bc2148211037a0e441c38d8507824792676cd8105c63632544ca8906be33b46ad4c3b85824692544cd0319da356c90e8a890222359c8f687191ad616fc31586270b5e357c3c887811875487668191e119da356c90e8d63243f120c6af521d88f210a42df862b0b8218b423b8307061a35641638d53070a0f0a676c48d1abd2a268f6862b0c4e2a343e28a888fbf00e43ef4ce199da33846bc827919c9338613e827319c133b66e38d7d04ea33b290dc4f9015148663a28660a42f29a453592158f82299a909cde704e63612908cb6716d21f045b551df8262478a245c48b23bd483e10981390379483634b825aa41701a40328330a41310cc15882faa40f1f5417d520581da345a8f2c62b0c5a479490291d923af475c5dd5205a3ca18ac3168d999746319c6c9c44718a935ce6b98dc71af209846c94d73a40a35cc1398d98a40b099c12f8d7c920f19bc48352038d2e4806034825aa3ff1b4c15551fda3a2358a8fdc8a722f147e62df85c1078947de313862d04211fe63fc8346a3770e5c8dd51f58f822cda8f9c10d23e3016c04043ff87fe1ed28f7c8f9238d47b621991b4a3d7478c6b151e98cea479e3948738a3cb18b48f28ba1888210fc21d8ba0a3cb18ac31691e518b610e45d451e58c5618b421b843d1761472e8e58dcc891712242458dc6a3c7189c3168212a3c335842448d5ea3bf378c2468dca971318ac3168b890c5618b48ef8b8b088e2ffa8efc62b0c5a10e421d8b90a3bb04c40de51db8b7e18ac2e0862d08ee0c941e151d9889211145d551bf80ba46fa8ebc443190d475623b830d0785474e1f883a506e94746313862d028a084a8e7c0b90555473602e824ca397122c6fa4deb8c5218b405f8dea906f1b4441b51c98dae0aaa6f5c12b1bd5351e33586871a8e08ba8e3c05f237d471602f824697132fcc5c4844117ed470e02f824aa17742ec12551c1a17609228dfc68d049546f602f8689049546ee30387a8a37306f410851b791a245862e69160a36b181c3d551b38d5a46c646588489bd701940844dcf8cda1b9a6c4cd891bd6371c13b8d7c9b1336246e7827b1af13626139827f1b1146be01a903ea34b02dc36b83450ff20aaa8d0c63d0c8a1ba28c9c0b70555462e2f2874921a1133638284cd0a7d12ee25d851ca2b313dc33d804b097d42962cf85a70c6242940f346a78eb61a9c3c151539d4a3eb4170901699f71ca467d51438036009c074513b8cfe1eba055c04701551c3e85e879b0e1d425e89d90971d3a0b247485097859e)) (q (ReplayFast.packedGroup 6 0x406e3b787b69e9b110421e8c789d4709446c04e1b86be0cc2707c7d9108d382e7058c8308823262705c439088e32da3b9c07f03591a7e34f825a81c3196432e877301c1381e1ae84a09c070a4c6e14dff831600b26fac7dd1189379e6f38447088631e26f3cc990892315a6e8c5b30b6a0f0a6e6c3670941371e03280a49b871a041798b889b6f06048614db18ba2176c65e44e78e12139a482c68711c11c8e38680ff0a85139e48287230c22145435f84e69b5708fc1814da1846e43fa24ec35d0939363612c86a29ac301a405446bb84a21aea227c44f06f6126486383bc873308841cc4ba1887a10e462d46a1974235845d844018872060446d84010d41362623190b49b0b3ecc2ce8fee9b0308dc14d40e1895215ec2e440db81b6038401647bf86220c343df44cb81f2095c2654d7d860e0c141e24381870205860c581609af316b42dd81ba984716cc6114075831e01d26b9c22704460f0a6b7d0112036161c77c44cb899601d26b0c4391ac1022e03280450151022604480010115359e238876f032242e24cac3a107321cac1c14993932626540164d63887610dc5ab463b832e11bc0fa455f8abe18ec2d885b50a82184c0f84d61886e10ec5d44d4784ee351a353c3cf0d4d30c621f91d8931f0b048c9467f808e44c21b0c42d06c1180630c86008b3b0af42ce445189ae263a211c42308a10ebe2ef83ae8a1b186c61844a5894a14322c8c67f0b210eee14683ba88cb119485849058c562412118c2190461357e01e88f08ed7173430c876a9a6b063469a45958bc216526adc5ed21452b9e1018ae69aab1e84214911a9a6b07ec8774d03839e18b46814d33839e07c20dfc1f9031a06fc83891229a5f3d3423d847d1e9134ae2f090d09a4f007432a8d258526090a690c6150f55337e2b88cde869f0d3c8d54d1f8d921c7268dc01d005203a468bc56b19c122e686988b89a2b06244f34d138452425c16f91329a2334147f982d51fd1341615e82c92019340e3d0861699e7111c8264ced8aae3382672c54919c3129c255851c99bf129c254809f0be213fa643cc870f8e1f145254c87942e286e3e08a1a97f3129c255852297273a8c75682c31d352e2e21987ae958f18647819160924b15ac07446db852a3402314c5f30af612a43b381910b91046e08d81e68c1310bc24d41a987ae06a22c8c591097d17062e9892486931a4436d8660828b044c8f8413798422e4c2238c14815704dc8f680ab000605141a48dcb1af20b7c6e84349a3da02ac00181450692360416c8d8c869304dc8f680ab000605141688348811f023c86c45bf8e0e1c0433043e79436283c3e08a16828b05141f391bb245246e22dec25107850f9e8f680ab000604dc6ad8d6105b235ba15bccb3195e1f046584145a3da02ac0018137028a090c0278053009246e46ad8d6105ae340a0a2c6070d021eb209bc35f06ba47b409b83070156000c8f183e71ac104de09b8de723da02ac1ae8003026e18b41ac835f028a16f418483051a56368415b8b8b01da29ea2ded1ed01560d7400181370c5205145fc8305056e36820a2cdf50c12181c6db840b028a0b2c68943e79ab20b346b742b784de09841368e071b0a48946794137815618ac1ae8629026e32b43168bbb07ce0d7c55391e3190d04de1f38cdf06ba10d405586090c0e18b42df8ce123ca2e8c204840b07020c2415b813706be18b43138215158d04de055862d133626648f680030b7a17046728175071600b403a912301d204da672c5c10b5e06f48e881ba99c310d48fc45bf86ba10d405585bf0b820f1422484350c52182430391e518be102c185830906be2a3c07687b31a65337e18883050f66370a643d20506123562563cd5f075a35521f3c35d0c12181c21a82a5081616fc2e091e507ce0f1246fcc8719061f0464243e7a3da02ac00186090c0e10d4152840b06220c3c46f8ac707ce380c1af87b30c5218ac3168bbb195a03b45534ac78c5218b4544cbab18fe03b41af8a9691bf349c1668d2e826f33b46888d0505be3452055c0ab23c202ac09b47a9844e089420647338e661982055c4290155181637186608a33086c46f448b8a320de21ddc13b221d0d266ff8dcb05aa3602055c0ab236904de2458479026e04fc8f141459c160b3416f8db71b0a030c15c804f0ca6090a055c13708f21ea4055819b15120e441ca83bb1bce36141a481451a36042c6b18139025a33cc5638d2a877704dc23c80ab15120e1c1c88d67077633849138d5f1aa609cc6ad43bb8c5a18ac23c84770b8216fc09b80ab15120e1c1e182510632476c6b383950722066c8f68627077e0eec1098139021618146be848d1af1181668d860519ca3484563c0351c1d181615e848d1b610eee3028d5281571ea409b84790c5618b40558ac7070a0e241c391f71ac611dc1dd83a31a6a354c6aa803f1a3608cc419853d048e017402f8cdf1bd6345a68dc6750ce2386a563c0ab0f5211e48f685bf0c56189c2e0862d0422358c6b384770786094418c83bf1ab635641618d6e8c0b356c15e8d5881571ea423c86050c56189c316825d158e0e441c382111abe05146b384771ae633846c482570156342e27b84f90a3905169098144958f097409b84790c56189c3168211158e357c1ea83d31a16343658e87c51631342e8f685bf0b5e1d2c3c7839f1a03) (ReplayFast.packedGroup 6 0x3ec31d49c1887a0f244e0527b8c3a05a421c841511cd048e03d854d024520be21c83cb105e09520f6c1890ebe11240f645398986153429c488388d2220a393c79d0e4d49e60b4917ca4ef1d243d3525b8c3a47aa695c7551a5503de0b180f68d9711a436552558c4618742bb81c7112a1e648d34d33831a07e469941bf8be606fa891c099037941c60c681f920e24954891520985b6397a05ec79b0179429e04e81bca0af1b8c85a5053891e243c3a345ef8bde14126c4c22704460ef25c2c6691709102634686d724b5101e29e90a120f6191447d437b849646c435541d3838a03b4203415f88521e841bd84631b1210241ce815f04ae074a236c46d217d37365a0828498b310f421c8c589867089c112840e955f1d6c0c484430bb603b40e481ed8bfe07b2556c18f20ad19d61678f9e870319d41c04aab8aee2254550c8250b55252e09f812f03e116764a589170b3a3faa4a5cfad1f8e0b0c7d146ff8dfe30ca1efc3df214e498a227c0330cce138c2c384b124121aba210c421089d1b862168dcc893b117424e45e38dc22a844a585e31555252e4a58aaf0dc2444c5504a6f8b6646224a5c6e115421f048798aac9293073c82946e18dc22aac4a589490f8a1f1c55788b515591b863708a6f24e749cc0385275886626c2829c46920a510ae3d0842b0f5549ce23c81e3229a0832370d2730dc22ab2939c7c322ee2aba370c94b12921b82938c5bb0b5a06f2937c0df01ce00b2936c19717c707cc5f181f6a4d70d0c42e84d1238d47de20a91f6891718fc324848b046918162bd857d0c16183430243ef8ce60fba33dc67b097d473e36991cea4d3137c25743ef8b0e23dc1f7874090d321a40038738a1ff214483f886521fd15be27b856ea3df47bc11952679ce21bb473d5133994215346545097803e005c0544effa12e44cc17182cd1d153bce779803f00863bfa779cef300823f02932c15b02dd498e3948376a4c319ac119524f874e493a92fc26104654976424885724b7092c00482aaa4b318540fb52578882239a4acc3c912b115be33d86cc88e715bc2395129840e44a288fc5dd223d495609a81cb03e130de0dd8c370371494e17b8d008ddb056c2c3872902de1bb439f416d82b605b2928c22104460a6a927c53d0fc247343238376a49b3d9c79a83f11eb1127e22e849ea49707240c4844303d9492602d8031021a02128a9c6650d1213943564e91a2a63a4253bc5e714ed22e63aa90f088ab174c30e8455117247aa36fc6df0571491e2a4811a8937116424d522b8eca1d843308cfd24554916384850081a700e40eb80d2a48702cc06a4fbb9f563eec1358f98a2a7490c8a982d105a63aca8a9d2431d520b748a9524385be0b8416a8ea49d23490c7488e8d05c6454a748c2d91d21490e7d98e9505ae3f1a920cf1d1db6161c789523f8ebe0ee291ec3530b7e1c722d1c43317bd14be2d1852f1159157e07e855e81ff1c3407f459f91a2167a91dc0310cca2e1627184ae8e6f15cc39b41bf970a072c0df4c8f82d2163a5d0c16911cd24b60c887671ae522d63a18b208bfb17f42238439195917f663f8441191d167e0f581e90b4217f20e6d14b20f2073229bc82d0a6e22d42cf85388e9b1d342f2892c8d432e84350455f8402157a353c5db0d4d442e22f910a8c33173430c4db18bae36c2045c12b011506ae2ee81aa8bff15342ff4cf3888e0724076854f19e642946b252358baa15440769234a4731d242c952378bca1d2487e51b78a9e48cc8db523589863592919c54f245148c6362878a924f153c07685d51202130c4688d652296249a748c2db1d2148be03d8c048a67142437885328c9f193c39c408f86ae023a1e6c079079a06b2915c6bd0f1548a68a5907901da0fa60f581e90b4e0fa22e2c5c50789489e35f86b70cc146562bd9194993b153c64e5221832216f290fc09320b915662b1851c8733089c1cc4095812a418a07fc0ff0ab2150e2878542835306040d446198c321622129c25300e9487628785570a41486619e833f077d484e36484fca32f143c8cb520f81d646662879198a413226447241cd81da07342d385388aa7143c2a98c32a40b115c1aa4d65905a41e445a88d11aca14d265dccbb0fc633322fec5fd0c6114de4169079116a234429b51578a1e155c8ab51fd828204fc3924ac586be2b128fcc4710f7e0f12431c25700e91c464318711005947de20b8002a3e31e6c59091710f6d47ae0b4858ca3cb03340ec436381ca10cc1b151e3a2320fda8f0cbfb0f822ffa8efc2c91e6d477601a86710465164602a8590a3b71a0c25f51d9911221228eac07f080107460b881d0a2370d4488d4ba188822e828e8c35f0e16472e2b58720832b0dec0ca44cb84d246fa0ccc0eb20a9024604881990995235e83688d6a37701340bd4363846e0d8c18151b9846e4822873c55921cd46ae06d82f8a34b2e4c16782db1fd1101e0c0840703c9464e032802ca26345040ef511b85620be21c0c035046507460e883808c9f193c484510f8ad6149287fc3790c8208d2877c1c919e5436655c8237156d109e06881de832b118c2138194a1a71f844764d938892364a3f7c0a30fdd431e8ae8cd6a1870f541e58bec8f470cec09244678ede119c3d150b58ea64862858c55d2291428e3868542a09b15746234da1869a3682751c34d1d45))) (q (q (ReplayFast.packedGroup 6 0x6ec79d866f000e134c00f8f0709ea007c783800709a606ec79d866f101e21fc7a282bb25123cdc0278d0105b2090c79f8f310ca21dfc1408edf07163ccc39487391212244429e87e1113e141c78f84af000a00dc9318e3307464802140cd011e7e0104140487f85761a0427a8243009e4a22407c1bb1e76001c269801f1e0e09744078f3705b23cc414982871c663c7c01b805d1ada1ebc407c1bb1e7619bc00384d3003e13d4783473d808223da27ac4f50722010476f41bb800e134c00f8f0705761a0c843825d1e6a06ec71992251a4a0a2479f8f311e3e199434482d90d5a3cdc4718393070a14f43f08f451e661ca428341bb9e6a007c78382bb210e097400384d303763d141cb8393071a3b7c79b8f330066068c16c815b1e620a1c78f805d15ad06ee00f8f0700ae0aec843825d000e134c0dd8f1f050e0a2c9428f311e7e4a0c16c877f1e6e1ac41c888eb1dbe1fac01981a3253906ee336801f1e0e0aec843825d000e134c02e81bb1dbe00cc0d180870fca1fb446585911e660e1479b82d91e620a5479f877f212116460ad924e837719b400f8f070576421c12e800709a60e441c58f371e660b641d38f31052a3cfc3bf86892362463a003c01f1e0e06ec71980070e7a097414a82871e7e3c7c79a86650d12203c79d868300ae12fc2c085911e8a1dfc43f838b1e660e9c3a091cd0a7a242243fc0570d0616447a2877f097e29dc76f887f03462c2c2728f3d0a364a241c28f3302b6427a2c8c0570d0612fc2c08591071a3b7c79980330346056c932924f100d203e003801f1e0e1cf414a8f3f050e3c7c34481bb1c66017479a825d006e138c4078f451adb0e5c1c68edf1e66068c0ad8ad7810e493c3f2480f89c619943bf844f0d5e3b7c472838b11ba479c79944f587220e4c76f8f4509ea23da39ec1bb1c66007c78382bb210e3cec33780370e7a3cfc33e8d0104864a2402983931dbe3d1427a88088e7b007c783873d072e0e443d7473d837638cc00f8f070576421c79d84e3006e19bc0038edf05024a2473b923b09eb0e4c7a285871ad90a068438f3b0cde370c7a2858711ee22741f6928b0e81001e0dd8e33003e3c1c15d92851e624a0c16c8f37000e494c8438f3f1e760e4427182811dbe3cd40dc81a315ad001e00f8f071e620b6479b839104ba007c78392852506013c79882d91e6e0e4c7a2866d037638cc76f803309ea3cec8ed8581070a3ccc79a815b0e52068c0b78807101e493c0038f1f0e7a0a2c9434d6d9e6a42ac1c28f3289eb00cc00f8f071e620b6479b83931e8a19b479a838503461bb479941bb803e3c1c15d8049244a3cfc33281bb250a3cc494182d91e6e0e4c7a284f504ba0a2478f8f350d121dfc35588e30a7a470c75e8d59825630d227ac2bb07263d148438f3b070a0e447998edf1e6a08ae020858703c342ac40441bb803e3c1c15d92251e7e19940248d2505261a043418f451e76028c9448e77070a0e4494740a382763d0a00fc2d505923cc41708e7703c238cc09d80451ab235b48ef822905764a640dd8005008600fc1158f871dbe0e541c380e9252a3ccc00f80250e52342c7c7877f23d2134c2c984f50d6205ec471819b0362028c29e87e107be141c1d1869f1e3d47a600f9097014e0a340cd8f1f213f0e9c1ef4d0b853213dc84b41bb85aa0b2479882e11cee0784719813b008a0aec074851303763cfc14c8d0b212d06ee8ef82c903763b7c1ca9295070e3ccc11492990ce209ec3bf823310720fb48f444fb89a6425a0ddc22925320b240f08e3305c239dc16a8f310ce20aec0b181bb106620f429e88cb09f63e3c13d92a309a6427c35652a3a5464a6a952c01f01d14a8e1468f1f0d1204ec02280e9017e470c75e52a187460e0a94dc13b240701147a1d09701d113ee33882c905aa3cc41708e7703c238cc1149299037620ec44f813b008a0a6427d80a9011601a475e8f1f04c247bc38a8f4289f70b240f08e330ce208a426984f7095e4a6a0ddc13b008a08cc92f825d04f63c7c79f920300d20eec0c880a909f606ea94fc7a5018203a284fc6890d0e3c7c1888f429e731a241bdc05f06f50786114929904f2078494d803505920b54798867123ba20ec44f92691e7a2e1438c8f3e83c30b24950929f1e7207840d18f349a13056c6844f39a3be0b5416482e11cee4a8494f8051006a3cc43388229046620cc41c83ed25323ce41ca8f449e731f840cd83871e66427c2c0817b02b2493c9318f1f074a0c3479c509f8e52427a94fc2c905c239dc16a8f310ce2014401a82bb253e08ca950c2791e694a7e41d87eb253e02040858051186a146c75e81151e794a7e02d8ebd06e702fc1b9529d810e022402d810b186a3af294dcf871e254a6678682c91e694a269448e7f1cee0b3474352979e0e3c641668f0ea52b3d141648f929adb355c1648d6c9f0f3e1c1648f3a83c3078476f4f8f9e7e0b247c751dfa52a0b7c8ef52959e820b147bc52938d120dea948c5810e794a3e76f8f331e6a4a362c3803d2156357a692c0491a492cfe3578b3f010d46c68d886aea5171dfc79a5289a5123d041658f78a5130b8c1678f36a50f1dfc79f5285a50a0b6c1678f30a50b3d041608f54a50739e474382c31ced4a06080891aa27b1fdc06a48b1a27a123a1f4c8b110520fa2916d22d182549fe21887aaa4fb) (ReplayFast.packedGroup 6 0x3c437b88890ff9001e0518077000e0a04002801f01624a6478b801303723b6c1618f09006e19bc251808307123c2c0ad812f112e49a438c8f14825f04bc75c830f1e0a09b49274083895a49040ac84ad24823c7476d81a30cde166c1618f09113a0fb444b853d085e1d0439f8b030c8e0f2c1ea824915b20a3c7824013800e007c0588f17253200140518281070e0e5478e82bb05863c241678e73009a0dcc75c805b00263c2c394808301d2031438c8e288107013401b866f0216050c78a84df24d2227445083ed0fda020c042819b07b24a440bd4159806e23c2097c21d0172016c3e54013806e19bc251821d004a0564074812f02863ae478a80b900b6004c93440b18146001c14080b107220e4c7c88f6d006e3bb40d181b1070a3d820d8c66f0dd902c60518037050219bc00282cf05860e440588e7d1ce2068c1c9838524ce3a22058c2bb072200dc3378d0107260a541c28f491dc23d5c7a381a30dd9028e0038281000a0b3c16182bb014602c471a8e1f0db638fa058c2bb244a3db41c98f9107220e1477681e11ec1028e00f8e2f003e001c78b82bb000a0b0c78482cf1ce6028c27c8045027612b407480c50a39028e14c929a800f0a0433784a3000a0b3c36982c3003e0aec00384d309c61374051821d072235446a98f091ce638bc0d8804d01d230d484b8eb904ba29dc02f868904962104463929f1e3a1ca41c38f0a8147001c27184d30502001416782c3003e028c76d8e2b1dca39c477082930092380c09d80ad015230dc1c28ef1184601a40c785f31dc61dfc76e83c304de0e9c5f740a3800e137427184d3050212b42518005059e0b0c00f804101463c247398e2f253206c402280b11e160e2478e92410b361dfc12780ad015230dc03485f30a0e3c12127c2cf1ce638bc02282c31e120aec12e8a7710fe1a24337837a81630aec0ad8e2f008a08740748c350162425c75c825d14ee017c34487d9108e41ea0aac53d04ba29dc3448149874e0922051c00709c6134c1408005059e0b0c15d839302923d5c72080a31d11052600384e309a6001416782c30576052471c8f491cfa028e14980490145052614083850082001c26e84e309a619bc00282cf02aa093c70f8e8305260524056819b24cd093e3bf8587009e06c40f08e37052602a40568c3700d2063c85485e70a0e3c8a0f0c587008219bc0f041b18276050c71e41558b0e01043378005058607847a3400785020014161801f000e3c241c983911eae3b8427e8f48800f206c14080050da6087415d81b11ada013c6e1824307220e14328800711ee237405c8cf91ab21a2402f81551ec63dbc1d3826f1222093a0aac66f09460554020873d07de225c3bf87cb02b63d620aacee31dca1ca43bf815499f304ec03483bb04b602a40c8911c82ab1a241378154800f06c4140881b1ada0e141c88dc319f238e40038e4099f306c4140881b1ada0e446e18cf9101e356267cc81b036235b46e1828107220e14712830d19f238c47c18f63074a3dba718c81b036235b46e1828107220e14712866f000e1cf49268f59112e1f846844e259de2001c7724cf9903606c46b68dc305020e4418788dd00b6001405c8311061a00dc1c2866f094608747128f631ede3e540ad82830d0e33e2712c1b105020e141c8866f000e1cf49268f5921a6225a6b6c005050206c41678391072639c474484fd1cf9001e3bf83ef1c563b8c39480069ab33c9476e84fd1e5d23767638eb71d8213f63bf83ee8363007c14086a5103600141678e7311ba3c146a98d510cde12b418683111e223c6c6ac84af005e00dc0208e2f1db604ec03483bb015206c42f8869f070e44e42b184fc9ab31b4c464c8971192242a46ec01f11ba38bc407c271101d237600f8005059e39cc09d8f0d059e39cc0228689057609bc488907b10ff30d475c481b850219bc00282cf003e0aec12e881b005e00dc02088dd14ee1a2443f8e731c5e3b6c09d9299186a3ae483d884911961abc3bf83951e3921fe46e8a770d12097433782cf05860a4c1c98e3910fe390483d877f2361237612e866f059e0b0c7848e3507260a2446e8f571e423d243bf8689236241ea40dc281000a0b0c00f8d590c8e1a2440d8f091e420a241c98f491c4a38d240dcd590d12191c140801f14ee206c1438f250726001c797481b803e001416182cf0502356440d868914ee016c323825d0cde4a6425788a10fda021c0d18edb072a001c78e481b8d1238c46b6868905760a1c73a881b1d7538c63238f0911ba21fc1c98f491c4b001c7ab4d6d9d720c3c7824d598cde35644728899095d356612e866f0d592b5e1438f250efe0e4c7974a7794ee38c41438e2e94ef0a341498f04922319bc8d948f7808a04ec61a48dd85763c2473c8ebf0092356243fc2bb1c5e38d470f8e251037013c1b94281800a0b0c166801f252e3d2c140825d05260a541438e3b1eee3c9c407c68909c619bc27ad1b30a310a0600f92972512013c00282cd05863d2c15d8d011b863ddc1408ee71eca3df415d877f09ea0fbe02083ee8a0f09bc6054281859a0b0c7a58dc31efa0aec0278d011eee0e2c7b28f5b050213d626984e3014638ea140c77f059a0b0c7a5866f05021ac4354826f0d0e3c9c1888f7a85031ca43bf866f0377239446e8738800f1dfc33782830e72206c35840059e6a)) (q (ReplayFast.packedGroup 6 0x1cc40604765818a079c060876515de1f0c398c5670981143606084ad1a5603140f380c10eca1cc42868b4c8ecb45340604731818a079c06087310a1a2bba398c0c503ce03043988c4d0a1b1f0c28647318c3a05a4398807b09be01fc1df876500c21d8a3b2c0c503ce03043e183d7151a15cc1b684d5165a40242088b9f090a239a398c0c503ce030439885490eca01843e183d7208630b421484d48ecb18e40604731818a0f7e0b4861d0bb60f7c8bc87810ef6069472691ea87bf229445586b30fb621d2062c0c107be1cc43b1820303fa08040018aed16962a2c5ea8c3f0bba01ec82285670b5a178462581690eca31142a684c301e612b4292851d018a03a4022804d1c5903ce30e85dd01e649e23b2c61d15ca143c2568d030b1630aa3b1c07101811cde10087368e7f065c3b3874e87bf0f7c398c8bb01811b0e2b98f0087bf03045ce83df02b2312a1efc1e718a603043618b4b07be453457646c3800603043618d5b15d91b0e2c080c103361436030807087bf18740b4844124ae12241ef44f581da153426181810d86447a260c0c12292018431c4453841a01c21e6c22304420a72127ca6f22f507ae30e8ad083cf03040a1918883c30f7c244815483770f2454141b1838a17020b7c1c50a1a22140f3412781c619ea060c1bb09ea0f342178453024e0f3421784f508a6432c0dd816f0e7a0814398824f01821eac3088545036215242a784cd188a1f0462341b1879a13d422981bb230605bc39e81fb0362062426081e1038a081439891610236234422181ea8983114c0b7915d037613d48ce4453a1e60f3639f81ba824f467c09341bb879a460c2298c4f079a13d46288763183a1d7c311816f18521e6422287651736062421781c922ba31242bb85d11c0e06ec833861d105220ac41886030fba24c428484c10f6a1bc42978c430aae14fa3b2c3cd02de1b1e0fd849e879b13d44e989d102de000c61283cd182e1b1c1ac922b0e021c723b1c4f502de076c0018c2511b21b1c1e6459f81da48d4919859e8e871d945ed449f86ba127a0b7c4f502de000c61287431b9a2d223a1c16f0e7f000c27a87c5184a37345a641b189ea06c45ce416f88f205bc39ec42f1c0d1cc63e48a8c8ddb10bc89b46a98bca1d2404b44fd840a297a27ac4fd0e1613d22cdd081046113d627a87c70a021e6c3dd84352036307c23c859b22c645dc6158b9d0392062408d8b4b0a920a142f3c3590e41166e27a859b16421d5462587c709f9166e3b1859b109e273c4e688b48b371d244e789cd0e85163e1e4858e89eb45dc27a458f8306141e44a90b317c100de01b8b8489eb2e6c3cd84f50ec642fc832874b086a2bac5a4884f189218745438ba089eb13d48c444fda226000a27ad16318522e6c3b78c1d0886313c5a484fb189213f427a9113050913f657583d107bd13ee3aa8b2089eb2d243b78c1d0b8e16cc5cd916318524574624861d2226000c8fb88fd02c6308c0de809d042511ae3b1846a89bb22c488f44619fb609dc7e841e583ca23442d0863087df123c487904687bf07142e98c8e879b0a145a441eba0f230b45ca8449246607ac9078c2686f7176414cc18307990a06230910b015e1854810424f93b61f044eb41e1a3362d22060c0c113a90756014802b03aa46520ddc209169106c65cf87c1173505be45c806082b3159c8a441558c3a2e820a1c5b32089049e60f87c1184103064e887c113b1020e0e2858e803f15240934007891e42748b04005803e001404182c31e120d7c00340b18f021ac2003c01f000a0b3c0418e73000e3c4c0289299252e354c6a882bb016203a406087a50efa3c72097c68904de0dea058c2bb003e0014041929705863c241678e732532001c78980b100a2354c6a880e901823c2c369812f072a3c74336872911ea1ce2097c7a5073d02c628d8387071202c478b8edb044e3c5402884a71aa635441b980e91d72342c0608e2f03721cc40d181151252295a058c51b1e2a0e2478e866d070e014436980e90dca23cc67b890d01621ce412e82830c8e38bc27d86a881631ac435584e50d0a1a247178a7719f23c12041c007000a0b3c16182bb0162020c7a78e811ed20e4c7c486db1f0a1dfc1c88ee9070a3d740ad87290cda04bc4348376825f0e941d38f7f061a3ca2041c0b1000a0b3c161801f0576015c8438391072609741c280831cf23d247ab8ee11e8e056c28d8f51025e3d4c14b828b1c6a3c840d180330b2201743f28807010e05bc269858123b504be0ad87290cda09743bf812f1c6a0a247908689074e1aac1bb909511c904be3bf812e81070aec3418385210e09741c98391059e349414a82870106055428d8e1f1cfa3a147448e711cf6050c73a41559f163dac7af8f8d1c8a3bac7958143874e1dfc0d1815b07bd020e15d9087050e0a543418d25070a09741c983910da6020c7768f911ec238fc7b68f2d0cda164447786e481070aec84382870d0634941c2825d072619940418a7715ae3cbc791812f89ca1ac439481ba8107199412e8689010638e47208e370efe055454240838106454a058c007000a0b0c16682bb25123dcc7a58f650d06421c692825d052a0a1c71d8f771e4e1a2402e851b1eea13948a988e311d614f43f5824d074e3d6c1c58ee7034600cc04340a38d0e13d2041c8e30a7a1462009c68d0a5a) (ReplayFast.packedGroup 6 0x266c0bb87c322c626ba104c02b2306265a00ec5e9094e007425480231cd222ac2b684ff0416082405241ff8d8611e4106906a83db07140f441e588921d7c1ff906683ab10948b6417790da05da0bcc16912b105de68b849b02ee26ac01581ab13fd05de4a8817712da28fc041854f01da06044c481c502f246420bbc02b13fe020c014802302ee042424d89ab03aa460c10941d5947e262430d89510a9e03b476281d5124e158c51041d592a2153c076898903aa1bc40e285a10b4e06246b289eb03d2119c3d98a4a83ab186c0e2854f01da14dc0e681e482ef00ac4ff8177110628fa0bbc02b13fe05dc8b18a4a82ef00ac4ff8d350f8a285a015c02b03aa21b4041817703da25b44c481ff1496417c83c88d1107e126c51f41ff83c616520f6cd5b147e07b40ff89eb08b6292c4c4861b22ba28dc2e68cf3118d07fe6ad8a3f0392110c0c4811b22ba28da0bbc1d5005621b44d586c7005621b40ea808312da0a044f5817708b2262410181ff147e25442a788a1220a275a140c86d0056020c0ea8989085e127410181ff147e254430d854f114222dc4eb89bd08ba0d820f6c54f0a96254466f8a2083cf186c568402b83da126c0158969130a075404184a7003a12ac0148d17129e2fe40748ce10ab210c43d78549143e01ec3aa83df146500ae68b81d50056444c4a9402b8502186c2eb81ed03aa020c2a7863111a241e43e085af005625c4886845b11ee255a015c61b0bae153c31888d521ba234c35988d120f2228444e802b13b628ec0f38b8a8057007401580290046443422d899f20e6264a2d7c61b0bae153c31888d120f20f8c2ed88a1113a197c2d78875221a276c452c755171521d60a889ae8bb70f8c4b8862b221a0542140c1d50f82444c4c641ed83da21d40ea41ed9222126c1408985038e253c0ea8083094e12ac4d180ed0b2a291c877882b114e15645fc8a1f1a36176c897843103da23d44dd428183aa020c1408911114a10d45fc91051a3522962a785d707c624dc30d863111a248a445288f0926f0f8c45287c113190a060ea8943126e07ec14089538f82254a4a1c3e303c61f04452895292231b1c0ea48f784aa257444e894291eb48144f348f18f8226ba472c81b018107560ea84a70956156246ec7c3148d1ee60fc818d20c1197e32e865f0cb219543dc45ff83f249f22fac3d700f6399a0eac49b03a90f9e2b580e50a4907560ea886d07ce075443680830bfe231c04181d50c42197432f86590caa1f1c3e18a1f1346291c2ed84c3039242648c489e70b661d5c0c485f510561f742bb8a330f731d543b245ff91ba1f1c3e18a1f1346291c3cd85db0986153421c81c901da07a43dc87570ede34542ff48dd947e26ac510854f0872167a463cd1712a10f9e1f38a3f116345dc64343e78f8e1f0c8bb8a4683ab21b40ea849b07cd22ae25384a9115507561f181d4915717a42b6921283ab18ac3cd917703a914e6468914b0a7122963cd862b03a922860e3861b2322034420b8f02913b07246db48978182344c77f487f823230ea421c843187121d6102872690db168c427cd1b17f1211e2d180c0907f33948c845958f3618ac1f181d488ab129c8c58a3283571e840d5408392fe020c504845512c6129c24d8a270bb21f143e3861b145e28ac8c58ce5144a461c0b488d311aa244c86e90cd12b227d441f89de8937159c670445588aa453451344558106282422a8a2b0f8a4194517445581061f1c50441ab8c5a073c8ca408381061e848798a2b0356258c22a89df07a2165451288470e6a126c5138627232a25fc0e791351339211e72480828b2b355404144558842020a0d5c083235a28bc8798a2b1ab61f0451340838936289c3138083145e2b9c0a8c79b03a9020e8798a2b0936289c6ad89630bbe11544ef818307a210bc3ad802b0cba0e0c4fa801d0c4611144bf85950106267410181511cd228940bd8a1d03561cd41ce449ba1e628ac889884688ab11544278a2688ab356c4b189f521e628ac4bf8869144a10bc22d8a2f08aa2674101849a90d3129c695484fa1e6116c51787c11455211e3e08a2e9037477c94b4595894e058c0b485951449201e30686070b911fb62ea886c8f931b443d2c6710dce42048d7477b9d1e3a6c1648eac8df7105c21346f98df2191437d4765a1ee4344253866080271b440094763863e1262398c6d3131d1c9e21791208c9f0f241e58aec8abf17fc12a452b820e4662286c261201513ae3a287268983496c93c86730c9d079e39a925a82ef10bc24d415f8ede47e207bc17717ad03160c680fb03e1030606080c501ee1f0c0018d5b0e6103de06080f703ce2f5462040f7818a079c27587c3169a030406281e709d603dc3e18c470aba18d42d690b1189a27644ed84c107ae066c3b1850d151a157c5cf89c124f644d46108c2d0e6a057a286c4790336042c03d820d208630b42878d0289d71dec260c0f7018a079c2868aef09d61f0c260450d818a079c06085ed1ab618d400187c3209913ae29580c0835301ec2ed818109d61e0427a40f781821d940cd87310352153428684c3018a176c3b2807b09d222ac3ed81e701821f0c1eb8b4d07be069407b8c4c8353079c3e48a8d169a1d9428680c50bb603042b99149189a18740b49279117e1f6c3d281a9165a2e7a3e4c0c50f861e963b2877b8336))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc0408a5100b610b468e820d01ce0402006cda904e600046c885791a0e00ec169822d106620ec41a87e10fee1fac42d804b00e6338c08c82a309a600346dc867b00aa02d469d400d807608b441d87eb113e1fdc41987e1001a02d60d1808100120352006c41119ba15d469d80d9072a0e1c6e28dad001a357c6df400d89b213842c180d50012003405a808124c607740d083ab15410a8e08c8089010a068c0058d3b072a0e1c6e28dad24c60f241a040739b52341c169822905220bf41df404b9a0e00ec6d4827305a608b441c88731b7a01cc6de8da904e608a42bc857f0b6e16e42d6819b0096338c15181a31a760e540bd8dc50f1e01543bf8db90a0604c62718c028097066c68380011b22088c307860b0af615e42bf806905f20c546dc804b005a032c098851f0bc613cc08e8dba862b19ac683803b04e60b4c116883b113e12ca17cc1c11a7619ac01d827305a608b441a885b107a232c41d87f7000236440b486631a3a0ca46e086870d560f5c1a1411185fa0302043cdbd00e71e0424683e0808f15e4028867b0a36134c021cdbb023e0222000c63d0002010c1898261008e341c03983a71b5a089c0218705000215f41d1857f07060fec6d98245045236a414d82d105f60efa021c375000201cc1d38dad0afa0e8c2bf838307f636cc1f188391102010c6d4848705a21072021c26106ea021c6dc80431a3a47bc6e08315000101ce1ba88330a7a00041308249048e1a3402f8dc106563472023cd57022209841ba883b106614f43f080871b720be4208822900e615fc1d080470af21b6a039c22904c20dd4419853d0fc220ec0438db902220be416e83ed1b5a0e3c69d81d7091201ca1f6c411048a183c30685790afe16e42dd8371078610341f68d3b008e05ec0da8d5687db10442bf816313290be66d98d57113e070469d82f9071220246e242f99b5a0e9c0ad83770c8e09220e0c5790afe011c36d411186ea021c6dc883b0fee20e41f6800104c20914671805d107e044469d81c1072a0e1c6e28dad0e5216120e0cce3107e033402182291b660b740e08313248634720e0c2f91aed021e41d87eb010e341c421883d119609842bc8779109e338c8ac84f31b7a271c34481c11b89213e01d800104c215e42bf805d107e04440408d3b033605ea41fc10d107d210e0008261009601546718d3b00ba068c088856d107f046468e83131b511de604386ff8c161482043c83d119620ec3f582610af2014437f8dbd22b219ec67184d3006a01740438209033618e469d46ff8af2014434486ad0d56134c3bf89c71b890dd631e83748003000431ec6711b7d00060008841106a0dd692f802f006a00fc6718d3b0dfe355a000cdb5075a09842bc83750fc220cc000918f049a36f431e925f008600d46dc915919c5000613085790002017492f926119c619dc6de91591b710dd66da83ad04c209241ba8db31b6a0eb413086470ef236b41bb800b048d1de62dc85bb048a0f142be857f08520e0a1bacdb5075a16e42dd8245078a0984307860d0afa15fc208840b070636b412483e50c8e0dd2382c0450af615fc05f91928dff15e42bf86db836a05ea361c6c31b160b346ba46c385be0b146df46398af215fc8dd46379a86068c678411184c600d40d18d6b24bd004e08880128bdf16443f245e9857e3aca2edc5db0bd23a641668ea48bd30b8c1678fea8bb73aa47f782cb202d16be8d28b9305823fca2d3d1a5201916962d282d305b60b047d445a58b4a3a5415e8ea08b4b0b0c16a8e8a8b430b4c16d8d8a8b3f020c10942038462080c81a401380be02cc009452f8b4a14ba2cac46123e1059e02181668adb00c48f945378a9a167a129c09304a514562e992788a1b118445a44b78586473a24ec5d324b5126e28a86fe88cf0bcc36d446199da007222dc4411b25116691385630e3e147425b85be8893154c382850f20aa2b9429084b9096e30d42a2927e8887186c421442784b20f12212c419084d108e0228c3487ff3a441efc30301810d3602280c3027a03a2140c485068508260d1808682cf19dc0b38230840719c481f41ab840606ac7dd826704de3ec2101c20308c209cc13d8fd484073e647cb827f1f3906ae12f82650a1905de33891ae82a30d348dc40e193c2278c3e287c718ea22d4639402b8b8617ba00ec0e1093600ac00e87a102ee054421282030356274a101c01d02ee00ac24d80e102a246b40fe87c113b507f621287a1035734842114151941e458c50d40e18576213a015c49b0055020e31c86350bda0832015c17700561f1c46e402ba2c6007607081e302ee00ac00e89f1010627f431387c302a2280a041c02b003a27c43e38176803b05dc015801d13fa1f048898a02803b459c00e80e102ee00ac0418d5b13e625142a681a912bd03860158209050206ac4fe80e113e2080c03840e181c200ac0d5828113fa05dc10481fd12ee257c57389f107ae18b4255857b10d21e6c3e689f90c2e277430e8169038641cc3bc8a8283fb1f0c50141ab83560822070c2090c5a05dc3ba818d03fa0f7c1ff85ed187a03821ffc3df041207f469a828102ee237450743dfa2ee08220fec209050200ac4fe85ed03fa18dc0158a0302ee356c3e189f085030a0410443618eb6060c86f428182ee1dd445881770f8200ac0d5910d1405082601589970412) (ReplayFast.packedGroup 6 0x10e13f834280671ca468483791a92004413f86870cce1dfc0b9403180660a2c0184033a41a00c66cd83931b4d008625680cd0085003619383c0800315e40008d75008e0084006922522b20bdc1c98391070a36e46838dbf1b8a36bc69d8dad0ce64a32006cdbd001a36e433480011aea011c1c98dc507220e146d78d3b045636b2006cdbd000235d40108049008e00346d482210af216e42dd85ad20ea1a0c2798dbb00660bdc3828243072634741c28289014237143c78117006100ce2bc80011aea41d401084f30dfd00c66d78dad078636443bf83a7152500866d780311b7a338c0008d75008e0e4469d81a30b5a16ec0de800d1b5209f42bc85b9072637143c7877f162a2b742c382371b722bb483a80211a0e0b6c6df403199c600046ba8047072234ec0d185ad0b7606f40068da904fa182c2bc80331a0e00c41458ad9072637142c38db900a741d427885208063364402e8031001a36a408c827d034602043f2800d1b5209f402380011aea0e142c88dac806700046ba8ce3001a36a413e80470b7216ec2d682f724a60e4414583851a7606f46c883c31b5a00cc0d1859100ba0e9c3f2886f15c2020419e83da808f18343d5403f846e0302010c5b70b5a140c28d8504801b00046ba802105e218343d68daf001a338c0008d7500420bcc683803105e236cc15d85bb0b5a0e5c69d81bd03ae068c86c838d04da36b46c8816d061e202c68e87f5021a00fa010c00d19c600046ba860f0c1a16ec2d68021072e1a0469d804704860e4c6e180151b66341c1c681d71b5a10346d781bd03462ae455b8abb04da0a0c20983e51b2236f455e8db508ae4832023c00d19c600046ba8021072e34ec019825d050e0a546c88daf1b7a017434480471b72138c10487e50a7a09341d3838d1b59011e02e80011aea0e5c69d80330af241d4269838d041217bc6d64021801a00046ba85790b6e16b46e28021008e097414382951b2236bc6de86670efe014c83a85050722146c6d98dbf1a0e0b8c06040539b7a1a24671805d000235d46dc84e30d5e238c29e824d074e0e2c6d64047800235d40298dc519c616dc2dc85ad210e090c6dc8daf0cfa36f43c785030efe0a0c09840219b5e00346718d3b006600046ba85790b7616b40d181bd0042097414382951b2236f402e86890cce1dfc2278db920ea134c59f4021801a338c0d180011aea08842bc90871b72161c56c826d050636446de867d0d2e0082006c0011aea08843058293001a1c1402390870a45011e00680011aea01541898db51a7608843828d071b5e183c30685b90b760bc46d9840b03ae011c1c68dad07820e941f28b4e808f00040238d7480ab00046ba800d00ca0a4c099867f1aad00360008d750c1a0034025c39707221eb2023c60d05e21eb2006cd1d1b5e00046ba80490442183c305857b0afe16e42dd8d3b001a0aec17982f11a0e032c6d980b30072075c016805900d2364410d8047071a0f0c6d683a702b625d43e987f301ad011e30687ac801b34ec68e8daf000235d402482930442183c305857b0af215fc2db85b90b7616b46929225210e1a046de8db91b8a1e3c2c3877f181609bc6c880690622003401685471af20c340658ccb027207dc2f180ed179500fe05980d280431c54302400d8af615fc1118069005a183c30583bb014a04cc06540019b5e00346d980011b520b441398021106a216c6d48db3090e0d0a010c0011b5209cc0068db305a218f4117400186ba00346d980011b220c346da847b0c1e183420585bb061e07dc68e85b70c160c442a38dc10b721efc54480210f662eea010c5fd088e355c29680ed1b76052c553400d80023644307860d0b7216ec006802105ea00fc1c3804d1b5a0dcc3df830d1b6a0f0420781f7074a1a841ae8d98807f355c00680210002364430785bb0b5a04fc24a830f061a07dc1068213037a01a4022828d17aa02a2010c00d00023644683803b007e338c13c80211b7a498441d87eb008e34ec0d1856d0095011e6de8ce3008e012e1878d1c808f15e42bf92490ada138c0cd8db900aa05ea010c03f19c609e4683803b001a00046c885790b7216ec147830f1a3a016c05980470ada066c0d18d3b070e0084906830d0781011e10c87e50fce20d411983810c8637143e58389072a36b40ad8d3a807f15e401f827b1b7a4564021c60b0a4500fe683860b0af200fc6de91590a4500fe0008d91001a0c446e0803b0cd64984343883d11960a7a006cd571b5200340218047038234ec01f82730af208b441e88cb009601b46de915902ce36e2036c2730161012e0e08d3b007e09cc116883910e600046c88069008a04e426980a9014e0a440cd8086808700346d48ce3008e010c6de804b09c613946dc851b1b75012e01a8273045a20ec3f580011b22351c0258dc106523472023c2d51b7d010e671803504e600046c882230af615fc116883b113e1fac023804b1a3a01b405f802d009a34ec03981a3008501ce2bd857f044601b405f802d009a34ec34b8dbf0ce2146c1948db90c0a12c433c85871b89012e02d81130109011e671803504e608b441d87eb000236440238d3b0c72066c6df87c91b820ca40a28d1c808f338c01a8273045a20ec3f580011b22088c2dd85ad02c6068c0de80471b72012c0898d1d065237043e48dbe8097137c6dd81410af6)) (q (ReplayFast.packedGroup 6 0x4452006c5f321f9002e19b800b0022003406683de80231684005c00b00220cdc38e4011819a182c008852280631b4417740118c1615e4029400b8022002c1918000804309ac8de401180660044018802100720aec6bd8d2304be043c1f5822c807300c40058001063a365a010c0210067002c00082250dba00e40188d3f1bd200cc6f2803b1bc20e141c98323063a374c6f88d231b2e056c1d8826b237a426c931403b806200cc6f28d3f0016000419b857908220b5c0eb847d00760c8c0018d23092e043c27e8060807708942be857b048216fa019c00b06420002018c00b00020c840058001044a00c42be857b00661a042df40398afa15ec348867d0cc100ce2dc85bb00160004018803305ae0b6c01d8245078a099c19b85ad091a1e3401c8e051be612643be83ad18c900e619183850b7216b43c685bb048a0f1410d8e091a5a352c70c8ddd075a4714059805f00721df40ad89e91c1d00ee18e8da4806700c4005800100660bac06040338016000418e80310016000436e82250afa15ec0198661047a090433e803b077d00ce01980c100160ac4000403380160004190800b00020c8c34886850ca200c4112860f0afa15ec2bf85b90b760f140fb8383006608dc85680431b2a366c6cf83a507ca3052021c57d0afe0e0c02183ad026d010e6ea8df31a860e9c0eb8b3c806715f42bf85b90b760f141c1839d0e6a00ec0058001077e08fc02183bf044a15ec2bf803305661f42021c57d0afe16e42dd83c5070636546cd8d9f074a0f945f3403b84ce09fc6d140338b76183c0fb857904962104422853d0fe221cc42c803309020eb41a08b2f17d60f6c8418b86806737cc6a187df1a5100c619b80cd00420c0c21980218016000436e8225007600c41cf831d00660cdc2d0802080630ff4018403b8016000436e8225066e0e8418e803300420b4c16b8d7e806715f42bd912c806315f42bf85b90b760e0c18e83210789008614e81ab077d002e00582c1054a0cdc0668021070a0442008c03b007234da005c00b1a7a0044010c2c1054a0cdc066803080230a9405b82c100220e4c6e98ddf006600846eb4033807215e483a84d3006603543f98cf70fd2010c673827d03460222021c4d30af245646ed827f0efe1ac2019c11d023237642798ce68017002c0668411054a0b0419b803185fe0302005c00b04520b041528011866e0334088400b80160b046bf800d88660302005c0550022002c01883f106e216e42dd8043008e003416080b7054a0874066803300b201a41938d4319e218dc01c815b04fa15b43f290a100da1f2a023c10f058202dc6a68039008e0aac89e8854808f1b4c70b40438022002c01883f100860ca41928e0c80870fc469883271a51002e02a83710b7216ec1e18011008e099c1d380730086219c931800b02b6091c6a58841101a1cc2021c84510a6010c322898e80e70e9c133822100620fc41f982c1054a0cdc066860f0c1615ec2bc857f0b6e01cc04083931be60bfc59e83bf1836170411d832b15c2032c129802c81030e9c6a78e1902b61cc4428886509a20ddc323804280e738041c98e1c808f011c6d282c10cda29e2008c055058202dc36b91c910a2215c268869b002201cc0238dcf1b4901ce13383a70d1a0922021c267029100463788011048201cc34b80810726010c05b82c12392215c34d86d71c2a373c7094043816e0b048e490a110b2010a040c0b70582472485088591bee010e246804280e7088415286048023004405b82c12392215442886d7077e421c13f827d00e648940108cf480e702dc10e8d491bee384401c815b0726020470a401184ba0a2c11b828924e200441c9887f19dd004616080b72392428442c807310a21b5c10e85b90b5a1e3c327801110fe33fa008c8650e52498c008815b1a92199c48240738af201840218d6880ab0b0405b80551af601cc36b91c910ae1a6c6f083931be2373c6f640818e52219425186730fb22384342891c80e700c41f88de5064e37ba036c64b055501566bd803107e20f8c1b882c1016e16e42dd83c31b2e379402a91ff1bd901566f082c1016e215442b87fb11123574248805508ee1ec40368def0dae1a3437a406d844215f42bd90ad0482030202ac1e303de348c087805f01dd00c616080b7006201546bd8d3f1bc20e4c0368df080ab00c416080b7007601540ad8d3e80ab122c87f82ac8067088c307860b0af615fc34e832904b6032c2764031858202dc152821d019a183c305857b0afe00c4039883300aa020401c815b006634241bc88ed0c9a19241d183a7074a0ab442887d300b2011c111869d0652096c0658327005a08ec6c14081858202dc0188073106601546a08d37072600cc6a7872919f6474c69c83271a8501ce85082a6806300c416080b71a9a38040ad80731b1e015441990a10fc20ab4324837880e70b0405b83931c3a01b6684803390ce214c1534031858202dc066860b0af2472442890a120fe216424680330062015469b802100a6351202ac03b04e608b2018c86520fe0b0405b821d0072056c68488ed06f20e8c1d383a50c82193411a87d300b200c412e920d008f366c6d383931ae100c673280311a3235c41928d8280670b0405b91c921422164246804310a2219483f86d7043a00cc6a48df71c2a00e40ad839306f2361c3208273207d) (ReplayFast.packedGroup 6 0x15121b7c46f032e074c5ea8c9f16062cb42f1807b0ace14ac8228ca70b66153400790b901590af60e9809919622f5464f8b03165a178c63082bd062b44fc64042bd93961f6c4918811210a0f4465987590c46177c15e87990f6a1bc418a80c106c30d4c5c588af0e390c564e58813122620442ef82f90bee0d84295836e856f48f41158633132102660e98099062a02640e982b6813345dc0e98099073b0adc18ac3150f860b1c66b431599aa1f1466c409983a61c2c8e885e3073a458c84c8315013203843e38bc919221054200882f00f201ec19b8c091a3e32f218ac3151625026604c8cd4873b074c04c8cae87270634365438f838e10540ef4383a28207621c0c419018100ee01d8e6886ef1f0c58b436f8986329a070c0e118e10bf62b08722840b2524060408f846e023c8d541d3a30643cc39e809903a6356c66a8c91146628c40fd8205085e2f242f187ab04120dbc6648cbd1b620ddc0c4875b0abd074e17e807121e6074a1bbc1db18e1074e04c8b1316f228cc51882fd19aa01541bb8cbd0ac61c9c2f1844919920e0460483d900f2074c24f8bc887031b241b583b686ef026417e84d30e4e0ddc664850f0aae0d7406c437781322c4c2f18cd503522f241bac42f06510bf621784d5085e026417e832917910dbe04c842f146228cc3d5879d0f3e489c1ae83b68413155c572913b04110bf60f18229041d0366392851d01b21482099c1d9229e04a204cc157013218bc099911316f904ce879813285b303f400e421d8c5a24b431481be83eb2d0c08081f482f714e40214157843a05ec16c815682a706342b583e701ca07e40a942d9a2ee0b643e28461058e28e417b42d9a2ee282c23082f705b1055e0bd821d02ad054e1b4906102a60bf20abc1570c5e0c9659089b123120e548e882131845055e16385f308c2206450587c51471054e0ab815322b20c8c38f42bd888a10dc659421d82f6087415e42fda0ea0bf210ed1130d8e0d7430d90f308c208a42f181db043a20a483c891311a20be402180c1086249fc308879f0f3a0c9422c83418442089417d4325997e1f04660421d843a0c9412a8404864b31cc12a8bca85f3071c37d417b857a0c940bd870b05f247448c489b10a02178c2e1915708660304450854f19961f1c653417b858e0be42d1874b01821e9c30883410bc622842a485510a9e14742908051004a30d40bd919919761f14653434185ae1b14093432586ba08a421783250653117489b43258c5e083c250430381d6246a175c76708c245cc275874b0b6a35cc17542f996060be43e3830316290c5658a87c716050c0e4b2850c81c3038463042f9962e1f14581409996ca1f145be89810f8e14345bd4093a1ca3a8c1be809901264a0217bc5f310310bc60738daa824f15ac47481270a390bbe2a3801c85d724a43c542c785b21f1416342d999621f0465942d786be30ba169c0dd23010b464a48c4a858f32cc3e38cd8857f03440ec42bd857a0afc163913f19021f1c64942c7835e27dc2868c94857f0af421791831362325215ec7c50f820af464081af19610af68c190f3192506a62a681a8856706446be42ad84be3f62155ccfd012d0a9e116922c85471f143e38a48853f26d44df87c5137102160428ff30ef60b1c7de4249a3c22ff2116c7c70f863042114c36f045a092421882ff05f61ebc1108727028208a40968721026e1c0485a4249885e092214ac139094104de255813684930dbc1248c2e84b70e5c3d7424984b6088420f82491a02346c149c6b907b90a2610d832e84b708b41b7824c84a712a4255853f00390936060859d049a094c15f82d91f51094e7d982cd1f3d09362ce891705be3612124c36f045a075e0eb80c0848f030c120c6df0f5508b6116836f230615ac0648721211e23a211ec0c3057108d61908498845f1f045d8422d88620dbc24c8321239508ae39086910e4908a60a091fd0d221c8209bc4a9026e007210ecbcd0f822f2a10dc70d003a16fa10cc74b0925082630884cd0a89075e2ed81d704120b042f4420983ae3ff416b8ea083af0b6416d82c31d39052e2b88144826f15842a04111829604447d54131826204da0e0c00503ae07047aa41d7800a3d020e0c2bd1e3102c62d280b0835706440de85b3078106862d785a682e7013c61a416d888e05520b3c0450b3102c6058816705c219d20b3ce8d05923a6209bc1371f5d052e6888fa105863ef20a4c7990392111c5a2905e828b26443664025804a00640744137a03e0b247f6413396f61f045bc413182623f2c15e900082630b0c5cc411d854a478a08bc7c116b504466828fe881b3014433d40d78e1a468a06ac7c11651034e3e08a9c819706042ec8442812b063c04a40b58f4210a438840b3895a1862058c5a51f663fbc1638ea8814f44c424740a191521092044cc59174e10dc5d74087810e02247d282cf1d25022617082c91d3d021e75a8fcb058e4002040cb2f07aa2d52036c06d15a60202042c77b059e0b847d0408187a60f1c57a40738bba229c86e8e5d09d100f6337803d095d01b60368ad515a62b72036c06d17d20f445fe406d87922b4c5f740618f66120c6334059800a3a1c7a082c71e31015622884d70b9a174c58c40538c2212ea023d0590087186c480403b88e6083201cc2fb0b3a0302019c33f200d00462aa850f172e))) (q (q (ReplayFast.packedGroup 6 0x104420a8e6d1935036e02a800718f6336c2e6861d227e326c0e3843701b62f4c82381891052110c48981df019a15245248a4b035f0d7c0a6c8e901f308ac308851101eb42d43d340db800e015463d8c9b0b1e2c740e38a49149607e404680fb06be1524838814d158d021e2f987430e96168c4608b41010d02c607c80f501b608fc88d40278c22049a003c055000e087c0d785f30b0211e43a585a311822d0410c9173050a1b1435e84770d42009a043cf010aba1c6487b801d01620aaa013c4610f4e43e4308802700360884112812701d2021a14fd04703e3243c10641e182d207820bcc5cd0c3a18c4300876b11a61cd4256891307d5001e02a821f03e202d488b861d000e1f1446090510ec22d042f991730e960efc0bc829f13ca279c40c429f88f20f1c4dd829f12510efe21f843b18ad05e623c8b410b460a1406884192432029c0e389fb13fa2062003c1f108f22d042d1828501a2106446086c5243202d42f99173222e18740bc83f3000e0f1c5fb83e71809001e0f885f322e602d446086c508f22d042d182850832034430e9117243205e41f983bf000d0fce62d8c6907cf071c2a88ac6800f18740538007038e154464543bf918241443b080b50e9610dc5018a01125105e66088c79193210dc1e38178876b086c255892f00390dbe1708e7e83e311e45a085a3050a17cc2c081f1168245cc2d184611032009c00d8221044a250449c80e9078e02120f8c8c10d8a06340fc80fb03e2184c093421f91760efa0ddc33f014d05e60e380a682bb188c2e985770376060c0bc83c90ebe10fc1b788111026437486f84a30ce621ac84286b3247e087c0ae83b4877f015489f83e70f8a0efa1f8c6150f3a07c449485b50b8e1e221dfc3bf0e9625a44b390fa87cf0efc3a5897112de43ea1dfc3bf0f8a0f9a1f5c7a70f5e184420883ea87cf0bac1f343ed8e6a2f921f3c5d30c3a1d2c7dc87a70f5e184420883ed18b62fc42c58879095a156463443bf877e0bac1f343ed82d206ec0c1817907921cd41b788130f4e12b4489861107d7479429143e788f21d2c2d18fb920920a141f38c5717da10ec44a83d3067222a21f3c1790b1e10fc86e83e717e90efe64c81c7082a163c2e08c790e6a1d9c1df43e7911e08321d2d10307490efe3978fb9077d0f9683a852487c3314419c8c10878b0f241e38ade85b334cc16c81be82bb1a3c0ae43a1a08601e4917437982d205e485982be83c3078423f81c50c3a077441090dd0ba6239c2419164820f0634082c46f07820f141be82572501023e1a8809d24a2023a05ac393020e007408287a108d2073c619818d085207443a580b502ea0e84024887082bb1ca42e986230c3a15dc26087390f2e24243da87e10daa0de40ae88c4857f0e0415f80c087bf11bc93643bf99322c6c6628879182103be3fd80ee87771d7c3119067031241da0bcc5d302f10e960e7846917c501561d2914d00a90ec60e29047110a10921d5c4330f550c9623c8324874b11e402a91770649083619c820c86ef16cc2e390a6862b233c373408982ea448a02ac05500db11e418a4055a132209c0449177159a015419b847915ea10f482390791116458c57d8415091e0d640364055a132209c0449177159a2c642c0805515ea270c21e84430a921c2c3904089a2ee209c044876f217a10d40f089a70b2902268bb882722c602240f08ba707920dda1cfcb8b01810dde541873516410dbe30e8be11c9a1452197c7bd0f76171c92c42d18c3a07641c7816915f502c611282210036009c142892501610af615e8f64849b0bec12642bd891a3d2a15bcaf3078e2b6a106c3c7091d07ce803900f075a3f4a07ec0fd21cd07be2b48634813302640f781d3062907be15b809903a607bc0f98b1517aa45ec65f85b30b6a172c89f8bcb19b211040c08c3920f2222c649820d082a0cdc1ac848f07a6302a106ccd917961104649841502920dc410682d107a60af2168cbcb030230e441590dd035a01fc15ec5bd18150836649841519b21e645e58441030230e44149119038a0fdc152882b21d231cc23b83c9247e212c0f241f3856e0ddc0f781d303e608342f182b701320f5c5ea89330f862f3466084f5199907ce15b8377013207bc15b81f3057a44fc64a42bd979a2f546608a3914760d7c2b981d323aa303426a80d9057a18441c487a6857b15cc31a85b317aa0d7c15e8c2f01b208ac38086c10c2242d439941f38f860ada0f7c2b701320dbc58a8cd917aa2cb465f85e30bba01ec0f78c9305a2106419e81f308ca31ca0f9c183079210fc2cb41ef965a178c58a8bd5197e01ec2ee8a37146a10ec0f78c7308de0cbc19e81f2865f178c58a8cbf00f6159c2958ccb0a9a40747318359015907be3cc843b082a071c3af8183079206b440890dd10d621dc842888f247e0fdc3da848f048a0a94378833706620cbc0f78070851309441a98da121ca1ae4360837f0cc20ad4144436f856e0ddc04c82b706de10cc26a436f8f862cb42f18bd5198201ec1eb80c1067a2f546608b2d0bc6159c2958ccd0a9a003c056835920110ade04c81d3056e0c561278143015d0ade0e98cb1160602646598759056e0c540e98bb50f32417c223883112621ed437882bd8ace449c04142b7857a0dbc04c41f381820d4c23781970c4e13ac21987ab1a42432c30681f3056e) (ReplayFast.packedGroup 6 0x36c00380b3016a1f1404b915d146217cc22a8818812f115404b80e1246e279435440e188f2324458980e1038e105411f409788f2085c0ae8455087e05cc10e83c9012e10545eb81631682168c060921901a20e0c24740978bca1d2c4fd809682e710fc3a58455192228c458984150b462d0462492191812034410680791122201409081730f4d057622a85e3129a1aa205ac0b301b6001c05a815d02fe11e410b8e6b0f8a31c20bfc15d08f2085c3e28b13079210fc2348f668167036c0038195016505ce07583f0816702cc8ae887b037605fc0b9918b094e48dc0bc417390f6186c8c584a702e6168c0e38415086e2d0406083c5243202820bfc61b10f62f5c0b18a9d14b2433441090dd02fe48dc54a41bb90f62f5c0b18c9915662c6c91c8cc500f617740dd923718f106ee20a81c7086e0f244ac8e671022204c86e85fb10ee244c44783f703b2123c16085a318a102ce84980b2832b001c0ae846d0165036e39b80db000e06540dd87c5043b45748c584a712ce1aa20ddc00701b61f140ca85e50cbe48dc5a080fd23161d245c5835f0182421c04b82250221065623c81bb01c206543e2821d162506563e28195192210540e384790376038411fc43b0f3228c451981970ece11bc39f83c118120dc41bf83d307ea408c88c8389070a22347db848f04ee24a481741bb8f8a06ec5198a31037e2c4a0ddc7c503060f2421f875f032a32440e384150f321d2c5c58b4101823024106888b10d621dc842923f07ee1ed412282a50de203ec70d41958f42073c21487a905b21d2c23c83a482ff17644ac41798e9217944f6809682e71d242f28a01012d03f61e483d317d9036e003873701b602cc2f2874d08c21d245eb92390f4e44040b1815d0c2215144748a011486288c06681c70baa24542a58861145a170c07e40db8e6e036a062c1f9018905763d0927681b7143443d8157146102ce0ab8cd680ab135482285b117aa159c572850f20d2445400884bd01b20bd461a400781664534059847902f2114c89f80550c4605e405980070c3a16042bb85670a5641145ea85cb09aa036c52b8afb161e071c3cc843302e603041ac82f9032a036206dc0b317aa187406d858b24aa04ce256815c81b705a4208800715363224646843300f61534060905b067a04ca02ad13f000e015458e80db08de065c02a913f000e326c059904517aa16cc66388792172304a0bcd13f01662cb40bf8179000e07844b5896d15f610543cc80b317aa44fc59681790c46001c092835f0ae618742c08577029a30bc066812705a2065628491a682ff05e400389a9134a2b345d7858f24aa10ec3cc81c7082a225440e887707ee1b642e083f50e52208445e90850c3a174c2c586730c461ce426089090eba1f843da92630d1605fc5554179800e015464d8b1d24f62f4a06dc00700aa326c06d8b1c82e72b740858b0b015a153403e800e811f0ac40e8808e82bb142428e40db8b1e31ea059c0b30f8a001c06d8415192e10642158c4e81b702cc3e280da826310ec2208bae824b07140e38bae81b7049423c81310426001c55880db01662f3c220815d192e05cc627843306a60af20b9c61d05f2207483c81ed21de03ac8cc8cce82bb10a42318f708263036c00380b3024a2f3c2208155163228f451f912b192e02cc3cc835f0882071431180070c3a15dc2b58131103a41e484288c3187207b428485a901d6428c3da8531199d04c60038a3d147e18741c780cd02990496003815d156202cc06d8465192e10ec30e857708de0494098843306a6403a098c46f1562119464b8799038e065c51e8a3f0c46313c17c80d1103a21dc84288c307ee0fd428482a506e20f041de87570ee21ed4378817303ee0c3c09841738c2a415c3d341319d4e04c40b98332824b0cf40928c4e82bb001c23c80db08ca325c0e385ff16320f7c2e0861522b5049651e8a3f067e0a2460740db81661f14059800718ee10fc02a861d08f2036c558913f024a2f3c23b821307623dc42198c4e824b02cc003913f192e071c63b80db156204940038a3d17161d143a9821b06a61c8451f923d086602cc21f861d0b021eac17885630c2215144e386b90a46303c06683c7037504963cc81c7000e2ac421f875f0c4618742c08577189e0be4068833d0142207441183c7210a230c4028c0f0f6a1bc41ac85090a56347c06c8ccf0a9214c409240db8166001c63b86230c3a15dc89f8c97038e1e6406d8bcf208e20a448988ad03be142406688e881b702cc0038c7701b62c6451e8a3f1255036e2c7815c8167001c02a80db0166105420c8c9b032a314a059c0db00aa001c66d8a49149613ac89f8c9b038e08fc55a8179163a02cc62980d1158e15242a8854f198e334c2f89055098e126c913911508461412059c5cd1492292c30e80b282f3173400380550c3a05a42c58179095a153c5728cd2847f0154003913f1936071c06d84eb19b60d7c5248a4b0ad6053416b80d70e4203346698701158e489c2a58cc6843f10cc86582198436472a06dc055000e0864003805501b62ad463d8cdb0b9a2924525861d227e326c0e3858f086e2c7410f8c53016710cc3d58b8b0c22082439a8cd30a9e18c456388d3019a1acc0598522843f001c02a861d01a20cf456380a10aa2153c1e38cc719a6304c2f887ee81b7015400380db0433)) (q (ReplayFast.packedGroup 6 0x382c050821f07c1028605380cd0ad60532031c03b0b02431a02ac0e100660714312809500da00ec0038a41148a2acc63c893d1e9a0f2c0c4904700aa20a441583371226233487483b9048a431c2bb85d10c3a1f7447e81df0d1e018c0b2816b0142097404e8d810496030442080cf0f9d028660883e104d6451c5c54033807600cc5e8809523a229c204ac03300da00ec00384790216084c89f8095014210548248c9922ba1e6c64885d10196315c0c8847102be34ba065c0070eb60f2c823882b119a1c2c1b040a18196426406584eb0076290c52380a1066e0cfc19e8c1118a2368411b84330d721b0490340a1807601b4863861d000e174489f8c9908f2025470580cb038a00cc0858213020e030417c80a110420f543be88bd182216341ac81631e963d5c61183892441041e21983531e95032e06580e180da00cc01d83248197025489f8033007611e40858213000e11dc47f8c78812b44fc019803b08f2042c109806d000e2eb45e88095174a06446b38b8d07aa0cfc7a4879b02bd02560e38415006600ec23c810b042601b400383cb086e45745e4861d019603845cd4093a2c62f42019c0070f8600ca044c18d08de42e42d980891b12024c0838178812705c41be819c80670874036803322ee00ec0498ab31486291c49540938076291c521818d000e034419e809308de11948638c990c3a0be44108823114e20140838095198a048460890b921ca16cc1be808902f3487c940410788de06340ba8171020e05e408092810b8606d44314121a25e14ac6684095831a0254831807701360c0c0904093867a106401d800718f20f2c863861d012632640e384370195024e0e7839308d21e84214840b06360c240f94033843a01b410280c102fa43840be85ff0076001c5218a4719322acc20a8353012610cc60883d5006505f68bb803b000e290c5238c99127a31e41e584331716431c86587350e8a174430e923d0d4a1e0c48c89130d660e3c2c480cd095a394c1d5409388de063404940db8d1a092c8ec86f480db001c3e1821d007601b48e88b1a80db016410e806d0076426458d406d80da087406d803b15d629545798acb08320cf402a406d843a00ec03640db800e1f0c93a803b000e1f1c58d406da2ee2c6a01dc0070f860564043803b00da44a404c81e100da11cc0ac912901b615cc2398461213225bc0a14173a396036411587010c2203d206dc00702b2021c23c803b00da44a404c85d10aee18940f1824f127e036c5869047031220ac3ee84c301fe2c420a1c2d706be03e409340db849e2bda036d2730075015600383cb01b500ee02c80550ae618d42d9918900da05640438055224a081c04c85730c6a16d42d98b2d000e11e4567803b02d20f5c2c78173208621e45d484df172216f426a83871df901b602a85730c6a16cc8c48055165a44fc5d8405580aa453403640cb867a028202ad14d227e0564043809900aa2a7453a8a590b1e2a54237800707ae141c0be858f152a2f5455488791502050c85c4055a27e0a24060833d0702056404380990c3a001c5ea80cb038e0be440e88212296229c86e805502d20f5c1bc85f5034a02841d08c6900ee10d41ac86bb1ded01560ac800717aa2c3402a85671622130c2a6912f15be0d6406c85330e41032e0ac80870132001c57e816907ae0afc85980ca851310cc0ac84d48197032c57e41f5919a1e0a0bcc18d08de07d207ec68d0ded02360bc808c81bb037407e42778ece0aca0b9c61d02e505e6254817884e3187428a423f83a62d9210ec7c7000d021e3ba808683ff1c0c37e8709003a19820ddc5010dfa1c0c922801d19f9028e13880a282ff09b42c841738ba6162a0b7c7e3072a164a065cae9191501663e18006807700ec5e0400780b2001c04380ca80b3056402c415b831243ac82340cb80b2453404c405980b2032a0a4c35306e504c606b83132331016602c915d000e055a07ec56b2119032e0438059000e457466a4059810e05cc68680cb0f8a021c0bf81bb019604c40928479042205cc0038099179e325c3a384150f3220a40a4891322320fdc1528755171603040028f791f023e4c23b80fd074624243f0926302b6076477780cd07220162065c1bb02fe05cc00380870132336c5e98c9b0c3606043a38439082a20a4065816f122615240b1838f0fc60334663854b222a334a0ddc087000e355404c417f82e6021c6868007010e026423c81731aaa1d545c580c103761f1464382a3193614ac2c98cd3198e152c450817f156906ee043817319b6001c04c84791aaa325c21d87551716030420c81bb15620cf40ff8c7707be18543d341ff810e2ac400380990792060c247888f21ba12d488f8cc28377021c0038099147a28fc0cac75502ff0d7c029c56b0f4e014c11590f882f3195432e83b482e7021c003815d89f6026205ac8a50181025e25484ab05dd021e04b80b503fe11e404340fd8e521cea05ac09701fa17948b9815d016a186c8c584a717ae058c23c85a31682209c142841911fa1f140bc415d816a21ec0ae87c5135905768c584a70d5102d68ae815d08f208445a08d55104e02d46f384771ecd05768c584a713421aa207ec007012e0bac23c85a316820a140ab8419179231c4604843d053d03862198f6481b710f41f740b581fa0ada059c3cd04360c9c87a40979176) (ReplayFast.packedGroup 6 0xd0c42e885909a2428420440318062029c7d680cf00d23f4c1309006819f033c053814d07fd01a6067806907fe01140538dc91b9600c412e8039018608940b380a5015217c45ea8553003a00b40c5869f06360c647a5904b069e084a067c0a71f5a00c47278279200d029e01883ff014e033c0998f9b02a3099c7da413384e60ab2067c71d019e1c82053c031014e390c13e8fb4814f00c413a82731ca900c605380311c9e04cc39082bb07fe0d3401c414d82723d2a099c72107fe00c4090d01720321b447d686710a361ba42cd901080631c841ff80311f92057c09040b18f0240aa018c3ff014e00e401882bb01620d3472140b185760ffc01c82d5069a397a018c3ff0a3600e40188fc71f821b4433786e911de1a6c29e885f05023efc18f8ec9238e0c647cd4031814e0ffc28d814d0182145c01c871d0aae158c06780b1020e04cc3388837006223bc118853d238e3b4a058c01d01ca039c0618225016237ac032808b021200b435c86c10396106a0a6ce5f1cb6166c41b41218a3640dc118883510b604841a141359c860b5472f41339dae40d48e388f90461041e7ee8231106a216c1a1848d1fb102c63828cee814f1c840538fad202e4064368867123ba20f434d86e4814f0ffc28d80a70182057c05881331f8e3f0476486d10cde044c0838f9b099641f442041078ad6041a099c0c107fe146c01a82d5029a40d433b813323de3f8a099c3ff01820b540a88113020f030401c8319222212642428a62816303040af8549007202c47e3831b0da205747cd40b18182057c01c803505aa37f46fc90350cee0c6c7f184cb0162210444c84af09b213842658845110e03ac06083ff01860c7c0ae91110d9e142c37984850572067c1f188b3089a112c0c483b30fb9029e1ff851b0576029c81e8fc9206e05dc419883d0a7a1a6c8d081351fca041c0998ed8826b017412540a7857600e409a8fc71f821b4433786e911de1a6c29e885f0996029c7cd831b1d9104d615d8039006a080c419883d106a14f434d885b0996029c09a883706363f8a0afd03d05aa3f220aec68d063e46fc15491108163030401c80b1207a132c42488890df20c7c3d9911081630b547e486d10161056e15d815d02b6057c76c8fc9014e00d41ad820282bf132c420853d106a21640bb80a71d91057681e8fc7099600d447c820282b70aec0ad8fc11f9219bc36884cb062a21020adc2bb007200d41018833106a14f442d84cb05020c7c819414b82963e6a0a8c1411ef1053676782d51dad052e7e982d51fc504d67698ed91dae19dc3c94133846220d442d80a6824312348154107863600e2078c05b022a03c207ec87d095d03d602084ae81c31a0410d409d80ca0272067c06905220322065c89b006d0326022813d243502c626591d901f9029e0898344813b04d4054409388ea1c2c197408f811e358c5af843f169d023e5ac8b6b088a2d42043c08716b2111c5b54087888210e45af406d819214742908051097e194c15740598aee09c40998602809700147bc403b9ef20dbc78740339d563ed41709028800f012c1c0821d00da426402c804b0066001c1eb819b0076021c23c87c3018207845218a47013244fc64c8e0b0e8e41e43aa888b091e0cdc053406d807600cc0cd8059010e023c0f080990eaa01b44f280b080db01640479047105643740364059843a01643cd908b007602744d080590066066c0438ba501262eb42c780990eaa02c63cd91890ea216cc3b687690ec9024e01d809d00b21ec40494059843a016404ec04b0066066c01d8007010e11e43e387c30182106404e819708de0f7c0e186150f9a290c52380cb0132170439a90f7016203d2065c4eb0eaa1d4487b866101631dc4213409da2ee023e02580c10832001c3e187c700660f5c0cd803b010e290c5238c79227e32642c7843701321d540478359013a123c053c33d00a62aca04ec0070f8e00ec3e18033227e32640cd80870b1e02643aa8a471486223c86e859300a633144e58ab2811f012c0608419000e1f0c3e3803307ae00ec1f0822d091e223c86e83af00fe164c662406d8066001c0cd808720e6057202cc03b00b1012e10e80330336021c02581e100d9012e02584eb0866027401d800713421f0c5e890cb0f36023a02cc05917a102760258033033600ec23c83df0866348204ac1c70b820262047c1ff2035012e0038033033600ec04380590f8e012c63c9177174a07840ae404b8066066c043804b0b1e01b6452809880ab064c0e58be28097001c019819b0076021c3e3804b00aa315c8bb8bad1382057202ad163009700ec00387c70f8610ac64c4033843a001c3e18095009600cc20c8415007601540368a9906c64122036c1510181015620c8415082200ec0438479050a458c54c83510c561c2c8c490cb0e4216cc2e385b902962b12019c0330096106420a8411012a01b401d80071486291c5598c9918a21e840e8808f016244ac158835118f224f47a690c300aa056c12283710662103487680638ea61d1410d40558076001c63c893d079606248b490468097015484c803300aa0254036803b1566018c04e835704a20a8414d867d0076291c52181910d721514053804b06ed029e12883c3070a02861c687ae80c700ec5598007007630441ea8a471486071423c835f00c6335c30e84eb2256)))) (q (q (q (ReplayFast.packedGroup 6 0xf407a8e471fb23f4c13f80411fc101ae05681b702890106020825b1de9010691282bb0cfa003c7f1806b05da03247e7822b0da615bc3668fdd09a60102035c67d009236746cd800f04be13e405680a921aa3c9c03581b281eb003c01e80a71fa500f60a8800f01ea00f409980fd04d6099c02484a11bc2378c81386c5015a057407b81b50f0a074c8ac8efb205a161c81240fd9b92372c09980490942401c13790150d8a02b40ae80f7036a1e140e991591add00f607a8151001e09b407e826904d6099c81381650092062c33e9225057647b401880070932128475590291bc21d8c768810f08ba0d1c107885d036e42240a284d309ee00f481240fd81ea09b40078151033609ac1339027001e01240c58d010cfa0aec17691ed093212848148de11fe21b4c22e820f036e06d44c881451df615bc2699025008319bc02080fd0dd1066e0f090171a020bb47f586d3057619f402484a1200e066c115856f0d9a4044269866f0dd223bc47990a1211223ec2578ecf0082371c0da8ef884db003c09940f597be0544007813301ea097c136826b04ce409c024867d244a13e48f680ad015243540358de103663d92136c13304d3097c0f08dc91b96012433e84f9015a02a486a806b04c306cc7a5425f84561c942b7852481eb003c0a8813301ea097c1358267204e03260078d010e260324176920a84bf03d40999017200e066e13790150e2613e402b901881eb04cc11587210e4a15bc0cd8d0109a60aec176825f04ce3fc481490250da619bc7b286e9042e06d44798efb211203d212fc7251a020bb415d84d3202e40447f5866f0da61ba44799089095e010412d8ef88267097c134813284bf393c136900682a3003c0a88fd31f3609cc7ec4151801e08140a88fac840b098412f900681471a043d7400f86ba003c3d780a305ca1a04121801704f9028e4d88061014609d438c820484eb1f5c3d541f7831a07da007c35f001d09465528aa70f822a8a007c35301460304149800f22ee01865ef8248801f028c10f80c1210e09d40078313062e0a6c060829301823abc10f908704ea1ebc8bb838d077a094413683ad00c23982007c0c1043e421c007829ba44a0a441378250801f0304007821e8527084c944400fa10e08843d786810e8a086c128826f04da0a447308e270e32003a144d183048d028e051828581860ba413ec7ab1cda1b7a051c0a304a7370c3d740a384a6028c38b83530e0e1c348a1801d04cb0f743d5913b1831028e1ae80a284c71e7c3714253827e0da447240a58aca107c86a40a386a60d7c8a180c101461c6405282530d6a1af41ee40a38e36158c28d821d2406028a052c9b101490916109881a826304c43bb85c3217902961a980c10e3209ec1af81d104921eac00386110a3a01441b980e92332091468580a5050214b408a8a9e827704ec0228d60845b3fc481482c91f6902967f28fc904c63982033c65b0d32201c0338dff014902c6142821d0512138c01b889f11d61ab43588687016108161168265204e09847e240139f920b247ff400f801e397c0098e20825f1e0409740a3850a081413e80a309c6397a13ec80f04fa390a10ec21d20690a4681d8ffb059e3ac2144c6650cd63f1a142c24f20750a067218e5f04fb0b24725426584ca08b213dc207207109e67fa8fbf059240c2132c26f04ca3ed2124c2a7049109d67e78fe31d2e241c7ee42519fe23aac8148907204908161028fe2849f3f141648ffa814740f481d8fc71cbe3f8c33580a2848b3b5c118cec905923b32116cfe11f3609ec7ec421f8602225a10ecfc105923fda103cff905923f0a102cf9b05923f3a0f9c7070e1a1c0400e8bd883c34054137900680631ebc0e18063006104b63d781c3025a075e386801d0e0e0f72096c681025a0d520d9c1b7036617220e8d211039f073c3e387c51705073e5bf87c31701070e110822500710696386801d0e021a440cfd0b50f5d067659c91f5167504b6190803881c30884070404b825a012a0cdc6910cfa1b320c9c65d043505de2ab808b803a0f7202bc68d011500c65ef87210ac6155c018871d0cfa015c80b9019200e066c0c986cd0d0a1a5c7e9808b0f5622e4308817681171b44680851b05760bb48088feb0cde1ba4477869b21424974862826d1d9e022c727419b80ae401c390856b0ac6159c018871d0cfa066c36690d50d2e1ebc4d88fd3071a484480282bd074e084c10b8081031a0f0a0cdc5570325063e6438a47141e1f0c51f4177a0ea148a067d1a90b6242ba02bc7210e3a00c41108557003a015c33e86b507b9015e018871d0cfa1c842b585630aae159c0bb84a10932064c69087af0f5618343038611019e148c02b88b9097d033e1cb867d0d9a1a5c21a801d0442013c680838d01be11741078161005a063c0a281b7019e2ccc59b8b35163e14dc52e4193803a064a0bbc7210ad6159c0bb819b1362484419f822d1671066e3908557003a00c438e81938cfa0884149418b80ce02940d984a08017002c687417d94fe2a043e08a7c82f33f9c7ee85871de905de5348a630f8e299a0b3c1670636007408c8e971d5609a4246831f0e1e09220b3c1131c42043c713416585fe075a0afd2091c41044e08981191cdd057605480ad0be62ab2067c0cf1c8e04ce1338e54819f09a4053c27d1fb101a67258e611c8e) (ReplayFast.packedGroup 6 0x2c00380190a862992005c30f0016006609f91de8017465c54f400997be00247f180491fa600c4003800b04ba006400e81651d2e0b6c0108fe10cca3f643b187811d96399442e885b19ee233c8d086aa80433f8c7e98e9705b60ffc018800704ba0a5c7238119005d007600c80091fc6012401880070016097401080290e4a1c7409e829d003a12641958fd31f9e0b0c76582e7096d00a600480491fa6002c12e82971f36052c24c80290a36041a00cc04900123f4c01880070016008400c816507fe3a5c14b8fe10e4a1c747ec83230f023b2c087856b154900660048fe300923f4c01880070016097400c8fe10cca017c01a8fcf05861b4c860402f8696216c467802e806b030c176827c805f1bac31f86ee801300d4024871d005e059411a8008806b002c35c8049005e0ffc33e81c3015100be004804900420a540048021005e012438e812d001500be0228009009200c4003800b04ba0a5c01c84a10932030c3b180e9057600a4389851b024211741a1820f10ba06d483f8ef304063b249358fc88053010401c40218092002c00c82a0803b030c1768b4680130074004856b04e90076024800907fe05940e180310016097401087250e3a152436e832300523ee439a86810aae007486d8791182e179410b8f4b006a00bc0878ec2805f001c5518a530bc605a430040298e3a059439283230de200c400385630aae00a40178035021e3b547688781196a328c0bd8caa806b3ac47598e6f21c6199479c402f95462a943e089b1154d00a680b9007202a00d476740218016012400486c10d72070c0bb827480130024072800900920084392813d00c50086010800b0d821ae406080090092070c0258028805b346c1324029826e0f72010c0c304f900260248031000e070c005825d00321c9438e805f009e00a415d82ed0472015c004853b017e01946f58705003a00b408485630a2e0cac10d8055039601bc5a186170e5a06ca004c02f0686217442c84d1214200842038ed71daa47fc3448009049500867fd80211d99015e3928031000e015c28d806900ba0d0c42e885b09a2233c28c824b234240ea034d0171fd6405480886650da6032a014c01900be013c024871d038603a401487010e0e067a031c0490542002a02fc049053a002a02bce4f1cbe392c1a1885d10b2216c26890a1119e47fc00491a10495006600586b9003201261ac800a806b199402f8034801f003c75540239c420b3c725400f859e3fc2005cbdf001e002c011871c805f405c7e99015200e3b3c332812e80471ebc0e180628033070c064400b801e070c0d28019001e1c8427c80a50032003c39084f90046092411487af083e02b436690d50d2a00bc02b8049244a0e5c04e91b5220e0cc40d982ed0015015e20f822907fe01143d5818b236a183403584a0805f372c6e4826080330064007802f038607ca017c02f00321ebc3a280e0805f003c01881c3004600643d7802f046a00e201ac781252500be00389b722e2092200cc019001e1c7200ccbdf001e008c00c8e471fa600bc3898fdf023e1a4438981c3083e036c49d8264805f2f7c017822900323f9400787211fc63f4c72380230062001c3d78035072e3f6477a81a300ae05f45278565014a171c83140578da2046474b851b1a023f7415d866f218100d67f1814b0f923e6a017cbdf0046029a00ccbdf0032008c0174019806a006433e800f0386075a01ac057006a006433e8023001e070c018800700d2059407a8499063e044c22f817c81eb26dc1248a7b014a139c0b3406980ae017401a80190cfa340415d800f0046070c018800708c20f7434290ba80af00d400c8023001e00c40038e5500ae1a4433e81c303260f7202bce610d1a015c0b2815f24d6470471383ad063e396202bcd0105760bb40344035806a006402b800f0cfa008c0e180db845209243d7874503fd015e00791ca806b003c7278019004600d402b84990e26404c727832b1d9e0454385817c80af1a440e18031000e26dc12487af0dfa42d201ad00700ba405c80c87210da200d4807805702ca3a9418f8ecf021a05f43d880da80af158c02b40c9883e02a623083dc806b1b443d980da8033008c00c802f8452029a00cc00f004600640178e5f014e12641ff8039038600c40038289019200d2017c00f004600640538499001e008c053803907fe070c0188007045200d401780a90512032619083ff00a2056a054ce43026a19c481f883d0d361bba01ac41f0186118407483dd05761a1418f834310ba134412591c300ba389a00cc03907fe393c80380a7093212843d790171f5a19c40188007003200d40a08040806b030c07482bb0f4a1b441909018803300d400c804d1df2068c1198833107205fc439900507b61cac20192a0814f26c4124403d8f0a1e1c277815c8047029c011803d015215ac5ef800f04bd02a609c8f26814f003c01e8fd3014e391a01ec26d0046003c0188007040a00f41358267204e3ed4814922501922f7c05440c98576042c176812b1fe23b443fc84b68153097c0a38f6480830c84390403d97be053412f81471e95008e0a8803d01ea391c0248d9d1b36003c7e98fe303863f6413f8fe10cfa489415d80410eea1b1405680a902ba03dc011878521b645647f386cf0cda1b9c479890d0b0a1d04394817907163f5a020c00f02a2)) (q (ReplayFast.packedGroup 6 0x2de04b80b1013b15ac0358821117a016c04e84fb02ad0276230842f14320654659406b838e186c20881df00d603343aa809c8163025c217843300061f0405280a7154a22842a7852b1955029e3cc87c10f6210bc5098011031e071c30d861f082215ac0168195058d029604b861b085e004420880a51226234c8c380a7042e186c8c385490e9610cc057c4610f4e18443eb851d22860094028810107e1029e3a5842f01f604dc1af87a701fe0b5c8e5879d0d8a1af41a48a050a96281a052c1c70c3607748ba806a812f10bc04b91771611025e30d842f0866000c20887c1160e1d2c04b8a5305f2244c469804324622bfa04bc61b0146244c469881515fe175404b86308147071c0ef80cd19d502763eb87a6813715dc0b4827121be13640d340978a9603fc58040938bbe0f643b94087930a001c507408598c6001c5a940819656001c5dd4073831215dc0e485cf09861f746fa882b0a62492a038c43903e2435a037c43906720f4c829406b82ae071c0f34069a25e41bc3534065867a20ba031c2fd195501863858557026101665b98aaf16d9011e02382f8809312740e9403198fe095462f402f81020f1c1e58b38805306440ba809b037900468a6802f224a07bc10585eb005200445608007160d0046014802f03de17ac2e585b1224a0804105856922922f542148031000e02645648aff15f215dc312801121322bc48af818904aa1d6c4e48b00802300bc2b4914903de17ac01880990aee00a4892820b17aa08042e5800715fe25845648b09009246140088b01098601641dd8af080b313ac1af8218809318443eb812723f900c60179125041607bc2d9802912aa165402c8abc805300bc0f785eb0ad24524014806303de17ac2d991250402082c20884290062001c30e81691772012405e88e6806307bc2f5898717aa26242b49149028500a601781ef0bd616cc8928201041615a48a48411085200a400380990c3a05a401890bd086a05545d581c703ba208486e907321322e8a018c429224a082c10084110062017602e81b080631874003856917562eec0e386230f3200b2014c02f0852449410581ef0bd6172c2d982010ad245245ea803100522d645918b610aee060403090bd086a236c4188065099e2d8a032c625098616ac3ad909916a10186892820104162c8c0c0862517aa2d845ac81ef0b96021c5b588db0eb21e6441588310fba24c426187b500c22d8a018c1ef0b6615a48a48bd500ca462401887c3131a262c5af91d516760db407c80d880cb07bc2d99125040225cc3e185951655018e04c8b7a80c31bc4067405f839a1ecc914402f917600ba02ec77d007100be217802e80830f240c1843709b900be5ea90450ace01c42d885e10b3e00bc2878ae5243a41a406c805102060bd4074402f80e2159c2cf90450bc216cc5ea8411005e00a42bb80410c3a44fc02e896114a62c1c57f8b0115f218840e384330b2a000c58482f90f32207441088c3114e142489780d906b22b5202ec16900b622fc41281eb03b2071c0668c7d18fe14942568a97098601ec2a680f280b709c424e84ad07d901062da85b316c22af45318b6916c6153489f804107b20f44598874f16a101065318abd16c201ec02d8433000601b4020405b80f6148406c851d019a0cdc02d402f80e2159c2cf90450b6a16cc5ea8007005e2dbc5348ac116ea153489f805d07a60f2459c874f16a901760038a6915822f5402e8b6e805f001c03885670b3e41142d9802f0f8602bc561402f800e41142d9805f126a1654017405f80e2159c2cf90450b6602bc1eb913f17aa00c43e1800716ee153402ec43300f641142f0856717aa0304036833d0082148428e80cd00b712b40948073100501062898e57228a0102018c007006101663e18ac280af1e641fb4055952e001c530404f94da001c52d404b9766001c5924049997205b46424035806a475c633403588b600d2020c3e5010900e60c081c50c3a05a48648be0806f1874016403598622e8a016c02d15a100c63e18b70805f001c3e18a6a805b208441288bd00b100a604c823e8047001c0e74021994a1f0465140138026260a00ecb0507a2318a009c0071419003e128800703a1002e5488ab320ce29c2004c009001e0c74005803901460024007822303ad003e005871d083e0024005871d0d2e088c054400b80120c141a980090622003c7fe903d0dae0304004800b043e004c81d8eb3016e0d7c186830f06ba0a4c0108eaf1dae078c72f890b00b60434077890280270d4c009400f86be0d4c1ae801d0182002c004821f050e0a44010802305260c3c04980610506003a010c2231a4e34943288653033d00761a9800b043e0024009c287210e1c64292400b86a60024188800b00420024009903b01821c6c81e851b0ac608747fe86d706b20c3409d8279003a397a010c00904461a5c38c802c80270a1c129400b80120c4400580090e36004c12e8287051a0d94060851b01620a02009c35300161c6c00480c10a36158c186813b04a6093c009821d04f20a04368801d919200da005c35d0015005600a92a48017002c00cc3530181002e233800906220064005828080330c3c1888097051e1a5c111813b0d7e0f72005c46700120c3c1188719040e0454009852d00163e8c05c80f10ffa222437c87b3061a09e2005c719061e) (ReplayFast.packedGroup 6 0x21c31187990eb2230c28490ef00422edc650818d0ac6156429084ad0972009400a917d2502058c21a884d0f6a2fec29385310f4500860028007085e004400f801d003632d43ac842919061e648ae8caf0ba210cc001861d15460be441088a7103a421443b90790aee071c0098087082243bc571912f176e2fec1ac808918c6111402b83f50f6a0a941d486f10342044438e802504760a2c0808330803f10bc0038005002200748ae8caf0c3a15dc2148c83038e009c65a80dd0ba2007c3dc8bb701fe47446548cb70f320084631825503ca0eec29788288043027c2f88011085e00140098087012200a45ee905c803f00748ae801e803b001c008842f000a104458280210f36207c8459177196a00745db803909f632ba010c0210ac600842178429000a00440038c83196e1e643118b05038e10440b78037195d0086003842f000a004465b8b050852320c0e38ca100562a8c10b8021176e417c0c08063105632d486e809303522fec654835901ad00860088005085e001c582807b0bba188c2148c83038e10cc0018013010e10442958ca9098600b4075863b18c61d7c0c18021195e1d5401a8cb5075e204440990df122617dc17c403587e21e9a016c54d0986034409187ff1002452c48985350bf20be2015c007085e00140088cb7160a10a46418013010e10441af802b176e05b4016402b86be10bc21480050022001c6418623160a071c0098087086610442b580a5196a1d640158c6303060084016ccaf0eaa014a015c0fb0c5a00441ef846f0c1e18540e589c505a6095c19680c7066900862ee81eb103a208486e88bd0135007e1af8011085e001400980870ad605ca002c429000a001c3e3801f0042209c5ae4021800a001c00f802122aa1e6c21980c10f8e1044015915d20ca2dec5aa91090e162ca40e480710312046c59c85490bcd00ae0028007003e00848aa879b0f8e10440158b551582060c1e491090e162ca40e4905309f60cdc5bd92470e4100ae413801e8043426400fc433018200143e28007085210bc0088411039e262c4c68b5f0e962d0459d801f011e2d5c10683c700e2223c4498b2b21ba433c0108ac322ba33a40df8b7d16e2248453540218bb2060c14c81ad14d601dc03f8b710e5e1b142b8802a803f0014003801105d6073a002c42f00220014010801f006a084c016803116d500b6010842f000a00b400f4035800a007c217802122ee2dac016c7c100362da200fc005085e0084531842916b2007c8bb8b2321321c2c8b58b51086a095427d9079047e23448b091b70a9204c45b1401f885e00440108217000a10a45ac8b6b003e00b4591401f885e001400881d1085e00440108217000a2af4531897912f610cc001874b16822cc403c833b05d62d441bd88170f4e02bc402801f07e100868e88005004210bc008802703a100868e88005085e10a45ac801116d600845918211005b072403187c116d10086217800512f225ec00880a503a100162178433000610a400884110c3601b40108bab038a0014109805501a2077c40e891320f2234c0168af9006202e2016c04318fa07146db84c5033231fa002d1d1085210bc01080050022009c46f4005a3a201b4008842f0422008421980030852037446f874b05d61e9c23b80350dbe00147c0402180da10bc008805b04260084016803196420e546119188805b008402d81c70171008601087b100b6071c036861b085e10cc00184290822209c27d809502ae294c4b08ac901a20be42ca8ac7103a1dbc030854f20f200c2010c06d002210bc02d8213038e186c2198003082200b4031806b096a003c023802080d7071c00180b102ad0146572921d00a230d48cc4063885e10cc001842908221d2c17587a708ee00d404b87951f0220a408e8004805b071c30d80030c3e29b45648bbb11421e642a48551005a012c25a815680b7474402d802722ba055c2b58461038e186c217841100d6018c50c809d019a077c563881d20f2095463384eb06be03fc16b8721011a086c2a586bf004102762b58461035d018e2bb81c70c36187c3e08799088e027406681df158e207483c88c303d214242948062813b15dc2b5861f11d21f5c88785090f4e12b44628735117a1862013d15d0e96230467480270f4d01ae036842f13322eec3e082f71771016e8e8805b00da10a4217806b103a41e404b82eb0146027458440a3885e1f040538b06812f095401a809680d715ac30d842f082201ac58480a30f821d2c583405b8ad61184036842f13322b240358821117a016c0ca8156812f236c578406d812e02f40368429085e004400d80b6817b025c0e3806d22ee02e68ae842f0866000c008841102ae006c058c00f01a22b1c2a78551004202345729055216e4872046ccad0f8232aa00dc46122ba10cc2f9874b118220643d386c50d7a006c8a184bf1ca501b604b87b922ba10bc2198003085215ac03681f906be023411081c0812f45dc04b842f085202c402a8011042e2be430d843311be1d2c5a082eb17e6315445b8549015d02c62178429012e004405880b7a2ee237a058c42f0852025c4f889ef014b1d2c2b580dd0f4e18543eb879d01c624a40a7894b185d025e04b80b1014a02dc04ac433085e104405c8b2109f61cd404a40b98c36000c55382f9114215444108549194a22f402d84b51965))) (q (q (ReplayFast.packedGroup 6 0x9e06183070f76413c0384013800e002c535400f801e002c8898a58801f294c0038a4c8017002c3d88011005a003a005c03121e643c404a80110eaa009c2f1800b14aa2ac40098049153222fc21087db20e62a4204aca6900224852018d15d21e6356c01887c10016299c00991831531024e3b885c50d45024681482cf1d5500ee13d803b059a0b7c7d3403ba0060b147e64033806600ec75682dd1f79023e005918300e60ffa045c4890011011e2b58046803f065c00f40898cfa1c6a043cca3000e2dba03fc22d00fe3e8416f8ff280ff0b141668fbc80031b0c0008dfb059235fa03ecb69000632d203dcaa30006298a03cc2bb0479015e15d80568037006c060400b80160302023c047018101d615d922280e70aec123407185761b7a02cc059018101be15d908680db0bcc060406b85d20302034c2b50181019e15d824280cb0d7400580630d0200140ea8243002e090400580630d022e24002816480c700143d7401f88c2007a030c46121690166230923c80a71184913405188c2151201dc2df05c63a3a01bc0370075010e642800716b901066e8905c806f00dc16f82dd1d0d00de73982e31e31002e11485a3002210c41948431069e002c5c587550062074c1b3843106821d14889802b03fa086c38e87210086014c82087ab0f2a00dc66d8c97179e2dfc63b8cc3199e1d7c0f2861d00e500de2188367220a2e2c029875503a610d40058027008246dc5ba403194d2009c558400b8022444c5c587450eaa00ac1b381fd08620d041a7832904361c743908043001600c40be819d004e014c5c68bf517da30045578c0680630d9c218834117161d14015821b0e3a08dc35c82fb08c21f52005c43100562e2c3a283670682086c38e872100861524889834f1ca21a943708329041e1d540e985d10e6a441421a8d2103fa47b412e800b0d9a196434b869500a61eac00d860d0f2a271c0d98e530062009c49e8037177a2e940348bc2806f03340e2803701d607b4415882d119a20148bf8782806f0cc403a82a524de05c40b08371006e315c63583f901da44641f44037831246341e790ea8063014401b803080a70d0400e4037806e01645a940378f8200da021c6b70ab6022a005c1d30ba2010c90b895b0f82002c548882b079e07d2008c1590021014659580d5164d012639a87550091010e5358027156500de8db8b7680632d7c08b8b5c804f0d7406b8461222643cc01381d30b9a15dc002802b03b61bb43d58435006207148db80370f8228b463785450312491c1154037838a186c5148cd318da15141dd822b0a924292018c0050f561e74015835d01ae11848c1911321e6009c0e980030c5e00dc00980c100821f044d68bc70a8a48f4018854f0d722f048b08b9111ae44ba020c0050f561e7401580d708c217344d38bc50a8a48f4018854f0d4a1ae45df9161171e235403e91fa806f08bc5d74027a306444c01390f30452014a013c005136200ac114803721e6074c2e6861b0c5e004c0608b8b06ce441439a8745086a076c0288255031220a422186b30a9216343908163004e086a01bd0f3000608a453987c1222629d2014c735073d000e89f8003006e001c020862f016d000e0018037000e00a450987c122ee2862014c0030e9600a2001c00322ba010a02dc5f3037645ba02bc00523ee0022021c0370c5e001400491f700ae016c0219177000617c45c587450056042c3ba8005006e321c3d58563006218443cf85450a420d9491384c901ce037c38d80670a09010e8bb80370c5e001400491f700ae016c5c5874500561f043ba80071436329402188d5114e00743d58cad0a8a44bc12486b92479016e0018037000a015c69091770eea18bc062800e80af00dc3178005001247dc00380570b462e2c3a2805b142e0d4c018405b800e168c65885cd17161d1450b802b000a18bc6518551008623544539275003a1eac6558545247a1a9435c917900fa092202bc0370c5e001400491f7000e000c01b85a302a62a92014c227044200a2029c0d31535014654987c1152900de22e800303f61822009c42f0025000e1ba800322ee18bc00380050c36168c01b85d917161cd43aa809902d2163430088bf0a92209473687ab11be1f5c0e39150808f039413a40418b46000e8bb80051cda000a01ccc670f82319201bcb070f822c22001c00706ea000c002862f005a002401ac41711bd00c63d583b70f3e489a00ec01d0f5500be00289b0805b00145ef402b800a432a008c01109a900a6002839a804f00141cc4025800a02aa010c3590165007e6b98104803b1184104401b800a0bc200ac007005d004e20b8008800b00440028429002a2d6c2198b49085e2d9c20880130f36209c84c910916fe47440428b2700ca299a009c011000a00542178b670026006c2178011000a00545b384331692004c533833d08522d6c2088abf042e073c3a58b4105d62cdc042806f00822c9c5b68563015d006e00d81ce802710bc0088005002a2d9c0098abf004e073a009c011000a10a400a8b5b08662d242178b670026021c20881cf1682029459b806f164d005600f801d000e00142178011002a32dc8bb821300610056003842f00220014219801f00a232a400e915d195e006c65a85d1000618742148c8315460be44118805104222f440e908520f203442bb81c70026) (ReplayFast.packedGroup 5 0x186c3cc844700561d543a28cb1043615dc390854922c2046c30088d10b52061c0c2816b20f2421446181e90f6a1b5405d85310fa61292010c011007200440078b610042009c025802d010e175c01e8c5d03121f046528017a2d610d400b8549088500f60078021005a021c3e09099194900ee0078057108d00e601087c70f8a003c003897d16e214340434021801e00846504027801e009a01ac03500f200c2010c00716d9003e0078021000200e2010c015001f00840324005800a003a01cc005011d00de0028046806b00141ff4033800a107a018c005049900860028355000a1ebc3d5879d0ea60dac00780510d72008438e4029800a02a2013cca100062d82012c0050f550076002801c802b001400a40199426001c4c340178e160004390401580020932004c009000e299c2358014801311e402a80050012104c423800714ce00563e38a68801f0884112824c801b003c54b8a63128e2a8c03d8a6d0f822a9c00685e300ba105c00a83d1151e13ac3b7879b0f6e00ac0ff401582d200a426d400d95461f0427d8aa68003003418283070002001400a80a107790036006870700020884002802b015100360128001000a0d7c00c835d06b200543d78681072e0e346e18075001a005a012c001000a00641ac8025002a17b43d78681072e01d482e402586be0d645ea80ad002a009438c8001044200141ae87af0d0202a412c8031012611bc8bd4025802a0d6400c800100de00141af835d0e36022478086350f5e020c01b85b5071a26ca00bc21725110036020830d0355000600a8019000a00cc0138039002e0114000835f06ba0d640c89099006a23640068025007900e6002801906ba005484c8035006600540c8802700320014008801706be0d7446c85f30d8a1c640de807f007601340458149048a01ec8cc8048804f005400b8019061600cc002835d04ee009c01a4033802e0d74008835f0072006400282150066206a01cc015000a34841ae801107bd00c62d985b11b19005e008800506be00641ae8017043e00c418383091a4207da01bc5b30b8613fc86a4035802200240e880231cda00d2019c005050900c61098036802f085c01b4015802a001400c8359002e39b43d78dc300e601fa00bc03100661eac3d7868100ce1e8400b8070802b0d741ac802d002a00e45fe801106b20d740028bfb0f8226c45ff4039805a005401c83cf00220d745b48019000a015c7368c8480730d74016801516a200441ae8c630032015c01c916318a900561ac8014809344cc2a88c9c8017002c55340318062012416782e3000a3fc2024ce9b000a0b3404840319fe63ab416580052051)) (q (ReplayFast.packedGroup 4 0x52002c0630e8a00ac00c8023001a009c10d800500d2098a002c0630032008c006802b0e8a016400280670002009439a800b00a61a4c010801d0036011c89788a320da247c353807500be007c01e4005800200fc35c800500c1000e085806300de1d140158019007201e42e8861d0046003439a87c1000618c4300807100ca234446a816302d241e4453804504aa014402c8e230d4a17c40dc802100ee1fb400e8072801b01043e08054800b00c40028068801701841cf4005a27e0012004c06f0046015c0354005806a195c32980050051001e00880070026002a003c00922c6010c003804b001a00ec00c4007800e017402d8019000e01242eb804322ee013c84c804d0312005a003c007126a299c02d87c70031002e007800a801b003c0064079801e0e7202bc00f00ad01d6007808480e7003c0464071801e0202027c00f009d01be00781d080d7003c46f4067801e0922032c00f04250176007894680ab003c5064051801e319a026c00f151d012e0078a968093003c5514047801e32a2022c00f1611010e0078a628083003c50c403d801e2eda012c00f196d0056012801500d61f5a01cc00f004607446aa88df00ae02d2013c61100490066008802f001e018c39a8001227e010c00c802303a22854508807d196a32e40928bb90c3e) (q (ReplayFast.packedGroup 1 0xbc004802f004600bc0018549000a00cc0008724800b152400c800d004e00a4290800b0455000e0178003006e001a001c02300d6000c002400b80da) (ReplayFast.packedGroup 0 0x8802d227e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30469 : (runProg 6 (evenMask 217) (s30469,get4 s30469 0) p30469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R Z7608 u118 118),(R u1 Z3 1)⟩,⟨Z812,Z4550,Z812,Z812⟩,⟨Z1501,Z5385,Z1501,Z1501⟩,⟨(R u45 Z2310 45),Z6590,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z162,Z3602,Z162,Z162⟩,⟨Z1008,Z4798,Z1008,Z1008⟩,⟨Z1630,Z5711,Z1630,Z1630⟩,⟨(R u113 Z2557 113),(R Z6925 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3823,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1146 u118 118),Z5014,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1886,Z6032,Z1886,Z1886⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7266,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4166 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1286 90),(R Z5186 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2155,Z6316,Z2155,Z2155⟩,⟨(R u64 Z3070 64),(R (R Z7373 u16 16) u118 118),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3454,(R Z7691 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4612,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1546 90),Z5453,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6722,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,⟨(R Z1040 u92 92),Z4862,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5756,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2617 113),(R Z6967 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3863,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1189 87),(R Z5058 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),Z6124,(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R Z7308 u16 16),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨Z573,Z4234,Z573,Z573⟩,⟨(R (R u90 Z1359 90) u92 92),Z5247,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2214 43),Z6372,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7413 u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z927 90),Z4705,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1582,Z5480,Z1582,Z1582⟩,⟨(R u49 Z2492 49),(R Z6777 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1098,(R Z4918 u78 78),Z1098,Z1098⟩,⟨Z1784,Z5806,Z1784,Z1784⟩,⟨(R u120 Z2667 120),(R (R Z7058 u16 16) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z394,Z4002,Z394,Z394⟩,⟨(R Z1222 u23 23),(R Z5092 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2044,Z6198,Z2044,Z2044⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7328 u16 16) u118 118),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z617 u92 92),Z4322,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1409 u92 92),Z5284,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2237 107),Z6438,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3270 64),Z7454,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,(R Z4757 u78 78),Z991,Z991⟩,⟨Z1608,Z5666,Z1608,Z1608⟩,⟨(R u113 Z2521 113),Z6853,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3769,Z285,Z285⟩,⟨Z1114,Z4954,Z1114,Z1114⟩,⟨Z1852,Z5972,Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R Z7176 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,⟨Z1238,(R Z5148 u78 78),Z1238,Z1238⟩,⟨(R u120 Z2085 120),(R Z6260 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3028 107),(R Z7348 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z697 u16 16),Z4490,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1439 u26 26),Z5322,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2269 107),(R Z6534 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z7534,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R Z7646 u92 92),(R u1 Z8 1)⟩,⟨Z822,Z4564,Z822,Z822⟩,⟨Z1515,Z5403,Z1515,Z1515⟩,⟨(R u109 Z2321 109),(R Z6614 u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z166,Z3613,Z166,Z166⟩,⟨Z1018,Z4808,Z1018,Z1018⟩,⟨(R u64 Z1638 64),Z5722,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2579 49),(R Z6930 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,Z3842,Z348,Z348⟩,⟨(R u87 Z1177 87),Z5020,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1890,Z6052,Z1890,Z1890⟩,⟨(R u120 Z2821 120),(R Z7295 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4180 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1340 90),Z5197,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2176,Z6332,Z2176,Z2176⟩,⟨(R Z3099 u128 128),(R Z7381 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R (R Z7737 u92 92) u118 118),(R u65 Z30 65)⟩,⟨Z883,Z4662,Z883,Z883⟩,⟨(R u126 (R u90 Z1552 90) 126),Z5459,(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6742,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,Z3656,Z190,Z190⟩,⟨(R Z1064 u23 23),Z4875,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5769,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2649 u56 56),(R Z6978 u118 118),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1193 87),(R Z5070 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2000,Z6138,Z2000,Z2000⟩,⟨(R u49 Z2902 49),(R Z7313 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4243,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1363,Z5257,Z1363,Z1363⟩,⟨(R u43 Z2224 43),Z6402,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7419 u118 118),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z958 u23 23),Z4726,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1591,Z5494,Z1591,Z1591⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z5838,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2673 120),Z7073,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z398,Z4026,Z398,Z398⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5097 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2049,Z6214,Z2049,Z2049⟩,⟨(R u126 Z2984 126),(R (R Z7333 u16 16) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4334,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1419,Z5298,Z1419,Z1419⟩,⟨(R u107 Z2241 107),Z6458,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7458,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R Z4765 u78 78),Z995,Z995⟩,⟨(R u87 Z1612 87),Z5679,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2525 49),(R Z6870 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3797,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,Z4960,Z1124,Z1124⟩,⟨Z1859,(R Z5989 u92 92),Z1859,Z1859⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7181 u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,⟨(R u120 Z1243 120),(R Z5154 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u102 Z2090 102),(R Z6274 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u107 Z3037 107),(R (R Z7355 u16 16) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4503,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1470,Z5353,Z1470,Z1470⟩,⟨(R u107 Z2273 107),(R Z6550 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,(R Z7568 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,Z7653,(R u1 Z16 1)⟩,⟨(R Z826 u78 78),Z4577,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1519,Z5411,Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z6634,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3617,Z174,Z174⟩,⟨Z1025,Z4844,Z1025,Z1025⟩,⟨Z1654,Z5738,Z1654,Z1654⟩,⟨(R u113 Z2602 113),Z6937,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3848,Z357,Z357⟩,⟨(R u87 Z1181 87),Z5041,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6068,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u87 Z2833 87),(R Z7299 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4196,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1350 90),Z5207,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2201,Z6350,Z2201,Z2201⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7390 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7772 u118 118),(R u1 Z36 1)⟩,⟨Z906,Z4674,Z906,Z906⟩,⟨(R u126 Z1560 126),Z5466,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R Z2457 u16 16),(R Z6765 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨(R u87 Z1070 87),Z4895,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1755,Z5776,Z1755,Z1755⟩,⟨(R Z2653 u56 56),Z7004,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z384,Z3886,Z384,Z384⟩,⟨(R u87 Z1197 87),(R Z5078 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2012,Z6158,Z2012,Z2012⟩,⟨(R u113 Z2937 113),(R Z7320 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z593,Z4254,Z593,Z593⟩,⟨Z1371,Z5267,Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z6412 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z967 87),Z4736,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1600 87),Z5502,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2506 113),Z6823,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3758,Z261,Z261⟩,⟨Z1106,Z4937,Z1106,Z1106⟩,⟨Z1833,Z5846,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z7128 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,⟨(R u87 Z1230 87),(R Z5128 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2067,(R Z6234 u16 16),Z2067,Z2067⟩,⟨(R u126 Z2989 126),(R Z7337 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4350,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1423,Z5306,Z1423,Z1423⟩,⟨(R u43 Z2245 43),(R Z6480 u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3320,(R Z7502 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z4779,Z999,Z999⟩,⟨(R u87 Z1616 87),Z5693,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2529 49),(R Z6901 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3811,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1132,Z4992,Z1132,Z1132⟩,⟨Z1875,Z5998,Z1875,Z1875⟩,⟨Z2787,(R Z7186 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z488 90),Z4120,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1254,(R Z5164 u78 78),Z1254,Z1254⟩,⟨(R u120 Z2094 120),Z6294,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3045 107),(R Z7362 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z772,Z4516,Z772,Z772⟩,⟨Z1477,Z5362,Z1477,Z1477⟩,⟨(R u107 Z2277 107),(R Z6562 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3373,(R Z7588 u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7657,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4586,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1533,Z5445,Z1533,Z1533⟩,⟨(R u45 Z2330 45),(R Z6694 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z181,Z3633,Z181,Z181⟩,⟨Z1034,Z4854,Z1034,Z1034⟩,⟨(R (R Z1673 u92 92) u128 128),Z5746,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),Z6959,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z365,Z3859,Z365,Z365⟩,⟨(R u87 Z1185 87),Z5048,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z1976 102),Z6110,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2885 120),(R (R Z7303 u16 16) u118 118),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4214,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5213,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2205,(R Z6364 u92 92),Z2205,Z2205⟩,⟨(R u45 Z3121 45),(R Z7401 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7783 u118 118),(R u1 Z40 1)⟩,⟨Z922,Z4690,Z922,Z922⟩,⟨Z1575,Z5472,Z1575,Z1575⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z6769 u16 16) u92 92),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1093,(R Z4906 u78 78),Z1093,Z1093⟩,⟨(R u102 Z1770 102),Z5787,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u120 Z2661 120),(R Z7053 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z390,Z3986,Z390,Z390⟩,⟨Z1212,(R Z5085 u78 78),Z1212,Z1212⟩,⟨Z2021,Z6178,Z2021,Z2021⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7324 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),Z4294,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,Z5274,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z6422,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3260 u128 128),(R Z7447 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R u87 Z980 87),Z4750,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1604,Z5660,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z6848,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3762,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,Z4946,Z1110,Z1110⟩,⟨Z1841,Z5861,Z1841,Z1841⟩,⟨(R u49 Z2700 49),Z7142,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,⟨(R u120 (R u87 Z1234 87) 120),(R Z5138 u78 78),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R u102 Z2079 102),(R Z6244 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u43 Z3005 43),(R (R Z7343 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z692 u16 16),Z4366,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1433,Z5317,Z1433,Z1433⟩,⟨(R u43 Z2249 43),Z6510,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,(R Z7522 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3591,Z158,Z158⟩,⟨Z1003,Z4787,Z1003,Z1003⟩,⟨Z1625,Z5701,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z6920 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3817,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1142,Z5002,Z1142,Z1142⟩,⟨Z1882,Z6006,Z1882,Z1882⟩,⟨(R (R Z2811 u23 23) u56 56),Z7229,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4150 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1279 u26 26),(R Z5178 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6304,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3061,(R (R Z7366 u16 16) u118 118),Z3061,Z3061⟩⟩,⟨⟨Z808,Z4532,Z808,Z808⟩,⟨Z1492,Z5375,Z1492,Z1492⟩,⟨(R u45 Z2299 45),(R Z6585 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R Z7619 u118 118),(R u1 Z4 1)⟩,⟨Z813,Z4552,Z813,Z813⟩,⟨Z1503,Z5387,Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z6592,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z163,Z3608,Z163,Z163⟩,⟨Z1009,Z4801,Z1009,Z1009⟩,⟨(R u64 Z1632 64),Z5712,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2558 113),(R Z6926 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3824,Z341,Z341⟩,⟨(R Z1147 u118 118),Z5015,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1887,(R Z6040 u16 16),Z1887,Z1887⟩,⟨(R u120 Z2818 120),Z7281,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4170 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1306,(R Z5191 u78 78),Z1306,Z1306⟩,⟨Z2172,Z6318,Z2172,Z2172⟩,⟨Z3076,(R Z7375 u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3455,(R Z7733 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4618,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1547,Z5454,Z1547,Z1547⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6725,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z187,Z3652,Z187,Z187⟩,⟨(R Z1041 u92 92),Z4863,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5758,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R Z6972 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z375 u16 16),Z3864,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1190 87),(R Z5063 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z6130 u92 92),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7309 u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z579,Z4236,Z579,Z579⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z6382,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3147 109),Z7414,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4706,Z932,Z932⟩,⟨Z1584,Z5489,Z1584,Z1584⟩,⟨(R u49 Z2493 49),Z6784,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1099,(R Z4920 u78 78),Z1099,Z1099⟩,⟨(R u43 Z1789 43),Z5808,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,(R Z7059 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z395,Z4004,Z395,Z395⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5093 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2046,Z6202,Z2046,Z2046⟩,⟨(R u126 Z2973 126),(R Z7329 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨(R Z1410 u92 92),Z5293,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),Z6440,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3271 64),Z7455,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R Z4758 u78 78),Z992,Z992⟩,⟨(R u87 Z1609 87),Z5667,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2522,Z6857,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z286 102),Z3793,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1115,Z4955,Z1115,Z1115⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨(R Z2731 u118 118),(R Z7177 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨Z1239,(R Z5150 u78 78),Z1239,Z1239⟩,⟨(R u120 (R u102 Z2087 102) 120),(R Z6264 u16 16),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R u107 Z3031 107),(R Z7351 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z724,Z4492,Z724,Z724⟩,⟨Z1466,Z5324,Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6536 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3341,(R Z7535 u118 118),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7647 u92 92),(R u1 Z9 1)⟩,⟨Z823,Z4566,Z823,Z823⟩,⟨Z1516,Z5405,Z1516,Z1516⟩,⟨(R u109 Z2322 109),(R Z6616 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z167,Z3614,Z167,Z167⟩,⟨Z1019,Z4810,Z1019,Z1019⟩,⟨(R u64 Z1640 64),Z5724,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2587 49),Z6933,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z3843,Z353,Z353⟩,⟨(R u87 Z1178 87),Z5026,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1904 45),Z6056,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7296 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4186 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1341 90),Z5198,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(R Z6334 u118 118),Z2177,Z2177⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7383 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7738 u92 92),(R u65 Z32 65)⟩,⟨Z895,Z4664,Z895,Z895⟩,⟨(R u126 Z1554 126),Z5461,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z191,Z3660,Z191,Z191⟩,⟨(R Z1065 u23 23),Z4889,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5771,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2650 u56 56),(R Z6992 u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨(R u87 Z1194 87),(R Z5072 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2003,Z6140,Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R Z7314 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z589,Z4244,Z589,Z589⟩,⟨Z1364,Z5258,Z1364,Z1364⟩,⟨(R u43 Z2225 43),Z6404,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R Z7424 u92 92),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u23 23),Z4728,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1594 u23 23),Z5496,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2500 49),Z6809,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3737,Z244,Z244⟩,⟨Z1103,Z4932,Z1103,Z1103⟩,⟨(R u107 Z1819 107),Z5840,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,Z7086,Z2674,Z2674⟩⟩,⟨⟨Z399,Z4028,Z399,Z399⟩,⟨(R Z1227 u56 56),(R Z5099 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2054,(R Z6218 u118 118),Z2054,Z2054⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7334 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4336,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1420,Z5300,Z1420,Z1420⟩,⟨Z2242,Z6460,Z2242,Z2242⟩,⟨Z3317,(R Z7464 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R Z4767 u78 78),Z996,Z996⟩,⟨(R u87 Z1613 87),Z5688,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1126,Z4961,Z1126,Z1126⟩,⟨Z1862,(R Z5991 u92 92),Z1862,Z1862⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z7182 u16 16),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z477,Z4110,Z477,Z477⟩,⟨(R u120 Z1245 120),(R Z5156 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R Z6276 u16 16),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R u107 Z3041 107),(R (R Z7356 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4504,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1471,Z5357,Z1471,Z1471⟩,⟨(R u107 Z2274 107),(R Z6552 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3357,Z7569,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7654,(R u1 Z18 1)⟩,⟨(R Z827 u78 78),Z4578,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1521,Z5416,Z1521,Z1521⟩,⟨(R u109 Z2326 109),(R Z6674 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3618,Z175,Z175⟩,⟨Z1027,Z4846,Z1027,Z1027⟩,⟨Z1659,Z5740,Z1659,Z1659⟩,⟨(R u113 Z2603 113),Z6938,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z359,Z3849,Z359,Z359⟩,⟨(R u87 Z1182 87),Z5042,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6072,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u120 Z2872 120),(R Z7300 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4206,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1351 90),Z5210,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2202 u110 110),Z6356,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7393 u16 16) u118 118),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7773,(R u1 Z37 1)⟩,⟨(R Z907 u26 26),Z4676,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u126 (R u90 Z1563 90) 126),Z5467,(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨Z2479,(R Z6766 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1071 87),Z4897,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1756 u38 38),Z5778,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2654 u56 56),(R Z7005 u118 118),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z385,Z3888,Z385,Z385⟩,⟨(R u87 Z1198 87),(R Z5079 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2017,Z6160,Z2017,Z2017⟩,⟨Z2942,(R Z7321 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z596,Z4256,Z596,Z596⟩,⟨Z1378,Z5268,Z1378,Z1378⟩,⟨(R u107 Z2229 107),Z6414,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3220 64),(R Z7430 u118 118),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z968 87),Z4741,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1601,Z5507,Z1601,Z1601⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨Z1107,Z4940,Z1107,Z1107⟩,⟨Z1837,Z5851,Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z7138,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,⟨(R u120 (R u87 Z1231 87) 120),(R Z5133 u78 78),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u102 Z2076 102),(R Z6236 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7338 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4352,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1430,Z5311,Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z6494 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,Z7503,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z4781,Z1000,Z1000⟩,⟨Z1617,Z5695,Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z6917 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨Z1133,Z4997,Z1133,Z1133⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,⟨Z2801,Z7193,Z2801,Z2801⟩⟩,⟨⟨(R u90 Z495 90),(R Z4122 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1275 u26 26),(R Z5173 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2095 120),Z6296,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3047,(R Z7363 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z773,Z4520,Z773,Z773⟩,⟨Z1483,Z5363,Z1483,Z1483⟩,⟨(R u107 Z2278 107),Z6570,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3375,(R (R Z7593 u92 92) u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,Z7658,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4588,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1540 u26 26),Z5448,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 Z2333 45),(R Z6696 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3635,Z182,Z182⟩,⟨(R Z1036 u92 92),Z4856,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5751,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R Z6961 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨(R u87 Z1186 87),Z5050,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z1982 102),Z6112,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(R Z7304 u16 16),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨(R (R u90 Z1355 90) u92 92),Z5217,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R Z2206 u110 110),Z6366,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7402,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7787 u118 118),(R u1 Z41 1)⟩,⟨(R u90 Z923 90),Z4692,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1576,Z5474,Z1576,Z1576⟩,⟨(R Z2486 u128 128),(R Z6770 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z207 1),Z3708,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,(R Z4910 u78 78),Z1095,Z1095⟩,⟨(R u102 Z1774 102),Z5801,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2663,(R Z7054 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z391,Z3988,Z391,Z391⟩,⟨Z1213,(R Z5087 u78 78),Z1213,Z1213⟩,⟨Z2032,Z6182,Z2032,Z2032⟩,⟨(R (R Z2969 u26 26) u62 62),(R Z7325 u16 16),(R (R Z2969 u26 26) u62 62),(R (R Z2969 u26 26) u62 62)⟩⟩,⟨⟨(R Z614 u92 92),Z4296,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1397,Z5276,Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z6426,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3261 u128 128),(R Z7448 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R Z4751 u78 78),Z986,Z986⟩,⟨Z1605,Z5662,Z1605,Z1605⟩,⟨(R u113 Z2514 113),Z6849,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1111,Z4947,Z1111,Z1111⟩,⟨Z1847,Z5867,Z1847,Z1847⟩,⟨(R u113 Z2718 113),(R Z7173 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1235 87),(R Z5143 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u120 Z2081 120),(R Z6248 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u43 Z3009 43),(R Z7344 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z693 u16 16),Z4368,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1434 u26 26),Z5318,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2250 43),Z6514,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,(R Z7526 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3598,Z159,Z159⟩,⟨Z1004,Z4789,Z1004,Z1004⟩,⟨Z1626,Z5706,Z1626,Z1626⟩,⟨(R u113 Z2551 113),(R Z6921 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3818,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1143 u118 118),Z5009,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1883,Z6007,Z1883,Z1883⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7248 u92 92),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4152 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1281 90),(R Z5180 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3063 64),(R Z7367 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z809,Z4534,Z809,Z809⟩,⟨Z1493,Z5377,Z1493,Z1493⟩,⟨(R u45 Z2300 45),(R Z6586 u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3388,Z7600,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z7634,(R u1 Z5 1)⟩,⟨Z820,Z4554,Z820,Z820⟩,⟨Z1513,Z5389,Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z164,Z3609,Z164,Z164⟩,⟨Z1015,Z4803,Z1015,Z1015⟩,⟨(R u64 Z1634 64),Z5714,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2575,(R Z6927 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z343 87),Z3825,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1175 87),Z5016,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1888,Z6044,Z1888,Z1888⟩,⟨(R u120 Z2819 120),(R Z7293 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4172 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1338 90),Z5193,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2174,Z6320,Z2174,Z2174⟩,⟨Z3080,(R Z7378 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7734 u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 Z1549 126),Z5455,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,Z3653,Z188,Z188⟩,⟨Z1042,Z4865,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5760,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,Z6973,Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),Z3866,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1191 87),(R Z5064 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z6132 u92 92),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R Z7310 u16 16) u92 92),(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4241,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1361,Z5253,Z1361,Z1361⟩,⟨(R u43 Z2219 43),(R Z6386 u118 118),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 Z3191 126),Z7415,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4707,Z936,Z936⟩,⟨Z1585,Z5491,Z1585,Z1585⟩,⟨(R u49 Z2495 49),Z6787,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1100,Z4922,Z1100,Z1100⟩,⟨(R u43 Z1793 43),Z5810,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2671 120),(R Z7062 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z396,Z4008,Z396,Z396⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5095 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2047,Z6206,Z2047,Z2047⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7330 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4330,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1411 u92 92),Z5295,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2239 107),Z6442,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3274 64),Z7456,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R Z4761 u78 78),Z993,Z993⟩,⟨Z1610,Z5669,Z1610,Z1610⟩,⟨(R u49 Z2523 49),Z6863,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3794,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1122,Z4956,Z1122,Z1122⟩,⟨Z1856,Z5984,Z1856,Z1856⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R Z7178 u16 16) u92 92),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z466,Z4098,Z466,Z466⟩,⟨(R u120 Z1240 120),(R Z5151 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u102 Z2088 102),(R Z6269 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u107 Z3033 107),(R (R Z7353 u16 16) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4494,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1467,Z5326,Z1467,Z1467⟩,⟨(R u107 Z2271 107),(R Z6538 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,Z7536,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R (R Z7648 u92 92) u118 118),(R u1 Z12 1)⟩,⟨(R Z824 u78 78),Z4570,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1517,Z5407,Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z6618,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3615,Z172,Z172⟩,⟨Z1021,Z4812,Z1021,Z1021⟩,⟨(R u64 Z1643 64),Z5735,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2588 49),Z6934,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3845,Z354,Z354⟩,⟨(R u87 Z1179 87),Z5028,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1913 u38 38),(R Z6064 u92 92),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7297 u16 16) u92 92),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4188 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1342 90),Z5203,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(R Z6336 u118 118),Z2178,Z2178⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7386 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R Z7739 u92 92),(R u65 Z34 65)⟩,⟨(R Z904 u26 26),Z4670,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u90 Z1556 90),Z5463,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6758,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z192,Z3665,Z192,Z192⟩,⟨Z1067,Z4891,Z1067,Z1067⟩,⟨Z1731,Z5773,Z1731,Z1731⟩,⟨(R Z2651 u56 56),(R (R Z6997 u92 92) u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z381,Z3881,Z381,Z381⟩,⟨(R u87 Z1195 87),(R Z5073 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2006,(R Z6154 u118 118),Z2006,Z2006⟩,⟨(R u113 Z2930 113),(R Z7315 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4250,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1365,Z5263,Z1365,Z1365⟩,⟨(R u107 Z2226 107),Z6406,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),Z7425,(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R Z4733 u78 78),Z960,Z960⟩,⟨(R Z1596 u23 23),Z5498,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u49 Z2502 49),Z6812,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1104,Z4934,Z1104,Z1104⟩,⟨(R u107 Z1827 107),Z5842,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2678,Z7098,Z2678,Z2678⟩⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,⟨(R u87 Z1228 87),(R Z5101 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2056,Z6222,Z2056,Z2056⟩,⟨Z2986,(R Z7335 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z659 109),Z4346,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1421,Z5302,Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z6464,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R Z7475 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z4774,Z997,Z997⟩,⟨Z1614,Z5690,Z1614,Z1614⟩,⟨(R u49 Z2527 49),Z6872,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1127,Z4963,Z1127,Z1127⟩,⟨Z1863,(R Z5992 u92 92),Z1863,Z1863⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z7183 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),Z4112,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u120 Z1246 120),(R Z5160 u78 78),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2092 120),(R (R Z6278 u16 16) u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3042 107),(R (R Z7357 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z750,Z4510,Z750,Z750⟩,⟨Z1474,Z5358,Z1474,Z1474⟩,⟨(R u107 Z2275 107),(R (R Z6554 u92 92) u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3359,Z7570,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7655,(R u65 Z19 65)⟩,⟨Z828,Z4579,Z828,Z828⟩,⟨Z1522,Z5443,Z1522,Z1522⟩,⟨(R u109 Z2327 109),Z6682,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z176,Z3620,Z176,Z176⟩,⟨Z1028,Z4848,Z1028,Z1028⟩,⟨Z1665,Z5742,Z1665,Z1665⟩,⟨(R u113 Z2604 113),(R Z6942 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨(R u87 Z1183 87),Z5044,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1930 109),(R Z6088 u118 118),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2873 120),(R Z7301 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4208,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1352 90),Z5211,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2203 u110 110),Z6358,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3105,(R Z7395 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z7778 u118 118),(R u1 Z38 1)⟩,⟨(R Z908 u26 26),Z4682,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1572,Z5468,Z1572,Z1572⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z6767 u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z199 1),Z3684,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 Z1072 87),Z4902,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1768 102),Z5780,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u120 Z2659 120),(R Z7012 u118 118),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z386,(R Z3978 u78 78),Z386,Z386⟩,⟨(R u87 Z1199 87),(R Z5081 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2018,(R Z6172 u16 16),Z2018,Z2018⟩,⟨Z2946,(R (R Z7322 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z602,Z4274,Z602,Z602⟩,⟨Z1383,Z5271,Z1383,Z1383⟩,⟨(R u107 Z2230 107),Z6418,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3237,(R Z7444 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z4746,Z970,Z970⟩,⟨Z1602,Z5653,Z1602,Z1602⟩,⟨(R u113 Z2509 113),(R Z6839 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨Z1838,Z5854,Z1838,Z1838⟩,⟨(R u49 Z2693 49),Z7140,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z404,(R Z4050 u78 78),Z404,Z404⟩,⟨(R u87 Z1232 87),(R Z5135 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u102 Z2077 102),(R Z6240 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7339 u16 16) u118 118),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z665 u78 78),Z4358,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1431,Z5315,Z1431,Z1431⟩,⟨(R u43 Z2247 43),Z6502,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3322,Z7507,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3587,Z139,Z139⟩,⟨Z1001,Z4783,Z1001,Z1001⟩,⟨(R u87 Z1618 87),Z5697,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2531 49),(R Z6918 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3814,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1135,Z4999,Z1135,Z1135⟩,⟨Z1878,Z6002,Z1878,Z1878⟩,⟨(R (R Z2809 u23 23) u56 56),Z7206,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4143 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1276 u26 26),(R Z5175 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2102,Z6298,Z2102,Z2102⟩,⟨Z3052,(R Z7364 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z775,Z4528,Z775,Z775⟩,⟨Z1489,Z5368,Z1489,Z1489⟩,⟨(R u45 Z2297 45),Z6572,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3376,Z7597,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z7661,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5449,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 Z2336 45),Z6702,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z184,Z3637,Z184,Z184⟩,⟨(R Z1037 u92 92),Z4858,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1675 u128 128),Z5754,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2614 113),Z6962,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,⟨(R u87 Z1187 87),Z5055,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),Z6118,(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R Z7305 u16 16),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z567,Z4228,Z567,Z567⟩,⟨(R (R u90 Z1356 90) u92 92),Z5219,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u43 Z2211 43),Z6368,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7406,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7791 u118 118),(R u1 Z42 1)⟩,⟨(R u90 Z924 90),Z4698,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1578,Z5476,Z1578,Z1578⟩,⟨(R u49 Z2490 49),(R Z6773 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3710,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,(R Z4911 u78 78),Z1096,Z1096⟩,⟨(R u102 Z1776 102),Z5802,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u120 Z2665 120),(R Z7055 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z392,Z3990,Z392,Z392⟩,⟨Z1215,(R Z5090 u78 78),Z1215,Z1215⟩,⟨Z2041,Z6190,Z2041,Z2041⟩,⟨(R Z2970 u26 26),(R Z7326 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z615 u92 92),Z4304,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1407 u92 92),Z5280,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2235 107),Z6430,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3262 u128 128),(R (R Z7449 u92 92) u118 118),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R Z4752 u78 78),Z989,Z989⟩,⟨(R u87 Z1606 87),Z5663,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2518 113),Z6850,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3765,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1112,Z4949,Z1112,Z1112⟩,⟨Z1849,Z5903,Z1849,Z1849⟩,⟨(R u113 Z2720 113),(R Z7174 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4076,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u120 (R u87 Z1236 87) 120),(R Z5145 u78 78),(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u120 Z2083 120),(R (R Z6254 u16 16) u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u43 Z3016 43),(R Z7346 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z694 u16 16),Z4472,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1435 u26 26),Z5320,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2251 43),(R Z6518 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,Z7532,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3599,Z160,Z160⟩,⟨Z1006,Z4794,Z1006,Z1006⟩,⟨Z1627,Z5708,Z1627,Z1627⟩,⟨(R u113 Z2552 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨(R Z1144 u118 118),Z5011,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1884,Z6008,Z1884,Z1884⟩,⟨(R u120 Z2815 120),(R Z7251 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z512,(R Z4154 u78 78),Z512,Z512⟩,⟨(R u90 Z1283 90),(R Z5182 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3065 64),(R Z7368 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z810,Z4536,Z810,Z810⟩,⟨Z1497,Z5379,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R Z6587 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3390,(R Z7601 u118 118),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R Z7643 u92 92),(R u1 Z6 1)⟩,⟨Z821,Z4562,Z821,Z821⟩,⟨Z1514,Z5398,Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z6612,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z165,Z3610,Z165,Z165⟩,⟨Z1016,Z4804,Z1016,Z1016⟩,⟨Z1636,Z5716,Z1636,Z1636⟩,⟨(R u49 Z2576 49),(R (R Z6928 u16 16) u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3830,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1176 87),Z5018,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1889,Z6050,Z1889,Z1889⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7294 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4178 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1339 90),Z5196,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2175,Z6330,Z2175,Z2175⟩,⟨Z3092,(R (R Z7379 u16 16) u118 118),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7736 u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 Z1550 90),Z5457,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6739,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3654,Z189,Z189⟩,⟨(R Z1063 u23 23),Z4867,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5768,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,Z6974,Z2648,Z2648⟩⟩,⟨⟨(R Z378 u16 16),Z3868,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1192 87),(R Z5068 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1999,Z6136,Z1999,Z1999⟩,⟨(R u49 Z2895 49),(R Z7311 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4242,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1362,Z5255,Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z6394,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),Z7417,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u23 23),Z4708,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1588,Z5493,Z1588,Z1588⟩,⟨(R u49 Z2496 49),Z6797,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨(R u107 Z1815 107),Z5815,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2672 120),(R Z7066 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z397,Z4010,Z397,Z397⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5096 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2048,Z6209,Z2048,Z2048⟩,⟨(R u126 Z2983 126),(R Z7332 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4332,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1418,Z5297,Z1418,Z1418⟩,⟨(R u107 Z2240 107),(R Z6456 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3283 64),(R Z7457 u118 118),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z994,(R Z4763 u78 78),Z994,Z994⟩,⟨Z1611,Z5671,Z1611,Z1611⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3795,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1123,Z4959,Z1123,Z1123⟩,⟨Z1858,Z5986,Z1858,Z1858⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7179 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z470,Z4102,Z470,Z470⟩,⟨(R u120 Z1242 120),(R Z5152 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z6272 u16 16),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R u107 Z3035 107),(R (R Z7354 u16 16) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4496,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1468,Z5352,Z1468,Z1468⟩,⟨(R u107 Z2272 107),(R Z6540 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,Z7537,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7652,(R u1 Z14 1)⟩,⟨(R Z825 u78 78),Z4572,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1518,Z5409,Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z6624,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z173,Z3616,Z173,Z173⟩,⟨Z1022,Z4839,Z1022,Z1022⟩,⟨(R Z1646 u16 16),Z5737,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2591 49),(R Z6936 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,Z3847,Z356,Z356⟩,⟨(R u87 Z1180 87),Z5039,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6066,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2828 87),(R Z7298 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4194,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1343 90),Z5205,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2179,Z6338,Z2179,Z2179⟩,⟨(R Z3102 u92 92),(R (R Z7388 u16 16) u118 118),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7743 u92 92),Z35⟩,⟨(R Z905 u26 26),Z4672,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u126 (R u90 Z1558 90) 126),Z5464,(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z193,Z3680,Z193,Z193⟩,⟨(R Z1068 u23 23),Z4893,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1754 u38 38),Z5774,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2652,Z7001,Z2652,Z2652⟩⟩,⟨⟨Z382,Z3885,Z382,Z382⟩,⟨(R u87 Z1196 87),(R Z5076 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2008,(R Z6156 u118 118),Z2008,Z2008⟩,⟨(R u113 Z2934 113),(R Z7318 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4252,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1367,Z5265,Z1367,Z1367⟩,⟨(R u107 Z2227 107),(R Z6410 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z7426,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z962 u23 23),Z4735,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1599,Z5500,Z1599,Z1599⟩,⟨(R u49 Z2505 49),Z6820,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3756,Z255,Z255⟩,⟨Z1105,Z4936,Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z5844,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,Z7109,Z2681,Z2681⟩⟩,⟨⟨Z401,Z4032,Z401,Z401⟩,⟨(R u87 Z1229 87),(R Z5127 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2058,Z6226,Z2058,Z2058⟩,⟨(R u90 Z2988 90),(R Z7336 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 Z660 109),Z4348,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1422,Z5304,Z1422,Z1422⟩,⟨(R u43 Z2244 43),Z6476,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z4778,Z998,Z998⟩,⟨(R u87 Z1615 87),Z5692,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2528 49),Z6892,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3810,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1129,Z4965,Z1129,Z1129⟩,⟨Z1873,Z5994,Z1873,Z1873⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R Z7184 u16 16) u118 118),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z483 u26 26),Z4118,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u120 Z1247 120),(R Z5162 u78 78),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2093,(R (R Z6280 u16 16) u118 118),Z2093,Z2093⟩,⟨(R u107 Z3044 107),(R (R Z7360 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z758,Z4514,Z758,Z758⟩,⟨Z1475,Z5360,Z1475,Z1475⟩,⟨(R u107 Z2276 107),(R Z6558 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R Z7574 u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R Z7656 u118 118),(R u65 Z20 65)⟩,⟨(R Z829 u78 78),Z4580,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1527,Z5444,Z1527,Z1527⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6690 u118 118),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z178,Z3632,Z178,Z178⟩,⟨Z1031,Z4849,Z1031,Z1031⟩,⟨(R Z1672 u92 92),Z5744,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2605 113),Z6950,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z363,Z3858,Z363,Z363⟩,⟨(R u87 Z1184 87),Z5046,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z1973 102),(R Z6108 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2876 120),(R Z7302 u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4212,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1353 90),Z5212,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2204 u110 110),(R Z6362 u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u45 Z3119 45),Z7399,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7779,(R u1 Z39 1)⟩,⟨(R u90 Z920 90),Z4684,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1573,Z5470,Z1573,Z1573⟩,⟨(R (R Z2484 u110 110) u128 128),(R Z6768 u16 16),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1082 87),(R Z4905 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1769 102),Z5782,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u120 Z2660 120),(R Z7037 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z387,Z3984,Z387,Z387⟩,⟨Z1201,(R Z5083 u78 78),Z1201,Z1201⟩,⟨Z2020,Z6174,Z2020,Z2020⟩,⟨Z2949,(R Z7323 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z609,Z4276,Z609,Z609⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z6420,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u128 128),(R Z7445 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z979 87),Z4748,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1603 87),Z5658,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2511 113),(R Z6842 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3761,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1109,Z4943,Z1109,Z1109⟩,⟨Z1840,Z5856,Z1840,Z1840⟩,⟨(R u49 Z2694 49),(R Z7141 u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,⟨(R u87 Z1233 87),(R Z5137 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z6242 u16 16),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨Z2999,(R Z7341 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z688,Z4360,Z688,Z688⟩,⟨Z1432,Z5316,Z1432,Z1432⟩,⟨(R u43 Z2248 43),Z6506,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3324,Z7513,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z1002,Z4784,Z1002,Z1002⟩,⟨Z1621,Z5699,Z1621,Z1621⟩,⟨(R u49 Z2532 49),(R Z6919 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3816,Z331,Z331⟩,⟨Z1138,Z5001,Z1138,Z1138⟩,⟨Z1879,Z6005,Z1879,Z1879⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7228 u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4148 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1278 u26 26),(R Z5177 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6300,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3056,(R Z7365 u16 16),Z3056,Z3056⟩⟩,⟨⟨Z776,Z4530,Z776,Z776⟩,⟨Z1490,Z5372,Z1490,Z1490⟩,⟨(R u45 Z2298 45),Z6582,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7663 u118 118),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4604,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5451,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨(R Z1039 u92 92),Z4861,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5755,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2616 113),Z6963,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨(R u87 Z1188 87),(R Z5057 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R u102 Z1991 102) u110 110),Z6120,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u120 (R Z2889 u118 118) 120),(R Z7307 u16 16),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨Z568,Z4232,Z568,Z568⟩,⟨(R (R u90 Z1357 90) u92 92),Z5221,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2212 43),Z6370,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7411,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z926 90),Z4700,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1579,Z5478,Z1579,Z1579⟩,⟨(R u49 Z2491 49),(R Z6774 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1097,(R Z4916 u78 78),Z1097,Z1097⟩,⟨Z1781,Z5804,Z1781,Z1781⟩,⟨(R u120 Z2666 120),(R Z7056 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z393,Z3992,Z393,Z393⟩,⟨Z1218,(R Z5091 u78 78),Z1218,Z1218⟩,⟨Z2043,(R Z6194 u92 92),Z2043,Z2043⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7327 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z616 u92 92),Z4310,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1408 u92 92),Z5282,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2236 107),(R Z6434 u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3263,Z7453,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R Z4753 u78 78),Z990,Z990⟩,⟨(R u87 Z1607 87),Z5665,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2520 113),(R Z6852 u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3767,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1113,Z4951,Z1113,Z1113⟩,⟨Z1850,(R Z5968 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2725 113),(R Z7175 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 (R u87 Z1237 87) 120),(R Z5147 u78 78),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2084,(R (R Z6256 u16 16) u92 92),Z2084,Z2084⟩,⟨(R u43 Z3018 43),(R Z7347 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z695 u16 16),Z4488,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1437 u26 26),Z5321,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2252 43),Z6526,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3601,Z161,Z161⟩,⟨Z1007,Z4796,Z1007,Z1007⟩,⟨(R u64 Z1629 64),Z5710,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2556 113),(R Z6923 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3821,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1145 u118 118),Z5012,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨(R u120 Z2816 120),Z7258,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4164 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1284 90),(R Z5184 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6314,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3067,(R Z7370 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z811,Z4544,Z811,Z811⟩,⟨Z1500,Z5381,Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R Z6588 u118 118),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,Z7602,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30469 ok30469)
