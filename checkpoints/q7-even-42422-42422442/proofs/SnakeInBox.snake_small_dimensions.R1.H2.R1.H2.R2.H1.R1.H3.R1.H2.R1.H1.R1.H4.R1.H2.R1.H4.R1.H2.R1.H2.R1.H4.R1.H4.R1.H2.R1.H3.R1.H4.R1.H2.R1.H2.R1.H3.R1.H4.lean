import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s39905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833403) (lf 846770192460890124) (lf 57349)) (node (lf 128105521160357) (lf 918813493921603600) (lf 9445795908718429044778) (lf 128105521160357)) (node (lf 1663171) (lf 7379562407478526738462) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1004406080123928584) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111941) (lf 17248952545) (lf 9445561706144642564110) (lf 110512261111941)) (node (lf 1974441) (lf 1008906383028650038) (lf 8707800054874742849596) (lf 1974441)) (node (lf 1663051) (lf 7600977385056530694184) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1153037514090479652) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957257) (lf 3391797) (lf 7674593222366639472676) (lf 5435957257)) (node (lf 101717107859607) (lf 1117015865977405536) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750395921) (lf 8855274924974350483510) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 738665108095467528) (lf 15906676941) (lf 15906676941))) (node (node (lf 999903581552427150) (lf 3309923) (lf 9445795905419894161444) (lf 999903581552427150)) (node (lf 4362575917) (lf 7527172381168909221904) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038938879508502) (lf 8855365002464456196160) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 9002839845076273135624) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 17248985325) (lf 882806686598234124) (lf 1597579)) (node (lf 15772115115) (lf 864780749256523806) (lf 7674701316454277955634) (lf 15772115115)) (node (lf 8412634141899923931268) (lf 8265060166213724373022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 122608163454988) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3514795) (lf 8707601874500905631764) (lf 13624500363)) (node (lf 3959873587) (lf 1080966176089964602) (lf 9445831948510564352062) (lf 3959873587)) (node (lf 59928551661581) (lf 7527091331768779194412) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487591464) (lf 1062972119015325738) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 696341) (lf 3408193) (lf 9445498667844487168036) (lf 696341)) (node (lf 66524816023607) (lf 8264852992934283558928) (lf 66524816023607) (lf 66524816023607)) (node (lf 132505178595473) (lf 8855364996966898057270) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 6789068426640514777096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351843) (lf 3309935) (lf 8707691956389057855526) (lf 1351843)) (node (lf 69823350956063) (lf 9150512881256066826256) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777753) (lf 8855355999663247949896) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9445615746041636225032) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 115457101795695841518534718) (lf 1044942872669356044) (lf 13221568645)) (node (lf 12684992683) (lf 837761900606865448) (lf 8560136028093227171896) (lf 12684992683)) (node (lf 57729259987013) (lf 9150666011339979096094) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1004406080526581774) (lf 1876069) (lf 1876069))) (node (node (lf 81605370651179753903570950) (lf 3326223) (lf 9002812830075578630164) (lf 81605370651179753903570950)) (node (lf 4094058517) (lf 1080969471201902627) (lf 9445831971600308535400) (lf 4094058517)) (node (lf 61028331806735) (lf 7822284272944942678060) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 1004406083345154104) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 466965) (lf 3391821) (lf 9002839860469435924516) (lf 466965)) (node (lf 105565532897448) (lf 7084324422609508073488) (lf 105565532897448) (lf 105565532897448)) (node (lf 8855446076609772716176) (lf 7527172404258653405242) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 8781388844198808289288) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811120682653817520134) (lf 3187075) (lf 9445777892120896274470) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 7822176178857304195102) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711885001) (lf 9150539935839179931724) (lf 16711885001) (lf 16711885001)) (node (lf 70926621139061) (lf 846754799297871884) (lf 70926621139061) (lf 70926621139061)))) (node (node (node (lf 10134610055) (lf 70926620958785) (lf 6272631653468280750094) (lf 10134610055)) (node (lf 1958055) (lf 878307491996762156) (lf 8707908139066776682552) (lf 1958055)) (node (lf 128106595147913) (lf 9150404808059149271080) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 950360687451242532) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706443) (lf 3211559) (lf 8707718968091217477652) (lf 13892706443)) (node (lf 11363716799950966112276) (lf 1008918479804039244) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8781650092016033906830) (lf 9371864818334892130348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1153044112905076798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550627467) (lf 3408215) (lf 7674728330355460833316) (lf 12550627467)) (node (lf 103916399648939) (lf 7084387473004291375120) (lf 103916399648939) (lf 103916399648939)) (node (lf 102762974708232082422267924) (lf 9372062984415078187066) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248952559) (lf 8707628889501600137224) (lf 17248952559) (lf 17248952559))) (node (node (lf 57728185999397) (lf 878288798419763216) (lf 7231970447087142141994) (lf 57728185999397)) (node (lf 8657575993) (lf 6863008537417445982238) (lf 8657575993) (lf 8657575993)) (node (lf 2056415) (lf 9150593983432754987092) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 846766893925957644) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056379) (lf 1062942977795899404) (lf 77978150488493595035746308)) (node (lf 15637749897) (lf 1008885487811190800) (lf 7010591508201761865778) (lf 15637749897)) (node (lf 97926681079912863791333380) (lf 8265006123018195828766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1044957718224109576) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 141303956119745) (lf 8707709957593427836942) (lf 7379454313395251101828)) (node (lf 12953428137) (lf 1116992774085738550) (lf 8707908141265799938108) (lf 12953428137)) (node (lf 7181295691) (lf 9371864816135868874792) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642343) (lf 1004406082137194534) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940553) (lf 3359031) (lf 9002758795676143108132) (lf 14026940553)) (node (lf 135802505322675) (lf 1144046257687216240) (lf 135802505322675) (lf 135802505322675)) (node (lf 62127843385361) (lf 7527136373262611120182) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 846751500762972168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 794655) (lf 3228009) (lf 6789167522324991524902) (lf 794655)) (node (lf 12953559227) (lf 8855337954478412857360) (lf 12953559227) (lf 12953559227)) (node (lf 2023641) (lf 8855392024062220468288) (lf 2023641) (lf 2023641)) (node (lf 8121131123) (lf 8560136001704948105224) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1089541) (lf 140754267570412) (lf 1071957873766367244) (lf 1089541)) (node (lf 24741897609229) (lf 918841536971112478) (lf 9445588747533616136242) (lf 24741897609229)) (node (lf 5302198343) (lf 7822347315643144585246) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 116012436029452) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3227913) (lf 8707610881700160389140) (lf 42334217707533)) (node (lf 133603213631667) (lf 1144016570873266234) (lf 9445777908613570691140) (lf 133603213631667)) (node (lf 100344827939109294114947084) (lf 8855256905078282829868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 1153044111562899498) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 3547567) (lf 7674647265562168016932) (lf 1237015)) (node (lf 4362543145) (lf 6346436645261274316816) (lf 4362543145) (lf 4362543145)) (node (lf 132506252353741) (lf 9371954895824997842998) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 9002677715489687502856) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1351717) (lf 3441009) (lf 7674692302657953431590) (lf 1351717)) (node (lf 69823216672799) (lf 9150539902853831098384) (lf 69823216672799) (lf 69823216672799)) (node (lf 729173) (lf 9371873840927309676616) (lf 729173) (lf 729173)) (node (lf 8523800631) (lf 9002947931467330224136) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 882795696851320965) (lf 9445881521099197104318) (lf 1098992666072973324) (lf 882795696851320965)) (node (lf 130304812884139) (lf 918841537642201128) (lf 9445579743632896262200) (lf 130304812884139)) (node (lf 44535120437257) (lf 6862963506918730334248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 950360686377500692) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961593097067773902854) (lf 3473689) (lf 7674674278363839266836) (lf 9961593097067773902854)) (node (lf 7852154901) (lf 1116998271643877440) (lf 7852154901) (lf 7852154901)) (node (lf 100949364644900102929465358) (lf 9371810775139363586092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 1044936275599712312) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269787) (lf 3440975) (lf 7674692301558441803812) (lf 1269787)) (node (lf 1116998273120780456) (lf 7822194185559232315408) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1745107) (lf 7600977394952135344186) (lf 1745107) (lf 1745107)) (node (lf 70926084153425) (lf 6789149491433807593480) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12282290311) (lf 3383707) (lf 6936777505910978658346) (lf 12282290311)) (node (lf 17114325175) (lf 9371702681051725103134) (lf 17114325175) (lf 17114325175)) (node (lf 761931) (lf 9371954907919625748556) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 747678904554258444) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7305658333200028598407) (lf 17249067257) (lf 8560027918612425900046) (lf 7305658333200028598407)) (node (lf 12819193999) (lf 1008900880973979692) (lf 9003074058645175894072) (lf 12819193999)) (node (lf 128107668906181) (lf 9371783751342576058408) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 950363985986175012) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892837519) (lf 3326247) (lf 9445615752638705991700) (lf 13892837519)) (node (lf 31339772796967) (lf 954876383787122766) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843434573) (lf 8265096202707324796972) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 1153037516237963332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12617728148) (lf 3539287) (lf 9445615761434799013924) (lf 12617728148)) (node (lf 105015911276715) (lf 8264979093723850162192) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098997070630109380) (lf 8265042170506912530496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248952557) (lf 7674647250169005228040) (lf 17248952557) (lf 17248952557))) (node (node (lf 10920940896786378424328) (lf 819734301515366416) (lf 8781496949281563050026) (lf 10920940896786378424328)) (node (lf 12953575609) (lf 8855256897381701435422) (lf 12953575609) (lf 12953575609)) (node (lf 1728667) (lf 9372062998708729348180) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 1044925280483049484) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1335429) (lf 16846315707) (lf 828760191729549324) (lf 1335429)) (node (lf 58827831877675) (lf 1080971122617221136) (lf 8781478939281100046386) (lf 58827831877675)) (node (lf 125907840344261) (lf 7527172388865490616350) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909264) (lf 116009482878988) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1138699) (lf 3187075) (lf 6125057704176870785044) (lf 1138699)) (node (lf 16174817453) (lf 878307492936286266) (lf 9003074060844199149628) (lf 16174817453)) (node (lf 15772278987) (lf 8855446054063609479208) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738633) (lf 950360687853895722) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3522871) (lf 6936741473815424745508) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 6346391609265000529936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573325) (lf 9150449851752004452406) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 1062924286097981448) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 532497) (lf 3178861) (lf 6789203551122010554406) (lf 532497)) (node (lf 1581245) (lf 7822338300747308433424) (lf 1581245) (lf 1581245)) (node (lf 1728663) (lf 9150593972437638709312) (lf 1728663) (lf 1728663)) (node (lf 7852564565) (lf 9445579717244617195528) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630585349) (lf 140753864851644) (lf 882808885621522444) (lf 4630585349)) (node (lf 59926403964941) (lf 1008913529518686238) (lf 8707908135768241799218) (lf 59926403964941)) (node (lf 98531217785703672605851654) (lf 9371873817837565493278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 134154579509260) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270329483274) (lf 3195149) (lf 7010528441314304147476) (lf 9887797121270329483274)) (node (lf 1089971177395601554) (lf 918839888039215168) (lf 8781695128555888640080) (lf 1089971177395601554)) (node (lf 130305886871749) (lf 7379535393577343860780) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803273) (lf 950363986925699122) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671546515) (lf 3293509) (lf 9002812838871671652388) (lf 10671546515)) (node (lf 8120639529) (lf 7600815242275805528080) (lf 8120639529) (lf 8120639529)) (node (lf 123709085524113) (lf 7379562422871689527354) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 6567779555349635563528) (lf 16040911055) (lf 16040911055))) (node (node (lf 774711505958748292) (lf 3252619) (lf 9002857875967457067046) (lf 774711505958748292)) (node (lf 140200686117051) (lf 9371954874934276915216) (lf 140200686117051) (lf 140200686117051)) (node (lf 8120901705) (lf 9371954905720602493000) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 9445777875628221857800) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4764803079) (lf 70927023808625) (lf 1153049056546455564) (lf 4764803079)) (node (lf 130304812884133) (lf 1080971124227833896) (lf 8781505964177399201848) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 7600833269868454576168) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1044951121959649300) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3440927) (lf 9445561709443177447444) (lf 87420906365063)) (node (lf 3825508373) (lf 1144021520621748288) (lf 3825508373) (lf 3825508373)) (node (lf 114912858300559) (lf 8265042159511796252716) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 1099000916973879352) (lf 16846266603) (lf 16846266603))) (node (node (lf 1302683) (lf 3211601) (lf 9002857874867945439268) (lf 1302683)) (node (lf 34638710399019) (lf 9371720687753653223440) (lf 34638710399019) (lf 34638710399019)) (node (lf 1744981) (lf 9150512904345811009594) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209296) (lf 8707610875103090622472) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1384489) (lf 3506559) (lf 9445534699940041080874) (lf 1384489)) (node (lf 1581121) (lf 7379472335485979164702) (lf 1581121) (lf 1581121)) (node (lf 1007699) (lf 8265096221399022469198) (lf 1007699) (lf 1007699)) (node (lf 113643749955258445950812216) (lf 855765297221763084) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 40134926016521) (lf 141304358969585) (lf 6936723447322287325198) (lf 40134926016521)) (node (lf 16040583311) (lf 1116987276527599660) (lf 8707718990081450033212) (lf 16040583311)) (node (lf 128107132035209) (lf 8265006128515753967656) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927751) (lf 1004417077119418404) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140973581) (lf 3244331) (lf 9445777882225291624468) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 1144027568137027662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535523123217) (lf 8855446056262632734764) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429720636300764741676) (lf 1153037517043269712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302559) (lf 3375457) (lf 9002947946860493013028) (lf 1302559)) (node (lf 9224227824150620029098) (lf 7379562399781945344016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778329) (lf 7600977398250670227520) (lf 778329) (lf 778329)) (node (lf 16175145169) (lf 9445534681248343408648) (lf 16175145169) (lf 16175145169))) (node (node (lf 11342766217) (lf 878304191582781456) (lf 8560172049193664806954) (lf 11342766217)) (node (lf 17248559293) (lf 7379535385880762466334) (lf 17248559293) (lf 17248559293)) (node (lf 1126021966727823514) (lf 9372063014101892137072) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 136904835801273) (lf 1153011673150554124) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1335431) (lf 17249034429) (lf 1098976173398310924) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 1144021517400522768) (lf 8560136024794692288562) (lf 90068884532266470469812234)) (node (lf 125908377247941) (lf 8855337962174994251806) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564909264) (lf 116010422517772) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10403045515) (lf 3252619) (lf 6936714443421567451156) (lf 10403045515)) (node (lf 16174620817) (lf 927848738104918074) (lf 8707746012778725933118) (lf 16174620817)) (node (lf 1679437) (lf 9372026945722454507560) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 950367284923760682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3244349) (lf 8560054952304818077732) (lf 1220629)) (node (lf 3825655849) (lf 7379409277394614468624) (lf 3825655849) (lf 3825655849)) (node (lf 132505178595529) (lf 9150485880549023481910) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573198) (lf 6936615357632695353352) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 303139) (lf 3211631) (lf 9002812839971183280166) (lf 303139)) (node (lf 35738356244511) (lf 9371864802941729341456) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023623) (lf 9372062987713613070400) (lf 2023623) (lf 2023623)) (node (lf 16712114389) (lf 7674728314962298044424) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630683653) (lf 115457138711704186634747998) (lf 1071960072789655564) (lf 4630683653)) (node (lf 59927477723149) (lf 1116999920575774750) (lf 9445831941913494585394) (lf 59927477723149)) (node (lf 15503843527) (lf 9371900839435329765406) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 950349690858405902) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3162383) (lf 6936777493816350752788) (lf 43432789811215)) (node (lf 3825623077) (lf 954868685058244672) (lf 9445831958406169002064) (lf 3825623077)) (node (lf 129756332400842) (lf 9371783753541599313964) (lf 129756332400842) (lf 129756332400842)) (node (lf 9150666052579048063176) (lf 1098994319501459506) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12282159239) (lf 3408201) (lf 7674674287159932289060) (lf 12282159239)) (node (lf 106115288719529) (lf 9150341744470226436112) (lf 106115288719529) (lf 106115288719529)) (node (lf 8265082710607389065360) (lf 8265006138411358617658) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946281) (lf 7231862342004387381256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1026915284114751620) (lf 3449251) (lf 8707800042780114944038) (lf 1026915284114751620)) (node (lf 12953575583) (lf 6346436652957855711262) (lf 12953575583) (lf 12953575583)) (node (lf 14564368585) (lf 8265069198701746569292) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 9445831918823750402056) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9597689991) (lf 70927023743041) (lf 1153052355081388044) (lf 9597689991)) (node (lf 1400975) (lf 878301994438541356) (lf 8560226100085774745656) (lf 1400975)) (node (lf 128106595147973) (lf 9150359772062875484200) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 950352990869733412) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124972175) (lf 3227941) (lf 8560136008302017871892) (lf 113810124972175)) (node (lf 7852236837) (lf 1080973874818842696) (lf 7852236837) (lf 7852236837)) (node (lf 8781650092566125297862) (lf 7600977387255553949740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 1062972120223285308) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671579283) (lf 3473749) (lf 8707718976887310499876) (lf 10671579283)) (node (lf 94902964506261946789871642) (lf 8264961079325340647440) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 64327135043605) (lf 9150593969139103825978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 6936741458422261956616) (lf 16175194349) (lf 16175194349))) (node (node (lf 31338833174537) (lf 89619861889040) (lf 8707691958588081111082) (lf 31338833174537)) (node (lf 70922862583865) (lf 8264916051025648255006) (lf 70922862583865) (lf 70922862583865)) (node (lf 1007643) (lf 9150666037728258162766) (lf 1007643) (lf 1007643)) (node (lf 136905775554745) (lf 747687700647411724) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 110510650499207) (lf 141304358772929) (lf 8707628892800135020558) (lf 110510650499207)) (node (lf 1417361) (lf 864791194952532022) (lf 8560172059089269456956) (lf 1417361)) (node (lf 8560226109437932765320) (lf 7527172394363048755240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1071972720797663268) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957263) (lf 3457325) (lf 6272640672762163413028) (lf 5435957263)) (node (lf 135802102669491) (lf 1117009268907638868) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750395977) (lf 9372026947921477763116) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177957) (lf 1153051261139943532) (lf 16175177957) (lf 16175177957))) (node (node (lf 105014032031887) (lf 3514795) (lf 9003056033251550101540) (lf 105014032031887)) (node (lf 1548349) (lf 8265006115321614434320) (lf 1548349) (lf 1548349)) (node (lf 974931) (lf 9150503900445091135552) (lf 974931) (lf 974931)) (node (lf 7852679219) (lf 7674674271766769500168) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416524453) (lf 878307490117713936) (lf 8707908131370195288106) (lf 12416524453)) (node (lf 565315) (lf 8264979101420431556638) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1004392885984198664) (lf 794719) (lf 794719)) (node (lf 9187586568371679461560) (lf 1062940778772611084) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 90117) (lf 2089211) (lf 855777391849848844) (lf 90117)) (node (lf 128104447385737) (lf 918841536031588368) (lf 9445804915917683802154) (lf 128104447385737)) (node (lf 1613893) (lf 7527136360068471586846) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 950367282642059272) (lf 1827023) (lf 1827023))) (node (node (lf 110512261177481) (lf 17248952513) (lf 7231970431693979353102) (lf 110512261177481)) (node (lf 1581201) (lf 1008913531129298998) (lf 8781587031169715273788) (lf 1581201)) (node (lf 5302231115) (lf 8265060171711282511912) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1153044111160246308) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3473717) (lf 8560036937906308562980) (lf 9731956873)) (node (lf 135802102669479) (lf 1144037461594194016) (lf 135802102669479) (lf 135802102669479)) (node (lf 62127843418129) (lf 9150422830154240180278) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676909) (lf 765686706262343688) (lf 15906676909) (lf 15906676909))) (node (node (lf 8191210140077751713934) (lf 3342691) (lf 9003083054849314373668) (lf 8191210140077751713934)) (node (lf 1423172670715281452) (lf 7600959357463881646096) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777875) (lf 9150512907644345892928) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 9445561702846107680776) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 17248985277) (lf 936849882931986444) (lf 1335443)) (node (lf 8633913990596238000266) (lf 864777994370547742) (lf 8560145031993947045938) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 8855355976573503766558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 116011227922444) (lf 1925349) (lf 1925349))) (node (node (lf 909820593553129611) (lf 3547567) (lf 8781388850795878055956) (lf 909820593553129611)) (node (lf 3959840787) (lf 1080971125435793466) (lf 8560226106682844512324) (lf 3959840787)) (node (lf 100344827939109294114947140) (lf 7600878308063751618604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 1071972721200316458) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14295408787) (lf 3440961) (lf 6789203550022498926628) (lf 14295408787)) (node (lf 3825655849) (lf 8855148803294062952464) (lf 3825655849) (lf 3825655849)) (node (lf 123709085556937) (lf 9150512902146787754038) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 7010429355525432049672) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1368227) (lf 3342703) (lf 9445561719338782097446) (lf 1368227)) (node (lf 34638576148511) (lf 9371873810140984098832) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288981) (lf 8265069196502723313736) (lf 6510288981) (lf 6510288981)) (node (lf 8121147507) (lf 8560226073697495678984) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074183301) (lf 141304358887615) (lf 1153029265336860684) (lf 11074183301)) (node (lf 15906218155) (lf 864783498371137576) (lf 8707709980683172020280) (lf 15906218155)) (node (lf 40136939708425) (lf 9372026940224896368670) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 950349691261059092) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593089371192508422) (lf 3375385) (lf 9445534687845413175316) (lf 9961593089371192508422)) (node (lf 7852236851) (lf 1080969474624847936) (lf 9445831973799331790956) (lf 7852236851)) (node (lf 61028197556239) (lf 8265006130714777223212) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052578913616040) (lf 950363987328352312) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3825377289) (lf 3457357) (lf 9445561718239270469668) (lf 3825377289)) (node (lf 1116998273120780456) (lf 7379472327789397770256) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 696403) (lf 7822320309438543102010) (lf 696403) (lf 696403)) (node (lf 70926084202577) (lf 9002749773083725561864) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10847144912192639614982) (lf 3219847) (lf 9003074048749571244070) (lf 10847144912192639614982)) (node (lf 12819325087) (lf 8264898036627138740254) (lf 12819325087) (lf 12819325087)) (node (lf 1117015867454554312) (lf 9371900864724097204300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 70926621139049) (lf 936826793187459084) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 13355835527) (lf 70926084087873) (lf 6567779558648170446862) (lf 13355835527)) (node (lf 1564815) (lf 927848737165393964) (lf 9003056044246666379320) (lf 1564815)) (node (lf 119311039013061) (lf 7084387486198430908456) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1004403882979688484) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3227943) (lf 9002866873271107174420) (lf 10671480967)) (node (lf 11363716799950965997588) (lf 1080976073842098252) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1712209) (lf 7822347323339725979692) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 950373883738456132) (lf 1941613) (lf 1941613))) (node (node (lf 12684845205) (lf 3424599) (lf 8560172045895129923620) (lf 12684845205)) (node (lf 103916399648923) (lf 7379535378184181071888) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311307415701) (lf 7527172407557188288576) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194321) (lf 9445498652451324379144) (lf 16175194321) (lf 16175194321))) (node (node (lf 57727112224777) (lf 756694357259911184) (lf 7674692304856976687146) (lf 57727112224777)) (node (lf 11806492703664705601592) (lf 7084369466302363254814) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826971) (lf 9371954912317672259668) (lf 1826971) (lf 1826971)) (node (lf 141303956283577) (lf 855774093314916364) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1106053) (lf 17114816755) (lf 1071950177184858124) (lf 1106053)) (node (lf 128105521160329) (lf 1008913528579162128) (lf 7674674294856513683506) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 8855301933377975222302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8657838161) (lf 1062965519663857672) (lf 8657838161) (lf 8657838161))) (node (node (lf 900812293645844612) (lf 141303419248833) (lf 9445579720543152078862) (lf 900812293645844612)) (node (lf 11611218065) (lf 1116999922186387510) (lf 8781695117560772362300) (lf 11611218065)) (node (lf 13893214411) (lf 8265069178910537269288) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243881) (lf 950373881725190182) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 114358941237384) (lf 3408183) (lf 9445480653445977653284) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 1144046259834699888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192721) (lf 7822284278442500816950) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 855758700151930888) (lf 1957999) (lf 1957999))) (node (node (lf 4362330129) (lf 3309929) (lf 6936741474914936373286) (lf 4362330129)) (node (lf 12685107373) (lf 9150485859658302554128) (lf 12685107373) (lf 12685107373)) (node (lf 1777815) (lf 9150539929242110165056) (lf 1777815) (lf 1777815)) (node (lf 7852679253) (lf 8707709954294892953608) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 872488965) (lf 140754267570364) (lf 1098979471933243404) (lf 872488965)) (node (lf 59926403964965) (lf 927848736225869854) (lf 8707746006181656166450) (lf 59926403964965)) (node (lf 6912811079) (lf 8265069173412979130398) (lf 6912811079) (lf 6912811079)) (node (lf 1925351) (lf 127557509644300) (lf 1925351) (lf 1925351))) (node (node (lf 9887652990688889487364) (lf 3293449) (lf 9445480644649884631060) (lf 9887652990688889487364)) (node (lf 133602945163411) (lf 1144021520219095098) (lf 9003074065242245660740) (lf 133602945163411)) (node (lf 100344827939109294114897932) (lf 9150404810258172526636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803301) (lf 950360688390766642) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 253975) (lf 3178821) (lf 8560090981101837107236) (lf 253975)) (node (lf 532537) (lf 6862945479326081286160) (lf 532537) (lf 532537)) (node (lf 123709085556881) (lf 9150666024534118629430) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718443) (lf 9445399573259522048008) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020234789) (lf 3457393) (lf 8560136018197622521894) (lf 3020234789)) (node (lf 11732417495893935570974) (lf 9371900831738748370960) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510288969) (lf 9150539933640156676168) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 9445669789237164769288) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1105927) (lf 9445881518900173848766) (lf 1153035862406725644) (lf 1105927)) (node (lf 12684992677) (lf 927848736896958504) (lf 7674701319752812838968) (lf 12684992677)) (node (lf 57729259970569) (lf 7084324435803647606824) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 950362885400789012) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3490073) (lf 8560117993903508357140) (lf 87420906365067)) (node (lf 4094107685) (lf 1116999922857476160) (lf 4094107685) (lf 4094107685)) (node (lf 100949364644900102929432590) (lf 7527172396562072010796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 1062965522885083192) (lf 7449960491) (lf 7449960491))) (node (node (lf 3959676955) (lf 3457359) (lf 8560136017098110894116) (lf 3959676955)) (node (lf 136352328261800) (lf 8264916043329066860560) (lf 136352328261800) (lf 136352328261800)) (node (lf 1728707) (lf 8855355991966666555450) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991999184976) (lf 6936723444023752441864) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15503646887) (lf 3408255) (lf 8560090984400371990570) (lf 15503646887)) (node (lf 140200551833759) (lf 6715389548831227346974) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007709) (lf 9150666036628746534988) (lf 1007709) (lf 1007709)) (node (lf 70926621024313) (lf 765693303332175884) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1122313) (lf 17249067249) (lf 8707601871202370748430) (lf 1122313)) (node (lf 16040583339) (lf 1008913530458210348) (lf 9445795916415010439224) (lf 16040583339)) (node (lf 119310502109321) (lf 7379562412976084877352) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1004407181514620964) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3457321) (lf 8707800032884510294036) (lf 7600770206283894702214)) (node (lf 34638441930791) (lf 1008919579315667022) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523155985) (lf 8855392013067104190508) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144652) (lf 1044951125986181200) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1540250) (lf 3359067) (lf 8560226089090658467876) (lf 1540250)) (node (lf 102816351084699) (lf 8855274904083629555728) (lf 102816351084699) (lf 102816351084699)) (node (lf 972894631594852500) (lf 8855337980866691924032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175177937) (lf 8560090965708674318344) (lf 16175177937) (lf 16175177937))) (node (node (lf 11342766245) (lf 878301992559493136) (lf 9002857878166480322602) (lf 11342766245)) (node (lf 17248559295) (lf 9150404802561591132190) (lf 17248559295) (lf 17248559295)) (node (lf 2056395) (lf 9150666047623862812768) (lf 2056395) (lf 2056395)) (node (lf 141303956185305) (lf 1062939679260966924) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1597573) (lf 16846250171) (lf 846774590507466764) (lf 1597573)) (node (lf 10994520700901422022666) (lf 1116971880478695440) (lf 9002839868166017318962) (lf 10994520700901422022666)) (node (lf 112713432342661) (lf 7600959365160463040542) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958062288) (lf 122606552645644) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1006739467) (lf 3195139) (lf 6272631656766815633428) (lf 1006739467)) (node (lf 16174653585) (lf 900822190994817082) (lf 9445795918614033694780) (lf 16174653585)) (node (lf 13893197963) (lf 9150593959243499175976) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 950362886877184042) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3391803) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 6715326490739862650896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178595533) (lf 9371810780636921724982) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 1098953083653816328) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 794641) (lf 3244397) (lf 6936777503711955402790) (lf 794641)) (node (lf 1548461) (lf 8265060158517142978576) (lf 1548461) (lf 1548461)) (node (lf 1827015) (lf 9371954901322555981888) (lf 1827015) (lf 1827015)) (node (lf 16712114419) (lf 7674701293364533772296) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1409392645) (lf 2089087) (lf 936852081955274764) (lf 1409392645)) (node (lf 33538124849165) (lf 1080953531370700830) (lf 9003074055346641010738) (lf 33538124849165)) (node (lf 13893181639) (lf 8265096195010743402526) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 134155384815628) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270128132100) (lf 3244301) (lf 8707628896098669903892) (lf 9887797121270128132100)) (node (lf 1089973376418857106) (lf 918841539252813888) (lf 9003056057440805912656) (lf 1089973376418857106)) (node (lf 130306155323589) (lf 7600896322462261133356) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 1004407182454145074) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282159251) (lf 3342661) (lf 9445534696641506197540) (lf 12282159251)) (node (lf 991289) (lf 7822176171160722800656) (lf 991289) (lf 991289)) (node (lf 132505178546321) (lf 7527136375461634375738) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718415) (lf 6789140484234552836104) (lf 17114718415) (lf 17114718415))) (node (node (lf 1026915284316102818) (lf 3375481) (lf 9445579733737291612198) (lf 1026915284316102818)) (node (lf 12953575607) (lf 9150666003643397701648) (lf 12953575607) (lf 12953575607)) (node (lf 729161) (lf 9150666034429723279432) (lf 729161) (lf 729161)) (node (lf 17114783987) (lf 8781713103371979554824) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617368583) (lf 70927023808609) (lf 1071986461069115404) (lf 2617368583)) (node (lf 1062952877763674276) (lf 1116985077504344104) (lf 9002866893062316474424) (lf 1062952877763674276)) (node (lf 99135754527527676485877768) (lf 7822194198753371848744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1062965520469164052) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956871) (lf 3490079) (lf 7010609506107596963860) (lf 9731956871)) (node (lf 7852204069) (lf 918844288233209928) (lf 7852204069) (lf 7852204069)) (node (lf 131405666967695) (lf 8855337969871575646252) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726091) (lf 1153037515432656952) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269907) (lf 3244369) (lf 9445579732637779984420) (lf 1269907)) (node (lf 33539064487979) (lf 6863008529720864587792) (lf 33539064487979) (lf 33539064487979)) (node (lf 64327403610181) (lf 8855392020763685584954) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132188991568) (lf 8781397851398063046664) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 31338833174565) (lf 3539327) (lf 6936804527508742930474) (lf 31338833174565)) (node (lf 4362592317) (lf 7527046288075924013086) (lf 4362592317) (lf 4362592317)) (node (lf 679963) (lf 9150539936938691559502) (lf 679963) (lf 679963)) (node (lf 113643491687329514818043960) (lf 936830091722391564) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4899282953) (lf 141304358969569) (lf 8707610878401625505806) (lf 4899282953)) (node (lf 1071961176328683662) (lf 1116999921515298860) (lf 9002866895261339729980) (lf 1071961176328683662)) (node (lf 128107668906121) (lf 8855301938875533361192) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 1044957720103157796) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 3309867) (lf 9003074038853966594068) (lf 44531361898509)) (node (lf 105015777091763) (lf 1008922875703066708) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192783) (lf 9150593961442522431532) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 1153044114113036368) (lf 16175177963) (lf 16175177963))) (node (node (lf 2080563215) (lf 3408225) (lf 9445669804630327558180) (lf 2080563215)) (node (lf 9224227824150620029082) (lf 7527136352371890192400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729159) (lf 7822338327135587500096) (lf 729159) (lf 729159)) (node (lf 17248952529) (lf 6936804508817045258248) (lf 17248952529) (lf 17248952529))) (node (node (lf 15637749927) (lf 864770297587589136) (lf 8707746001783609655338) (lf 15637749927)) (node (lf 17248559289) (lf 7527109338470707314718) (lf 17248559289) (lf 17248559289)) (node (lf 6510321749) (lf 116007603634184) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360920) (lf 828753594659684364) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1597575) (lf 16846332141) (lf 1153019369732063244) (lf 1597575)) (node (lf 10994736881380117200906) (lf 878294296917508126) (lf 8707709977384637136946) (lf 10994736881380117200906)) (node (lf 117111747289221) (lf 9150485867354883948574) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 122607492284428) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3293443) (lf 7010501419716539875348) (lf 11476787339)) (node (lf 16174817425) (lf 954870335869190202) (lf 8560226103384309628990) (lf 16174817425)) (node (lf 59928820162629) (lf 9372062974519473537064) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 950373881993625642) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5704425491) (lf 3211583) (lf 8707628904894762926116) (lf 5704425491)) (node (lf 466999) (lf 7526983229984559317008) (lf 466999) (lf 466999)) (node (lf 114912858284177) (lf 8855355989767643299894) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541540430) (lf 7674485120582419595272) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 319523) (lf 3244399) (lf 9445534697741017825318) (lf 319523)) (node (lf 69823350956091) (lf 7822347307946563190800) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630359) (lf 7600977402648716738632) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 8560172030501967134728) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630814725) (lf 115457138711704186634616894) (lf 1098981670956531724) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 1144003926154002462) (lf 7010609525898806263864) (lf 11068532865973856059428)) (node (lf 13893165191) (lf 8855446048566051340318) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 1004392886386851854) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794827) (lf 3211535) (lf 7010564470111323176980) (lf 43432789794827)) (node (lf 3825623061) (lf 954870336271843392) (lf 9003074085033454960744) (lf 3825623061)) (node (lf 129756131049668) (lf 7379562415175108132908) (lf 129756131049668) (lf 129756131049668)) (node (lf 9150666052579048063144) (lf 1099000916571226162) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 188425) (lf 3424585) (lf 8560118002699601379364) (lf 188425)) (node (lf 136902151184567) (lf 9371702673355143708688) (lf 136902151184567) (lf 136902151184567)) (node (lf 8855378520966094717072) (lf 8855301948771138011194) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 70926084202605) (lf 7674584199774221926408) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10846928731713944436742) (lf 3473785) (lf 8707908129171172032550) (lf 10846928731713944436742)) (node (lf 17114341567) (lf 6862945487022662680606) (lf 17114341567) (lf 17114341567)) (node (lf 16711885013) (lf 8855365009061525962828) (lf 16711885013) (lf 16711885013)) (node (lf 16577781943) (lf 738668406630367244) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 70927023611969) (lf 1153055653616320524) (lf 10134560903)) (node (lf 1958059) (lf 837764099630121004) (lf 8707800052675719594040) (lf 1958059)) (node (lf 110514274869385) (lf 9371720700947792756776) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 1004396186398179364) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892722831) (lf 3309861) (lf 8707709960891962720276) (lf 13892722831)) (node (lf 7852236821) (lf 1117002671837872200) (lf 7852236821) (lf 7852236821)) (node (lf 8191291231262545068174) (lf 7822338316140471222316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943787) (lf 1153037515701092412) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671579275) (lf 3490133) (lf 8781505953182282924068) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 8855256889685120040976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726248130400632900) (lf 9371954898024021098554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 7231889363602151653384) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 57728185999399) (lf 107215269134371) (lf 9002839863767970807850) (lf 57728185999399)) (node (lf 8657575999) (lf 8855211861385427648542) (lf 8657575999) (lf 8657575999)) (node (lf 104576584825608356753915930) (lf 9372026966613175435342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300009) (lf 765702099425329164) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 110512261111943) (lf 17249018097) (lf 6789203537927871021070) (lf 110512261111943)) (node (lf 1974445) (lf 878307492667850806) (lf 8707746011679214305340) (lf 1974445)) (node (lf 8560262138234951729288) (lf 8265042157312772997160) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1071979317867429924) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957193) (lf 3506477) (lf 6567788577942053109796) (lf 1140957193)) (node (lf 105015777091751) (lf 1080987066810892384) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418185) (lf 9372062976718496792620) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 1153052361456877678) (lf 16175177933) (lf 16175177933))) (node (node (lf 999886538786652302) (lf 3162467) (lf 9445777891021384646692) (lf 999886538786652302)) (node (lf 4362575931) (lf 8855301925681393827856) (lf 4362575931) (lf 4362575931)) (node (lf 974919) (lf 9371864829330008408128) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342749833) (lf 900799095143686160) (lf 9445777894319919530026) (lf 11342749833)) (node (lf 581699) (lf 8855274911780210950174) (lf 581699) (lf 581699)) (node (lf 778319) (lf 1004393985495842824) (lf 778319) (lf 778319)) (node (lf 9445854497302006923448) (lf 1098969576328445964) (lf 9445854497302006923448) (lf 9445854497302006923448)))))) (node (node (node (node (node (lf 90119) (lf 2056435) (lf 936842186350477324) (lf 90119)) (node (lf 12416524425) (lf 1008885487810928656) (lf 9445831937515448074282) (lf 12416524425)) (node (lf 46734412161093) (lf 7600923336363444011038) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 950373879711924232) (lf 2089183) (lf 2089183))) (node (node (lf 756683911430455428) (lf 17248821441) (lf 7674692289463813898254) (lf 756683911430455428)) (node (lf 1974465) (lf 1080963977066709046) (lf 9002947960054632546364) (lf 1974465)) (node (lf 7181279307) (lf 8855355982071061905448) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 950352991003951142) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 3506485) (lf 8707610890496253411364) (lf 114908697059465)) (node (lf 105015642841255) (lf 1144037463741677664) (lf 105015642841255) (lf 105015642841255)) (node (lf 62128917192777) (lf 9371783759039157452854) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 801715503818178568) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253969) (lf 3178857) (lf 9445804912619148918820) (lf 253969)) (node (lf 106115557187757) (lf 7822320286348798918672) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827033) (lf 9371873836529263165504) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 7231970428395444469768) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 17248919741) (lf 1044936275599491084) (lf 1597587)) (node (lf 1417261) (lf 878307491057238046) (lf 8781505960878864318514) (lf 1417261)) (node (lf 8412670172895966150788) (lf 9150503881753393463326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 122608297689100) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582155) (lf 3178761) (lf 9002749779680795328532) (lf 24740152582155)) (node (lf 92487031319406406267060242) (lf 1116994973108994106) (lf 8707800059272789360708) (lf 92487031319406406267060242)) (node (lf 100344237589254090412032012) (lf 7822239236948668891180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 1098994318964588586) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295408773) (lf 3473729) (lf 6936777502612443775012) (lf 14295408773)) (node (lf 66524279136297) (lf 9150296708473952649232) (lf 66524279136297) (lf 66524279136297)) (node (lf 132505178579145) (lf 8855392018564662329398) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 7674512142180183867400) (lf 17114734831) (lf 17114734831))) (node (node (lf 1400995) (lf 3375473) (lf 7010609516003201613862) (lf 1400995)) (node (lf 69823216705591) (lf 8265096187314162008080) (lf 69823216705591) (lf 69823216705591)) (node (lf 5973385289) (lf 8855365006862502707272) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 8707800026287440527368) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221666949) (lf 9445881521099734106334) (lf 1044949469739221004) (lf 13221666949)) (node (lf 103915460059301) (lf 878307491728326696) (lf 8781496956978144444472) (lf 103915460059301)) (node (lf 57729259986953) (lf 9372062969021915398174) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 950352989795991572) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593097067841052682) (lf 3408153) (lf 6936804515414115024916) (lf 9961593097067841052682)) (node (lf 3422855189) (lf 1080969471201927232) (lf 3422855189) (lf 3422855189)) (node (lf 100949364644900102929465414) (lf 8855301941074556616748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 1004407182856798264) (lf 1925227) (lf 1925227))) (node (node (lf 466953) (lf 3359055) (lf 7010609514903689986084) (lf 466953)) (node (lf 136352328261814) (lf 7527046280379342618640) (lf 136352328261814) (lf 136352328261814)) (node (lf 680003) (lf 8855337977568157040698) (lf 680003) (lf 680003)) (node (lf 70926084186217) (lf 9445471630853560107016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282306727) (lf 3416479) (lf 9445831935316424818726) (lf 12282306727)) (node (lf 17114325179) (lf 8855193846986918133790) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 8855446073854818779212) (lf 778333) (lf 778333)) (node (lf 70926621122665) (lf 1062927584632881164) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 11208417415) (lf 14167680482238152966208) (lf 6936714440123032567822) (lf 11208417415)) (node (lf 1958079) (lf 1008900880973791267) (lf 9445777902016500924472) (lf 1958079)) (node (lf 128107132035269) (lf 8264979106917989695528) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 950362886474530852) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955783) (lf 3260711) (lf 9445588731040941719572) (lf 113810124955783)) (node (lf 1499191) (lf 1117004870861127756) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 9150512896649229615148) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722712141) (lf 1044951125180874820) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12617728148) (lf 3473751) (lf 8707745998485074772004) (lf 12617728148)) (node (lf 138001394393267) (lf 7527109330774125920272) (lf 138001394393267) (lf 138001394393267)) (node (lf 134704738771093) (lf 7600959383852160712768) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 6789203534629336137736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57728185999369) (lf 774698303698001936) (lf 8560136020396645777450) (lf 57728185999369)) (node (lf 106115691421881) (lf 7379517371482252951582) (lf 106115691421881) (lf 106115691421881)) (node (lf 1728715) (lf 9150666041026793046100) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 882795691481792524) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138821) (lf 17114816747) (lf 1098971775351734284) (lf 1138821)) (node (lf 8560118005452542083208) (lf 1080953530431176720) (lf 8560118010396182773810) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 9150449838557864919070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106390194929471084095537232) (lf 1153037512211431432) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 900812294115631238) (lf 9482770504547611443392) (lf 8560226076996030562318) (lf 900812294115631238)) (node (lf 16174653609) (lf 1144014371850010678) (lf 9445777904215524180028) (lf 16174653609)) (node (lf 15772262603) (lf 9150512894450206359592) (lf 15772262603) (lf 15772262603)) (node (lf 66527500755017) (lf 1044957720237375526) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3424567) (lf 6567806592340562624548) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1144050657881211000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 101553901283135817486237712) (lf 8265006136212335362102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929871) (lf 882780298318807048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6509813777) (lf 3342697) (lf 8707628905994274553894) (lf 6509813777)) (node (lf 12685107373) (lf 9371846788543219826704) (lf 12685107373) (lf 12685107373)) (node (lf 1728711) (lf 9371900858127027437632) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 8781496930589865377800) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1409359877) (lf 140754267504828) (lf 1153022668266995724) (lf 1409359877)) (node (lf 33538124898317) (lf 954870333990141982) (lf 9002947954557074407474) (lf 33538124898317)) (node (lf 4899528711) (lf 8855364983772758523934) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 129756532932620) (lf 1990887) (lf 1990887))) (node (node (lf 9887797105876965343236) (lf 3326217) (lf 6789167512429386874900) (lf 9887797105876965343236)) (node (lf 837769598262853778) (lf 900825489529700416) (lf 9445831951809099235396) (lf 837769598262853778)) (node (lf 114912724082885) (lf 9371765739143089799212) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 1004403883919212594) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 450583) (lf 3195205) (lf 8707664933691781955620) (lf 450583)) (node (lf 8120705081) (lf 7084306408210998558736) (lf 8120705081) (lf 8120705081)) (node (lf 132505178579089) (lf 9372026953419035902006) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 6125057697579801018376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3020201989) (lf 3482023) (lf 8707709970787567370278) (lf 3020201989)) (node (lf 106115691405495) (lf 8855446040869469945872) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120967257) (lf 8855446071655795523656) (lf 8120967257) (lf 8120967257)) (node (lf 17114800375) (lf 8781695088973470040072) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1006706695) (lf 9408965512754617893054) (lf 1062977062656868364) (lf 1006706695)) (node (lf 15906218149) (lf 1008898686447255592) (lf 8560145035292481929272) (lf 15906218149)) (node (lf 57729796874249) (lf 7379472340983537303592) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 950363984912433172) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3522841) (lf 8707691946493453205524) (lf 9731956875)) (node (lf 4094107669) (lf 1144019869408149568) (lf 4094107669) (lf 4094107669)) (node (lf 114912858300615) (lf 7600959372857044434988) (lf 114912858300615) (lf 114912858300615)) (node (lf 109412288176133265261412394) (lf 1062972119954849848) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3959644179) (lf 3490127) (lf 8707709969688055742500) (lf 3959644179)) (node (lf 1531963) (lf 8855211853688846254096) (lf 1531963) (lf 1531963)) (node (lf 1990867) (lf 9150503897146556252218) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 7674593206973476683784) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 127005875298439) (lf 3441023) (lf 8707664936990316838954) (lf 127005875298439)) (node (lf 17114325151) (lf 6862963501421172195358) (lf 17114325151) (lf 17114325151)) (node (lf 761883) (lf 9372026965513663807564) (lf 761883) (lf 761883)) (node (lf 113643749955258445950943320) (lf 828743699054886924) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2751602697) (lf 17249067233) (lf 9002749776382260445198) (lf 2751602697)) (node (lf 16040419471) (lf 1080958479508570156) (lf 9445831945212029468728) (lf 16040419471)) (node (lf 128106595131529) (lf 7527136365566029725736) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 950367284521107492) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 3162411) (lf 9002947938064399990804) (lf 1187857)) (node (lf 34638307680295) (lf 1080977173353726030) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412361) (lf 9150539918246993887276) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429734148749317144620) (lf 1062965524495695952) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12617728148) (lf 3391835) (lf 8707800041680603316260) (lf 12617728148)) (node (lf 138001260109995) (lf 9150422809263519252496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1098997070630109332) (lf 9150485886046581620800) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419314385) (lf 8707664918298619166728) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 92919941079177) (lf 837759150552727568) (lf 9445579735936314867754) (lf 92919941079177)) (node (lf 12953559225) (lf 9371765731446508404766) (lf 12953559225) (lf 12953559225)) (node (lf 1663131) (lf 9372026976508780085344) (lf 1663131) (lf 1663131)) (node (lf 141303956185273) (lf 1071946878649925644) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1138823) (lf 17249034485) (lf 936846584397053964) (lf 1138823)) (node (lf 10994736881380184383522) (lf 1116999919636250640) (lf 9445561725935851864114) (lf 10994736881380184383522)) (node (lf 125908377215173) (lf 7822320294045380313118) (lf 125908377215173) (lf 125908377215173)) (node (lf 140752589668568) (lf 116009885581324) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 2885787659) (lf 3219847) (lf 6567779561946705330196) (lf 2885787659)) (node (lf 12953395345) (lf 900827140340645946) (lf 9445804925813288452156) (lf 12953395345)) (node (lf 15772246155) (lf 9371954888128416448552) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642281) (lf 1004406082405629994) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3178813) (lf 7231889378995314442276) (lf 12013723795)) (node (lf 1515577) (lf 6862900443329807499280) (lf 1515577) (lf 1515577)) (node (lf 114912858316945) (lf 7527172402059630149686) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584177088541573222) (lf 1152996279987568648) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 794689) (lf 3309933) (lf 8560090982201348735014) (lf 794689)) (node (lf 1564735) (lf 8855355968876922372112) (lf 1564735) (lf 1564735)) (node (lf 2023647) (lf 9150666030031676768320) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 8707718961494147710984) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483134469) (lf 70927023792239) (lf 1044938474622779404) (lf 2483134469)) (node (lf 59927477723173) (lf 1080971123556745246) (lf 9445795913116475555890) (lf 59927477723173)) (node (lf 15503794375) (lf 8855392005370522796062) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 140751649374220) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270329483268) (lf 3293453) (lf 9445498659048394145812) (lf 9887797121270329483268)) (node (lf 8929061901273685835922) (lf 927847087293972544) (lf 9445795929609149972560) (lf 8929061901273685835922)) (node (lf 1062963875027697860) (lf 8264979109117012951084) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789159081) (lf 1062965522482430002) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671546503) (lf 3293511) (lf 6936804524210208047140) (lf 10671546503)) (node (lf 8120705081) (lf 8264898028930557345808) (lf 8120705081) (lf 8120705081)) (node (lf 132506252353681) (lf 7600923351756606799930) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 6936714436824497684488) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8412490009117514285188) (lf 3408249) (lf 8707718977986822127654) (lf 8412490009117514285188)) (node (lf 106115691372703) (lf 9372026932528314974224) (lf 106115691372703) (lf 106115691372703)) (node (lf 991321) (lf 9372062992111659581512) (lf 991321) (lf 991321)) (node (lf 16577880247) (lf 9003074032256896827400) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764852231) (lf 70927023808577) (lf 1099008059235991564) (lf 4764852231)) (node (lf 1400999) (lf 1116999921246863400) (lf 8707746009480191049784) (lf 1400999)) (node (lf 99135754527527676485861384) (lf 8264916056523206393896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 950350791846445092) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431687) (lf 3178789) (lf 7231970434992514236436) (lf 113809185431687)) (node (lf 7852204053) (lf 954873085252239432) (lf 7852204053) (lf 7852204053)) (node (lf 131405532717199) (lf 9150485875051465343020) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 1153044112502423608) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269899) (lf 3375445) (lf 7674701308757696561188) (lf 1269899)) (node (lf 34638576115755) (lf 7084369458605781860368) (lf 34638576115755) (lf 34638576115755)) (node (lf 64327672045637) (lf 9150539925943575281722) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 9445480638052814864392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 22542605918217) (lf 3211649) (lf 7231952432688632627242) (lf 22542605918217)) (node (lf 70922862583869) (lf 7600833264370896437278) (lf 70922862583869) (lf 70922862583869)) (node (lf 1007691) (lf 8855446074954330406990) (lf 1007691) (lf 1007691)) (node (lf 113643749955258445145505848) (lf 1062930883167813644) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 79791760605864921497911300) (lf 141304358969537) (lf 6789167509130851991566) (lf 79791760605864921497911300)) (node (lf 1417385) (lf 837769597188259894) (lf 9445588753031174275132) (lf 1417385)) (node (lf 8560262142083443769540) (lf 9150449844055423057960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1062965521542905892) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973577) (lf 3326251) (lf 9445795896623801139220) (lf 1140973577)) (node (lf 101717107957927) (lf 1008922877850550356) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750412305) (lf 9371954890327439704108) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726093) (lf 1099008065611399276) (lf 15906726093) (lf 15906726093))) (node (node (lf 4228112399) (lf 3473761) (lf 8707908128071660404772) (lf 4228112399)) (node (lf 9224227824150619963546) (lf 7600923328666862616592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974937) (lf 8265060184905422045248) (lf 974937) (lf 974937)) (node (lf 9445818464107210014928) (lf 7010591485112017682440) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 128105521160359) (lf 864780748316999696) (lf 9445615764733333897258) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 7600896314765679738910) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321741) (lf 950340894362599432) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360888) (lf 846767993437601804) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1204363) (lf 16846332093) (lf 846777889042399244) (lf 1204363)) (node (lf 15772000427) (lf 837759151492251678) (lf 9002857882564526833714) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 9371846796239801221150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 116010825220108) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3350935) (lf 7674584206371291693076) (lf 13624270987)) (node (lf 1080969475229286544) (lf 1008908582051905594) (lf 8707800055974254477374) (lf 1080969475229286544)) (node (lf 44535388872717) (lf 7084369473998944649260) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 1044951123436044330) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704425491) (lf 3350935) (lf 8781415881189735350308) (lf 5704425491)) (node (lf 8120639543) (lf 7600770206279531741200) (lf 8120639543) (lf 8120639543)) (node (lf 132506252353743) (lf 9150503894947532996662) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584176538450182222) (lf 6051198663690790535176) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 352291) (lf 3260783) (lf 6936804525309719674918) (lf 352291)) (node (lf 35738356211743) (lf 8265069165716397735952) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023575) (lf 7822338331533634011208) (lf 2023575) (lf 2023575)) (node (lf 16443547861) (lf 8707745983091911983112) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000343173) (lf 115457138711704186097745982) (lf 1153024867290284044) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 1144021518340046878) (lf 7231970454783723536440) (lf 11068532865973856010252)) (node (lf 8486430125394151096454) (lf 9150593953745941037086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1597603) (lf 950352989393338382) (lf 1597603) (lf 1597603))) (node (node (lf 43432789794823) (lf 3244303) (lf 7674647256766074994708) (lf 43432789794823)) (node (lf 7852204083) (lf 1008911880586788928) (lf 9445795942803289505896) (lf 7852204083)) (node (lf 129756332400836) (lf 7527136367765052981292) (lf 129756332400836) (lf 129756332400836)) (node (lf 8855486620552901755048) (lf 1153037515030003762) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 466967) (lf 3457353) (lf 8707691955289546227748) (lf 466967)) (node (lf 136901614297257) (lf 6715389541134645952528) (lf 136901614297257) (lf 136901614297257)) (node (lf 8855446076609906966672) (lf 9150449853951027707962) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10847144912192706764834) (lf 3506553) (lf 8781695105466144456742) (lf 10847144912192706764834)) (node (lf 140200686117023) (lf 7084306415907579953182) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101272265) (lf 8265096220299510841420) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363702) (lf 765690004797243404) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208302727) (lf 70926621089889) (lf 7674512145478718750734) (lf 11208302727)) (node (lf 1564839) (lf 878304193461829676) (lf 9002947957855609290808) (lf 1564839)) (node (lf 128107132035271) (lf 7084369471799921393704) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 950357388916310052) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3326245) (lf 9002857866071852417044) (lf 10671480971)) (node (lf 7852040213) (lf 1144024269602144328) (lf 7852040213) (lf 7852040213)) (node (lf 8781650092566125297806) (lf 8855355984270085161004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 1153044112770859068) (lf 16846250155) (lf 16846250155))) (node (node (lf 12550660251) (lf 3539285) (lf 9002866882067200196644) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 9150404794865009737744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762089264516544363790356) (lf 9150666026733141884986) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 7674611221371986198536) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 57727112241161) (lf 734173610343907344) (lf 9445561721537805353002) (lf 57727112241161)) (node (lf 4362575929) (lf 9150359766565317345310) (lf 4362575929) (lf 4362575929)) (node (lf 1827027) (lf 9372062995410194464846) (lf 1827027) (lf 1827027)) (node (lf 141303956299961) (lf 801730896981164044) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 92918464454789) (lf 17249018081) (lf 6936804512115580141582) (lf 92918464454789)) (node (lf 1581225) (lf 918841538581725238) (lf 9445615774628938547260) (lf 1581225)) (node (lf 8560262142083443769480) (lf 8855337967672552390696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1098994318561935396) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 3227955) (lf 6789149506826970382372) (lf 44531361882121)) (node (lf 105015777091735) (lf 1080987068958376032) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535388905489) (lf 7084387493895012302902) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175177901) (lf 1153055659186454644) (lf 16175177901) (lf 16175177901))) (node (node (lf 999903581552459926) (lf 3195235) (lf 8781713118765142343716) (lf 999903581552459926)) (node (lf 35738222026797) (lf 9150449830861283524624) (lf 35738222026797) (lf 35738222026797)) (node (lf 581655) (lf 7822347334334842257472) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 15637749925) (lf 900827137522073616) (lf 8781713122063677227050) (lf 15637749925)) (node (lf 1614019) (lf 9150422816960100646942) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 950352988990685192) (lf 1040479) (lf 1040479)) (node (lf 9445854496202495295672) (lf 801734195516096524) (lf 9445854496202495295672) (lf 9445854496202495295672)))))) (node (node (node (node (node (lf 548883) (lf 2056427) (lf 1044928579017981964) (lf 548883)) (node (lf 15637881001) (lf 1008895936393117712) (lf 6936804531906789441586) (lf 15637881001)) (node (lf 97926090784102505085681668) (lf 7822284265248361283614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 1004417075240370184) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 141303956250849) (lf 8560136005003482988558) (lf 900799099506311300)) (node (lf 1974417) (lf 1080971125167358006) (lf 9445669817824467091516) (lf 1974417)) (node (lf 5167996939) (lf 9150503887250951602216) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 950362886608748582) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3522869) (lf 8781397866791225835556) (lf 14026940559)) (node (lf 105015642841239) (lf 1117024662070427760) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750363153) (lf 7379562420672666271798) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906480301) (lf 828737101985054728) (lf 15906480301) (lf 15906480301))) (node (node (lf 532511) (lf 3211625) (lf 9445831934216913190948) (lf 532511)) (node (lf 12953559227) (lf 8265042144118633463824) (lf 12953559227) (lf 12953559227)) (node (lf 1777863) (lf 8265096213702441074752) (lf 1777863) (lf 1777863)) (node (lf 66528306159701) (lf 7674692286165279014920) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 7158066364012550996100) (lf 16443613373) (lf 1062950674377408524) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 900827138461597726) (lf 9002866889763781591090) (lf 33538124898341)) (node (lf 1630279) (lf 9371864810638310735902) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 116011630624780) (lf 1876163) (lf 1876163))) (node (node (lf 42332338626571) (lf 3211529) (lf 9445471637450629873684) (lf 42332338626571)) (node (lf 102816619585683) (lf 1116999922454822970) (lf 8707908145663846449220) (lf 102816619585683)) (node (lf 100344827885064449117683724) (lf 8264961094718503436332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915977) (lf 1153037514493132842) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 116558232961156) (lf 3522881) (lf 7010564478907416199204) (lf 116558232961156)) (node (lf 8120639543) (lf 9371657637358869921808) (lf 8120639543) (lf 8120639543)) (node (lf 114912724066449) (lf 8855446061760190873654) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194319) (lf 8707529810309797806088) (lf 16175194319) (lf 16175194319))) (node (node (lf 1466531) (lf 3408241) (lf 7231970444888118886438) (lf 1466531)) (node (lf 69823216705567) (lf 8855391997673941401616) (lf 69823216705567) (lf 69823216705567)) (node (lf 8120901717) (lf 9150512912042392404040) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 8781587002582412951560) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 9445881521099733975230) (lf 1062963868517138444) (lf 13221798021)) (node (lf 130303739125925) (lf 900827139132686376) (lf 9002857885863061717048) (lf 130303739125925)) (node (lf 57729796874309) (lf 6715389554328785485864) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 950357387842568212) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961593097067841052678) (lf 3424537) (lf 7010591491709087449108) (lf 9961593097067841052678)) (node (lf 7852154917) (lf 1080971125838446656) (lf 7852154917) (lf 7852154917)) (node (lf 100948774286038799349235726) (lf 9150449846254446313516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 950373882933149752) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832359645192) (lf 3408207) (lf 7231970443788607258660) (lf 10330573028832359645192)) (node (lf 136351858475176) (lf 7600833256674315042832) (lf 136351858475176) (lf 136351858475176)) (node (lf 679955) (lf 9150485882748046737466) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 6567788562548890320904) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100616656707719) (lf 3359103) (lf 6789203553321033809962) (lf 100616656707719)) (node (lf 12819292319) (lf 9150341752166807830558) (lf 12819292319) (lf 12819292319)) (node (lf 761939) (lf 9150593979034708475980) (lf 761939) (lf 761939)) (node (lf 70926621122617) (lf 738671705165299724) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 13356032135) (lf 14167680482238152835136) (lf 7010501416418004992014) (lf 13356032135)) (node (lf 1958031) (lf 1008900885470511148) (lf 8781713129760258621496) (lf 1958031)) (node (lf 114912455598217) (lf 9150422822457658785832) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1004406082002976804) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706439) (lf 3309863) (lf 8707745989688981749780) (lf 13892706439)) (node (lf 34638441930803) (lf 1144026468625399884) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412365) (lf 9371873825534146887724) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722662989) (lf 1062965523690389572) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1261716) (lf 3490135) (lf 8781532974780047196196) (lf 1261716)) (node (lf 103916399583387) (lf 7822257235954015617040) (lf 103916399583387) (lf 103916399583387)) (node (lf 134704470204565) (lf 7822320312737077985344) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 6936777487219280986120) (lf 16175177961) (lf 16175177961))) (node (node (lf 10920940896786378440740) (lf 774698305241579536) (lf 8707709972986590625834) (lf 10920940896786378440740)) (node (lf 12953575613) (lf 8264961087021922041886) (lf 12953575613) (lf 12953575613)) (node (lf 2056403) (lf 9372026969911710318676) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 936838887815544844) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 17114816699) (lf 1153014971685486604) (lf 1204357)) (node (lf 1400875) (lf 1080943082922860560) (lf 8707691962986127622194) (lf 1400875)) (node (lf 117111747322053) (lf 9371810767442782191646) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441489) (lf 116008409006092) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900812294115631236) (lf 3162371) (lf 8707908115977032499214) (lf 900812294115631236)) (node (lf 12953428113) (lf 864793393975787578) (lf 8781713131959281877052) (lf 12953428113)) (node (lf 13758980235) (lf 9150539916047970631720) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 950357389318963242) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3506487) (lf 6789167521225479897124) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 6198817656675055681552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 114912858317001) (lf 8855301946572114755638) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 936823494652559368) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6510092319) (lf 3457387) (lf 9445498668943998795814) (lf 6510092319)) (node (lf 1548475) (lf 7600977371862391160848) (lf 1548475) (lf 1548475)) (node (lf 2023635) (lf 8855446067257749012544) (lf 2023635) (lf 2023635)) (node (lf 8121131093) (lf 9002857859474782650376) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483101701) (lf 137455329968316) (lf 855787287454646284) (lf 2483101701)) (node (lf 59927477723179) (lf 1008895937332641822) (lf 9445669812326908952626) (lf 59927477723179)) (node (lf 5302181895) (lf 9150512888952648220702) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 129757338238988) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3178765) (lf 6936741465019331723284) (lf 81000834017446539126980612)) (node (lf 1089973376620322978) (lf 900827140743299136) (lf 8707908152260916215888) (lf 1089973376620322978)) (node (lf 130306155323595) (lf 7084387488397454164012) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899561) (lf 950362887414054962) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3691241495) (lf 3227973) (lf 8781451909986754379812) (lf 3691241495)) (node (lf 466985) (lf 7379454313390888255504) (lf 466985) (lf 466985)) (node (lf 132506252353737) (lf 9372062982216054931510) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 6272631650169745866760) (lf 17114718439) (lf 17114718439))) (node (node (lf 88255274378863047984037892) (lf 3506545) (lf 8781496947082539794470) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 9150593946049359642640) (lf 12953575611) (lf 12953575611)) (node (lf 794713) (lf 9150593976835685220424) (lf 794713) (lf 794713)) (node (lf 16712130791) (lf 9003056017858387312648) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617319431) (lf 2105473) (lf 1099005860212703244) (lf 2617319431)) (node (lf 15906349229) (lf 1008913530189774888) (lf 8707718987882426777656) (lf 15906349229)) (node (lf 99135754527527676485877828) (lf 7527046293573482151976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 950367283447365652) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431691) (lf 3359007) (lf 9002839851673342902292) (lf 113809185431691)) (node (lf 7852236857) (lf 1144019866924638272) (lf 7852236857) (lf 7852236857)) (node (lf 131405666967755) (lf 7822320301741961707564) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 1098994319904112696) (lf 16040960235) (lf 16040960235))) (node (node (lf 3959644171) (lf 3539279) (lf 8781496945983028166692) (lf 3959644171)) (node (lf 34638710399027) (lf 9150359758868735950864) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728659) (lf 9371864826031473524794) (lf 1728659) (lf 1728659)) (node (lf 13577380161132323242064) (lf 8560036922513145774088) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 8486322021408760414342) (lf 3473791) (lf 9002812842170206535722) (lf 8486322021408760414342)) (node (lf 9371810785588751548574) (lf 7084324430306089467934) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 680011) (lf 9372062994310682837068) (lf 680011) (lf 680011)) (node (lf 113643749955258445950943288) (lf 846758097832804364) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4899086345) (lf 17249067201) (lf 9445471634152094990350) (lf 4899086345)) (node (lf 16040386703) (lf 1080971124496269356) (lf 7674701321951836094524) (lf 16040386703)) (node (lf 128107668971721) (lf 7600923341861002149928) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 950373881590972452) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3195179) (lf 8707908119275567382548) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 1117005970372755534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434569) (lf 9371900847131911159852) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 1071972723750453328) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1540244) (lf 3318163) (lf 8781587017975575740452) (lf 1540244)) (node (lf 7010609527555859234970) (lf 9371783738148436525072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1098995421161226388) (lf 9371846814931498893376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248952553) (lf 9002812823478508863496) (lf 17248952553) (lf 17248952553))) (node (node (lf 12416524455) (lf 837748700024881168) (lf 8707718980185845383210) (lf 12416524455)) (node (lf 141300197728441) (lf 7084387480700872769566) (lf 141300197728441) (lf 141300197728441)) (node (lf 2056347) (lf 9372063005305799114848) (lf 2056347) (lf 2056347)) (node (lf 141303956054201) (lf 1098968476816801804) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 1204359) (lf 17249034477) (lf 1062947375842476044) (lf 1204359)) (node (lf 10994736873683535806474) (lf 1143993478645571600) (lf 7010609522600271380530) (lf 10994736873683535806474)) (node (lf 117111478853765) (lf 8265042151815214858270) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668560) (lf 122606955347980) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 2885804043) (lf 3227907) (lf 6789140490831622602772) (lf 2885804043)) (node (lf 16174817449) (lf 918841538850160698) (lf 9445831947411052724284) (lf 16174817449)) (node (lf 8634004080183119200394) (lf 9150666016837537234984) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 950363986388828202) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013756563) (lf 3195197) (lf 7674611236765148987428) (lf 12013756563)) (node (lf 4362543159) (lf 7084261372214724771856) (lf 4362543159) (lf 4362543159)) (node (lf 123709085573321) (lf 8855337975369133785142) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 6789041405042750504968) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6510092305) (lf 3342701) (lf 8707664934791293583398) (lf 6510092305)) (node (lf 35738356244535) (lf 9150503874056812068880) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826967) (lf 9372026958916594040896) (lf 1826967) (lf 1826967)) (node (lf 16712114405) (lf 9002866866674037407752) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630618117) (lf 70927023726655) (lf 1062952873400696844) (lf 4630618117)) (node (lf 59926403915789) (lf 1116982328389730334) (lf 9003083062545895768114) (lf 59926403915789)) (node (lf 13490512007) (lf 9150539910550412492830) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 140752454680588) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3326221) (lf 6789203541226405904404) (lf 1171471)) (node (lf 4094107699) (lf 927848738507571264) (lf 9445804936808404729936) (lf 4094107699)) (node (lf 114362968260804) (lf 8855274919476792344620) (lf 114362968260804) (lf 114362968260804)) (node (lf 136904835670185) (lf 1062972119552196658) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282224791) (lf 3375433) (lf 7010591500505180471332) (lf 12282224791)) (node (lf 8120639529) (lf 8855193839290336739344) (lf 8120639529) (lf 8120639529)) (node (lf 8855446076609906966728) (lf 7822284280641524072506) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 7010501413119470108680) (lf 1974385) (lf 1974385))) (node (node (lf 1026913085091496068) (lf 3424633) (lf 8560226090190170095654) (lf 1026913085091496068)) (node (lf 140200686117047) (lf 9372062961325334003728) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272277) (lf 7822347340931912024140) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 9445795890026731372552) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4765048839) (lf 70927023743073) (lf 1153051255569743884) (lf 4765048839)) (node (lf 1564843) (lf 819749701120606252) (lf 9445615772429915291704) (lf 1564843)) (node (lf 114912455614661) (lf 8855211866882985787432) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 1004393987374891044) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497359) (lf 3195173) (lf 7674692292762348781588) (lf 10671497359)) (node (lf 4093943829) (lf 1008916280780783688) (lf 4093943829) (lf 4093943829)) (node (lf 131405532684431) (lf 9371846803936382615596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846282987) (lf 1062965523153518652) (lf 16846282987) (lf 16846282987))) (node (node (lf 1532059) (lf 3391829) (lf 8560145024297365651492) (lf 1532059)) (node (lf 32439015923739) (lf 7822239221555506102288) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995510293) (lf 8855446063959214129210) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107217) (lf 6789167505832317108232) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 57727112241189) (lf 3277185) (lf 8560118005998136262698) (lf 57727112241189)) (node (lf 4362592313) (lf 7822194193255813709854) (lf 4362592313) (lf 4362592313)) (node (lf 614427) (lf 9371954909019137376334) (lf 614427) (lf 614427)) (node (lf 113643749955257345633878072) (lf 1153002877057400844) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 92918464454791) (lf 141304358904033) (lf 6936741461720796839950) (lf 92918464454791)) (node (lf 1581229) (lf 878304194132918326) (lf 7674728343549600366652) (lf 1581229)) (node (lf 7969930299079227113608) (lf 9371810772940340330536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1062972118612672548) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 3391789) (lf 9445831925420820168724) (lf 44531361898505)) (node (lf 101717107957911) (lf 1080980471888609364) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843434513) (lf 9150666019036560490540) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726061) (lf 1099008066416705644) (lf 15906726061) (lf 15906726061))) (node (node (lf 86441664369572064459407374) (lf 3490145) (lf 8781695104366632828964) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 7822284257551779889168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 729111) (lf 8855355995265201438784) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 7231952413996934955016) (lf 1990771) (lf 1990771))) (node (node (lf 128104447402121) (lf 864770297789153296) (lf 8707800044979138199594) (lf 128104447402121)) (node (lf 1597507) (lf 7822257243650597011486) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 950349690455752712) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812229816) (lf 936839987327189004) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1335435) (lf 16846266557) (lf 855785088431357964) (lf 1335435)) (node (lf 12550758539) (lf 878304192522305566) (lf 9445579740334361378866) (lf 12550758539)) (node (lf 7822338331541218279556) (lf 7822338308443889827870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 116011093688332) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3482023) (lf 8560027921910960783380) (lf 11476885643)) (node (lf 1466419) (lf 1008913531397734458) (lf 8707908142365311565886) (lf 1466419)) (node (lf 59928820162573) (lf 7379517379178834346028) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 1062965521945559082) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5704425477) (lf 3375425) (lf 9002776810074652622884) (lf 5704425477)) (node (lf 4362543159) (lf 7822131135164449013776) (lf 4362543159) (lf 4362543159)) (node (lf 123709085573265) (lf 9371864823832450269238) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 6567707497755597504520) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 417827) (lf 3285391) (lf 8560118003799113007142) (lf 417827)) (node (lf 69823350956087) (lf 8855364976076177129488) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002143725928598) (lf 8265060189303468556360) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 8781532959386884407304) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074084997) (lf 115457138711701987074490430) (lf 1062953972912341004) (lf 11074084997)) (node (lf 11611234469) (lf 878296496611885096) (lf 7674692312553558081592) (lf 11611234469)) (node (lf 1646665) (lf 9371954882630858309662) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 950362884998135822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961376916589078724614) (lf 3293455) (lf 8707664924895688933396) (lf 9961376916589078724614)) (node (lf 4094058533) (lf 1008913531800387648) (lf 9445804950002544263272) (lf 4094058533)) (node (lf 1695823) (lf 7600923344060025405484) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 1153044112099770418) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 172041) (lf 3375437) (lf 8781478931584518651940) (lf 172041)) (node (lf 136902151184553) (lf 6862963493724590800912) (lf 136902151184553) (lf 136902151184553)) (node (lf 8855446076609906933904) (lf 9371810782835944980538) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 70926084202601) (lf 8707601867903835865096) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10847144904496058220550) (lf 3539321) (lf 9003056034351061729318) (lf 10847144904496058220550)) (node (lf 12819325111) (lf 7379454321087469649950) (lf 12819325111) (lf 12819325111)) (node (lf 16711950553) (lf 8855392030659290234956) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 828740400519954444) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355786375) (lf 70926621089857) (lf 8707529813608332689422) (lf 13355786375)) (node (lf 1368207) (lf 864785697394393132) (lf 9445669815625443835960) (lf 1368207)) (node (lf 114912455614601) (lf 8855256902879259574312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1004400584444756004) (lf 16443613413) (lf 16443613413))) (node (node (lf 113810124955787) (lf 3162407) (lf 9445579723841686962196) (lf 113810124955787)) (node (lf 11363464596172407341076) (lf 1008918477656555596) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 8781650092566125265038) (lf 9150503889449974857772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 1062972120357503038) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550627475) (lf 3359063) (lf 9445588739837034741796) (lf 12550627475)) (node (lf 105016045559987) (lf 9371765723749927010320) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726248130400632852) (lf 9372026955618059157562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 8560054936911655288840) (lf 16175194345) (lf 16175194345))) (node (node (lf 31338833158153) (lf 711647910458277904) (lf 7010609518202224869418) (lf 31338833158153)) (node (lf 8657575997) (lf 9371720695450234617886) (lf 8657575997) (lf 8657575997)) (node (lf 1827019) (lf 8855446078252865290324) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 828752495148040204) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 110510650499205) (lf 17249018049) (lf 8707691943194918322190) (lf 110510650499205)) (node (lf 1384593) (lf 927848737836482614) (lf 8560226102284798001212) (lf 1384593)) (node (lf 8560262142083443753096) (lf 9150485872852442087464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1099000915631702052) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957261) (lf 3375413) (lf 6936723459416915230756) (lf 5435957261)) (node (lf 135802505339063) (lf 1117015863829921888) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192781) (lf 8264979114614571089974) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 1153055659991761012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 999903581552459918) (lf 3228003) (lf 9003074047650059616292) (lf 999903581552459918)) (node (lf 4094124077) (lf 9371810759746200797200) (lf 4094124077) (lf 4094124077)) (node (lf 974871) (lf 8265069192104676802624) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 8781478916191355863048) (lf 16577880243) (lf 16577880243))) (node (node (lf 101716168319113) (lf 918823943845543952) (lf 9003074050948594499626) (lf 101716168319113)) (node (lf 1630403) (lf 9371783745845017919518) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 950362884595482632) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 828755793682972684) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p39905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bbc39c82611f4d4e7603381cea73706e479d82c5058e3c947d49399808a4c224c4c1a303723cec7c39325057e0b647b48fa905ea1df496447f58fea16243fe4161936226220afc16102be009a458c9c311614e5e4e489b2a72b23c444c932ea72720241bb53918d963e9a447c88f0011224e4498008a71f1df47d44919936224629c6c9b113254e2e1fc86510ab21032966c1a12599233625885f09147228c46641b7834219740db53898cc64e1e0d081b6a70b0ff4212538380ce167a9c0c6750d754dee364937aa6ff199c9bec1a103654dee01b809509424d5c377533b83424cea9bcc61f11c2270c4be533383424cca4cbc1132699227644e8996a6ef270446f53718342011c33481b68c97192c25086f0930719d43f086ba91332264471467d8c3e22744c144d7904e3ea2031c3ff00c6135c33e843ca67f4cfc7ae534f8d9208529a4c6d1268f1b4c2f853398f0220ba4bdc4010be1073631f8027039a18fc01387bb02720c420dcc1a112f64d1c7bc934f1e4a0aec99c82cd05aa4d247b48f5d1f0e3ea40e881eb03fa1df40ce86671e9a3e8c0dc866f001e4d341588f0f069a0b940de937126eb23849b9c9c311dd4d264bd93431f3206840d9934903614dc604a821b0d924dbe4138fa4a6db055c1b9536b834206e29b4c8271f0d4d9e9ad88aea6cb0ff402386690841210e421888ca6c70ff402386690845224644888df03794d860d0865d03654d6e4e088eca69f25ec0d08043269e3e9433181b8a69f3c3c4bd81a1269e4ce47ae534f84621b8c021897b268e3de40d081b90362189432e86690cce07ac7d18f991f5212843e482cf1f0e12f466f82bd1ed2044c96482b30f620d7c3fc858b062125ee0d0824d049608fc7d28f871e1e3d749a7897b1f3219a40db81f903fa3de49ad8f2526c64d949ae9360a6cb159c1678fa8a6c30ff49b08424a6c7044c15b8f68a6c3009c9afc48f09714d7600b8126a6b73e8c32183fd1e1e089408c803326b6126421084250b7211f421b930302d94d6e04a86c926b31bc49abc0b326ab26549a9c96f11694d462dc856ca66f22cc99ac9b1125d25ee7878037049a3e94250864d07f2092c7c3823f1eba4d3c04a86c9033a08940d0897b036e18943338fa90de226444c98891113223b44978219081a0d341a985591ed24cdc792497b9e1e00dc1268fa50942092c11f8f5d012a08940d081eb03fa3d347d1866f12f6224499a497b9f4a3c3c32683f9012a1b240ce8f8711da25ec10c861f069a0d4c3bb8f690566044c08b8164a69f0254364819d044a06840078029008e010c7cc8f2507f2193425080b3115e22cc448889911da24bc10c840d069a0d4c2ac8f691f524d363be82b2a68f07e40d093431f324d1c0d9934980863c947878029001e0fe40d086250c82197433186671f463e947d484a10ab21034495892f1122226446f897b11664d247ae934b812a08c4059534984b6096412a8fa71e363d34363866d00a6066c30f81c30ef20b941588f68a68f07e49a2c1a103614d0e0d080470cd206d29a0c993267b26c446c46df8dbe02841115339a6723c9499e8f7903f206cc0d886230cce00347d4822305920b6c7b4933f86c23e1a99ec2cd05760b547c38f691f520d8499dc6670efa0acc00781b8a673010c0d881b903f218943338f791f520b3c15e8f871ed20d8499bc11305654cd645780b292ff22644bf861ea6670ab4157800f0c4a06e2998c5b70c254cbe0ce8053037d233e4e488cea65b196c35c532b8cc220a2994cc41176602e46ec53259e763e1c16b8f24a6474ca4992932309f613945cf5329a6524c8c5c484e917054ca69948da109d63692994c50309ee366a993c1a702a6055c15953258a1213f42788dbaa6472e3c5ca84ef17014c86027866f037d4c7e62c869719a94c761958d6c977f16142c18155014217c2450c9b71372248a3b6c76d177e306c34a8c18913f26ec4de889f114224f44658453263715f40a3531993764c5e4d6893ca62b18042de85310c252f1606893108edb1db45e3869317891db634b869918811b0e3b686c18d8618843604f298c0215242db859e910f18042df88870c293c7678e8f29058a3d0a78ec2c9058e3c72989c6010a22122c26d531182a205ea987c60325ed38960cd8199033a43e2234c46908b2167a711ce231c4a167a986d3050e69204640988110c7d4c2e0ad802688ff19bc0e0447988fe161c23c530987fa159c3328424a60f068433481b8a60b1b6436b85f0a607054c0aa8026a60325cc351c9c512ad1a86351861b0d414bfe0ad80a2a5fb120c25252fb892613824a6c8a112994be630184330916143c26d52f78866137a97ac80f10914bce30085230c214bc6404882e92a30e4c0b7436786ce027c1114371925a270c4a8436f86e217bc1b752ef8d921bb2976c66d0d961c5a975c6590d714ba637a87010c7d4b9e37b87030c7d4b960ae817ca5c70c5c1cb92e185420bba96fc12d0242051a96ec2a106f60b8296dc5b525b30c9c3e852d78e821cf494452d5a5aa4b5c61e818b175d4b5e0c7819716494b566068d91031a2df2969d2d3181a06246c852d3832a061c61e45718a8615c42e2855ea5a305440be52cf86560c6c68852cd808606e2965c19d06a20852964c11305614b1e0cc81aea58b4b1401a802f1e194b167f2802b1e71) (ReplayFast.packedGroup 6 0xb940dc8f3b033223b44e088d525de0eac4c486531f463ea410387e4a5970114330836b06da1b5446693090e121da441543aba76a3e1c0dc83ab1e75109615393b51f0e085417a8f4d05e63e4c0b282a905ca06e479d81990806195401d84251eba089c96588d5138223b646f88ed27454b2e7c381b91e7606640d7898905b207447d18fa90fce1d9c32b933e912306e479d822703324b2c4488212884b085417a8f4d05e60a9c9da816505ca109445ad3b71e1d10960dc8f3b007619547c3819904b609647d393a91e3619cc02981c311be270446a81af03a2042c14e42a7a76a3e1c10a82f51e9a0bcc7c98165054e0be417b82e5034e06e479d81991f4a193c11a88b511aa23644e089b111be23b44c988b327463c3c7ae836d084a3e64250825b1f4e1b1c378442583723cec78780351f0e3e9411a82e507fa4e3c10f81b91e7606640228027009610940e1865b0cde3e8a9c7c567105d0eae0cc83aaa67f1e7c35d86c10aca19e423b48b5a76a3e1c0dc8f3b046a193c0cc8f0f006a0eae0d7898905b207449d88fa2843305d41d5421582ca06e479d82151f4a086411a822b267d086610a8fa503723cec9d993471f52194c0b2834d03323c3c01a88b51f0e0d841f68f5d0d92025410c88f1136223640d781d1068122d69d9938e842b059445a815704294d1e0d3877d056122d69d981a70f020ac210ad3b302ca06e479d8e051c0e085424c88cd1f323c3c01d88b5276e4d1a498c96f12614ede0dc8f3b045208cc99f5347869a06e479d8199016622bc4e088ed271e3e1c1b082131eb922d604a80931eba096478d421582ca0d349a38225049e090c1ba8f5d1e1e025445a8214a71f069c0dc8f3b05b24e3c15848b583723cec01a88f312de22d4055826301e23c6a9a3d34702ca0d847c386d506d24ecc0d3825504b63d349d493b70e114eee9bb88d4a7533e9c7c981b91e76381c3b38769050a0a047d18fab25ea075c1ea883718ed08560dc8f3b033209949c88214931306e479d8649033226229a3cf5d1e1e4ed40b2834d1c0a381c9d493bb268e1c229ddd3b32773069c9dbc62505614ea604a81b91e7600d47c3822703321d9c3ac86f90de63e8c7d393a90d96086447889b111b226260d7898926dd4ed61c78164a767059408b811327660e3c7c353b386f205a29d4c1b91e76381470386550c923e647d188cd0ece1c229b7c1d71e99224604b8fa704ce3c6a23fc6c9012a019c9ad821682cb06e479d847f07da3e1c0b282d91f5105960d3877d269a4c9c089816488ff4ea40dc8f3b03324dbc17282f51e9a4bbc23f8fa30c9219bc0eb81af1122235223fc20708fe4ec63f28fa888ff081c977936f05f20bdc9d481a703723cec7028e070ca60b6416e8f871e4a058c0898f0f0566189431686330c721e042f8847f1f320fe49d8843f2766126425e848f0812093c3b3893304460a7448e8f5d01da22dc04a80aaa7671e141038e051c0e4ecc35d87670ede20a29d9c5c10b3e15a42198127001a125a9d8c785040e1afc35e87ed275f1d9c414447f8f0a081c7028e0708d201141a584210fda2334414442583723cec0cc8e051c0e1094211849908d23e8c0eb847f000a02cc78753ad8cde1a7a9d4c1a703723cec9d48f5d275708a478753a9844a06e479d8e051c0e1b7c9d48f871e1e08dc7d286d5103e0d9c2f853a983723cec1198f0ea7470d4410a82130c3a00140e1464b8e72192a9d0c437004d4e6e04a80b2a6f70fe42ac840aa5971b2c965536f834e06e479d82af055a1df40898fa905ba3c9244ac895035d4bbe0dc8f3b112b00d4787464b8d8e1bb21c2c8ed11be0854109861d000a06fa033c09503723cec7c9819900ce085c10986c906a24e847d2406780ce3d34477889511c2264446a820f03723cec01a8f931c0a381c1c28fa504a61b2432792c703a2074c0eb8f791f460fb49778fa9058e0b743258f691e4a3e641fe865b008a0d2c3ef86f10932108423482f706814bbe7a681b91e76235401a864f258e075c7d181d31ef207443f2c7e706950e160dc8f3b03320e147d487e5258e186c0de82e505da3da40d3877d25920abc1c693248fcb197c0dc8f3b1c0a381c0e881d303ae3de47d18767049e1f9c7c393250d761b0415f862d0c6219e433b8f6925921e7c17b86ff8b72167a1c2c1b927463cea033c8d5041e06e479d80351c0a381c0d192ef1f4619ec37f8f6927364b1c0e8936f1f324dec7d287e51f520b4c16c82dd1ef23e1c79282f50226073c96482ad00ca019c3bf83850b3e1fc41a147e583a21df437e87e4a74f1f9c7bc47e58cae1aec35e87e508ee0ffc973537b87f206e479d88d5006a4b1c0e8899112561b249bd84a10c961cdc2048fa9087e196435e536f834606e479d936f04a64e9c7d493a91ef20b44792811307164d329d4c7e705ea0fb41a153a78cb619ec0d181b91e76381470382d305ba3de479282f5039e4b2413d80650efe4e9623486bca6df19ec0d181b91e764dbc7d493a385b24e861278f86a73f1d5435e539b83723cec32786530caa3e947d48f9926df1df41fe92e68dff4bbc7d1867b132206e479d82b9057e0b1c7bc8f871f521f9c0fa86590d761cdc9b78f9927361bfc7d286c90c9e1bb29b7c1b91e7619549bd936ea5df264446a81b91e7600d432492c703c23de44c4824f1f4a)) (q (ReplayFast.packedGroup 6 0x27244af8580a79f1ecc3db863ea7974f2c62a8601109e18542c4861718a20e449c78bb9030a2ca49ff85350a56316c4018845105620b4367865f0e114f2e4278c511f4a3164429885d18b6315c40193c51772063414d8b28a78b18149e283bd0b3a211a308c6010a5e16f430849279252249a628cc4b18a2061c5dc4c51a80a311c7d28c5918960c849e58c55281231449e753fb939e252e4d6894a98a305443038fa518b2311c3d39315189a16c4a0188ef0c26314c2c58543262203640968c510bf610a42c0895f139226cc3ea869327f5500e7d28c590b62181c27185350a3e14ac62b8c51189e1a4c2fd842909061f544d989c9128a131c26280b70e22500c0bf5409a79631543038c4b0c2a162c988819101ae2ca2a03c6fb0a5a12e2a02cfa518b2312c427885f10c2315c62a86010c2e14d49e75403879a316aa00c7a7063a4b829ffcfa518b2213c4288c5727fb14d430b53fb9102315a9fcc8850c294fde4368614a7eb16c434987d49f5320447d4534f82a24d3a9f9c5ab0a0a18327d4c3bf06e60dd41548fa8a7e319ec35e53efa60605aa9f6c0dd004d4fae402882aa7d318042df8614a7cf148426f53e58d5618fc9f1c6f3100e20a29f0c52b0c254f7e2f7882aa7bb05449edc39102d54f6616c9132a7af26e448648c79372231a9eac7af27a71eac31f53d190120e3c41553cf83222ca248dc91b138d4f3606b9310a797065462553c98e4613629e3c605077a211c2f7817ca78b18141de92d0a7872034405863ea78315344058782a77f036426d53bd8a9215b29dbc40f0ad14ed628a848b096d4ece2a4856892ef25e44bb53b18d9e1d540b249898c0a26229d5c605079a1c94425408f886e167a046c08d0016023a9cfc6750cae4e7a9d4c72b0e5e18fa9d3c1210abd4e8e4018846a73b0a8490b4fa78e3e1c8431f4fa59f4e2ee47d28fa71772312c444818918a94e4608c816e9f4f3e9c9c7c15102d54da618d82eea69f181c1da813702f92f1609a8bc482b7056c065817a9f4b063c7d249119252244299fc5c10d621fea998c15702d5222630085bf11114c964e489c6a6131bec41652ef8bfa1ea41cf883aa59717f43d483a910753ea6110863e9f4f0e446258f99032a31527d2cc551f3318044c44f93886611f27b4c2a105c1222644486149ebb11547a6c9571e4b271449c43c1878204dc9724f1b92ae271446249898b7e2622703c675108926663c987970c7d234e4bc88d2931321f430a491b9392247a477c601266106be01d81ae91c716e42b548df881e15aa46cc07511be270445246818d061a042cf48cb8f72211a44ad3470efa009431f489183461a0c9ce466b8c6618dc08b82b288ff25e446543858cae1aea10cc097017d059632b870880cf019c7b481b91e760e1410c81651f26019c7b481b91e76066430e847f1e9a0bb43358fa704b6099c4c48f5d1e363e941aa8053038623844e188ef11224da2335c1b91e76019c7b486c71f4a0afc9b444d781e202b223fc25504c24e447ae421982ca3e4c0338f6909ae19ac10c82e505da0b9c7a68f7904c207bc7d3866d1f4619643f386bb050a225210cc66b02ca3e4c0338f6903723cec0cc82191f4e096c13082671eba3d3478d83550cde014c04b8fa3043619643af88f11362238c0dd81d103a64e9c35d42198cd605947c980671ed206e479d81991c0e19cc3368f4d1f46095412f81f30cb23d7478d8355012e086c47789c31236086415f82b91f0e3de423f87e70686265c35d83011f4a1dbc1158fab030205d41ed8bce89af23647d2898909ae3e9a4c4c1651f26019c7b481b91e76066412d826104ce3d747a68f1b13320bb402988f11132070a26bc8d91f4a05947c980671ed206e479d81991312270c47789991eba096412a8f1b1e9a014c17681c311c626c44cd84d6933306641aa822b269d262646c8fa502ca3e4c4cc84d789ae3eac41b873b0e29135e41184d691db20dc39f871491b3209c26bc4d71f0d05960dc8f3b04ae3d749d58165136223c44c4416582ca07440338f6903723cec0cc88e304ba098c1328f4d1e363e9c0e981d700a619cc7bc8fa303860fa417282c71f5222563f38342870b0b1c7d4416582ca09747a6416580ce3da40dc8f3b0332095c7ae81651f4a193c364822b070a0a8444a89b111e2085c0018005035e4eec0dd48958332236447181af000206ea1c2c1b91e7608ac3278199070a270446a889482cb135c0b28f8689af019c7b481b9057e3cea0b2c0671ed206e479d82c709ad019e476838f00ce3de40dc81651e753c3e04f85f0931309949c881b91e760664131898884330f4410c4919923223624cbc7670cae19ec0f986ba9313085478d48ed80ce3de40dc8f3b05a20b4c7928fa9116b069c4cb47e58d96085223fc22503723cec0cc824f1f4a11fc787442582260eae0d382ac842b025c10b416585963e1a033c06707560854179816507a24ed47c382f51e9a0b941a684251eba0dac0b544259f2606e479d819911da270448a8382875722d40b242a78cbe20aa033d3b500ce06e49924067a76a3e1c10a82f51e9a0bcc7c982e503723cec0cc82a7075608941218f5d1e1e23b44e0806687570a9c9da8f8702ca06e479d8e051c0e10947cc92cb1eba089c7038e0502ca4ed415384251f324b2c7ae821505ea3d341798f931f0e) (q (ReplayFast.packedGroup 6 0x4b4465780d9072a200465f87111079482e9058cc2a88b10d42cf542389e65114a11543f8906128aa10c03d26ba022a9d3d44308a13e9608c81211f4948369828774a41706240c98bcf16820d0476ac60702a204dc06b817a98ab170443d86b10fe5170e2d787850f3233042a185f3274d15b606b856982ba0f0c156c60702fd032e1a580ca836750143e841b18c0a51fa065ccc3019616142c4858b0366170c4868cbb00e6331c34c8337036250841568cc910a63e0c0468189179e05445e2947d01150ab652f8a6110062114391947b197e20a427687550eae49620d8c90d197601cc663833714be29840c48193179e2d040a88bc502d651f40ad808b1046009c0d88f331f02048c16e8f208367331c66181b30b7251e466041b38b723304661884f0be6150c4868cc7066e16bc090878f0abe255c4e289b50fa21f5c3d28695199221ac66240cb99863b540d9890d198e0cdc52f8a6118aa33042a4856d198a223434a86050312064c5e78b4102a22f14a23816b28fa04dc098838f104632741568027195e15a415080cb241a508c232920aa81f208425e456d8a92213c19b85af0bf2297c530886b19921e940c48193179e2d043038151178a14cc0b5947d071e208c657856d287e046409189c7004e2724065815b1186042c094806b028d31566618ed50366213c4868cc7066e16bc2a185f318aa331434a81210f1e503aa41c52708ed315666185f30a86213c48683370b5e21ac66487a502421e3c62a54818c5a1aeaa3fc13707964b420d9c90d198e0cdc52f947919824b940d9947f198a1a5442e926522861aec33d91a303aa3e0c238829d0206508c92f547f83260a1c5a0543f9002513441d8c9d026e50fa972c5490f3a4b92703c7b71c0d51ee3ce87951f4d51e648683370b5e150c2f98189179e04843c7855f12ae27144da947b0fa61f4434a9479198951ee3d287a719923274a3bc80311953b5666194771982243465d8073198e1a6419b8ed50312064c5e78b410c0e05445e2947d01163dec3b786c09dab243466383371daa32ec039818903262f3c5a08151178a51f4045947b1f0551f60928166a8f75084663947990a651546645477921a32ec0398cc70d320cdc2d785430be604843c7855f12ae27144da88c50fa615fc0a354758de64f3aa10ccc7121a32ec34c8cc50d8221749324ed58c0a508476a54738c0610cc2cf547185aa0b7489a546f83ba43faa36c42909061c4422994430989056e303815aa8cb1a1c23a542d8c0251929c6c6010e2232fc28b8612925f4e34497493ba85a24ea792c42925fa11447928940a8d7197435e54699e9a113a49ec9ad0af624f42295467a81a1f4a068c0cb01a2009aa32c5230c25518e28884b4914322841f15461924e0f8aa2fc807100a18faa2ec5ef105d516e4dc893aa8b318fc4cc87ab0fe5515e37c86f30c7d4bde39392f6a8ab200c1e69414a8a718044408614a8a31f544d9944f939217f44e3883a91fb26c447e544d900217f41d287a910753e967d28cc0a7fb18049fe544b8c0a1c8c422859901b64f9a9dfc6070866146c9df4325864a51263d387d4a88f181c1e6817ca88b036465f48cb8c0e0f2c4655443a83a24da97bc60725ed510624584b8a5ef03a497b455d8a861572a1fc607072a035c0c0543d8ad24edc20a8708a877180430a54398d9e4f3aa1bc6950d32334aa1ac42908a550ce65f9313197950c63a9942f936e50b64dc89a8a83f138c2ff86110a3a14a4a158cbb197e32f449b80b90852120c4e4941ea857184428e8cbb282e32faa14c5bb1f49509e3d687f6a84b1c4465f542389fe14142798cbd19764be465f489b801225bc44d542190a633229e4c4332791504e98b88c89ea71f5438894131375256e4bc895a9e833eb47a081d71ea5507e4a284c6a83b27244a2541b91021842a0cd3251349505630294149f4b15247d253b78a924eda46fc54911bd505e34c85b100e210a42788452a82b21ac3928848a8271d444d5c9ad135550462c5859d0fed502e2f8882927c61bec24b53a38f5e1a943f952e5882a15a294ec60510d21eb44234fa58f3215b262dc60725c9316628c930e98af1ce43a0929c98ab157c629d40d0fa1313e3498452989b122c2f8430d8d26113a185c30b0b3a0c32625c7b91773181443793a296531a4c3a843c18c0e0f0251fc60111164ff2486d40b1772062462a8c5b0b6e314c486818516524c546268601030e312c7d28c59147e0e4444286170a6a14ac62b86c1189e1a4c20292a9083e4ffe022816e98b7502c5dc818918aa18040c39410921b502c5dc818918aa18040c28b29030e312c486884f27fe185462d8589076e4e8aa08d3f91895503e3eb855f281b1a8c4da540b8c0e2434a04c13702a20f1c0be53db865a4f2e3c787d0a6a315249a8539785de0d744858913938a244a628c543080a156a484c9c9121131261509208988f1cac9e7490d98a20e44486860510de200c415882d278a197c5dc8c4718aa185c9fc8589108a1d5c36781850e1214ac5944c47988e3144486886f10064f145dc812f072220ac3c293cb1f4a31643d385ad27b6055c62483a3063a50043e892cba72e2422486d3cb188e3e9462c8c5b28122ee409783a927b6055c6248801259627344dc890d28014f6e9ed8c50a8134f746285405a64a26caa01c42912bf) (ReplayFast.packedGroup 6 0x511e2df8612a87b120c26354338c924b1aa16c157071e05a2980c5f92602157aa15c15102cd50967a68450a84702dc263541f90062122a0ac89b0c3d4fe6400883aa7ef036c26f53f38862187a9e4c86d27914f9e39c84c4a7cb071418853e1a76e1f329e6c78525b54c1e0239306a7931ee49e0c803108d4ede2bd844ea7171c8c9a6c80310894cfe24184c4a64316643fc52df88964a9296ec0450841275e0e2830a939312bc2f849c58e2213124e1c8db26a602d24e0c7b10ff126e62198474936f00f4020856a936304e44d6c05f0b3d106620c93b293471f742cf499f8266009a4c7c5bb0fc211b49d9493f89461314a0e893e931b1a949f249818a9250f244fc5b3113d22560d3889491db19b4476497d862e4b724bcc5a925bd25be16d9470925314649e4464b8c064f9a0d7c655035d1836321864a842b066c10a42a583ba4c820ddc19b0375067e0cf82a4837f066c0df41c38336070a0dec19b0379085e0ce821684270674109421b833a086a204c3f90811102e1fc840a880f0fe4203440d87f210322b0c5430ac1131e2fd84c68abf150c2af455b8a86156a2fcc5f90c1920ee2fe883a82ef17fc0bb483d8bfa20f241cc5fd107121062fe8840899717ec26544c58bf61312264c5fb0991241e4948906926b25e449a400993620022454c9b11151259e4e189669127270c449492d938624b248bc9c3122d235e4e188d68d9b26b43664943935a250a47cc9ad11f123ae4d688ea92c326e44b0496d937226da4b2c9c512c925064e289409203271448048f7938a23da2edc9c90bb5247648e89a292d724744c64933923a24ca218c96f086122fe4b788be915725bc4554969933e275a447c9c1111d22e64e088b88d9b263c366461f9302187a4b3c97d0c3d176e4b585da92cb25b42ed458192ca16024b1c9690b0125864b18580926b259c2c0489792c21602218c9350861002644b8008a62319bc0e0c19b03814bee2fc93f2a5ef007415952f58b724eda41fc5fd107d4b6e3d392da9c0f181470352f38c024f82964c51925ed4a76401941491c71524471529b8c0a4fda92cc60127f1482e01c938a8fcb06743f24bc58c0e2f12846c60726213e960d3934c9e77181497a4caf8c064bea20ec3fd0839108e1fe84228f0715343c14367834a0d9a0dac1a10369073e0d181ce8c2f180430b46138c02184a2b7c5490add15ae2a4856a892f100424b441f87fa107a210c3fd0841136e30184da8c33180430c443d87fe10f2111c1a50445137630184dc89b3180c26c44df8c06137a270c60309c12136302884c908b181442248498c0a21220dcc1b91e750ace0d382b2856b069c15a42b1834e0ac2157c1a7055d312e0d392c88303181c0c0417b8c0e05ea0bec60702f9211e3028846909718144254a5f8b7a50b24abc80325390ede1db8c4a928b1ecc9e046df834a1b7a30ac5bd25e5041620984b6819724340658601020a213c4ab8cc714be184465d93fd1682185430b858b09c650ac28e8529283e24dc65f8cbd179e27242fd842909064c444a280b7098d297e4ab8cc70b6a0414427890d198a1a544288cc91006297c14e4a618c0216f430a4a5f8c024c5430a8617197616242db84e30a3e14ac0398845198232fc65e870b080a17ec2148483098a510c22a4957820a231642793e8820b18044868f99198e04143fe8b4100da506c65d808d0d3222047d887710c2d1ff630085351102185a082cf99020a0a74663890d198a1a543008a610c2a4c5430b85b719761b042958cc100e63ec465e84050ffa4aa2082c1050539170e3ea87a510da3322082cf99198e24346628695066e4c5465d86c100e604142c3858b0c1e170c1a492591ef613ec277810328651ff6020841e8b874c5465d8cc50c02170c27d84ef197a32fc06d93128b8733147d18103211a4c445e7817525360f241328cc909be50949584105921a3314300810527ee3322191c041096d04162fe86010c26138c9f093150a3e32f465d8cbf0b6601cc34b946c8197243466180cb241606240c98bcf168204146579409193a0c8c48687fd197601cc3038c9d0b86162c9e645c3825a213c2d78a5f14c23e940a388c5138a255c2e187f70fea4e8c3d593e4995f04146618189179e064c5a0890d065e181c5e28151121a21eca11933f197601cc65754238c0e16749e6525f8232059a082ccc303122f3c662810510ae33240bfc803079a4a72082c90d065e33146618193168206245e78607178a05444869409193a05fc65d80730d2e0414657cf830116271e01e8166820b330c0c98b4103122f3c66294230c0e511c2c587eb26223dec082925882ff330c0c48bcf03262d04a048c9d198a508c0a885af0bf21704657925f0a4e32f42fa860d12e225cc4e489c5138e255c0bf8cc90f5a170c3fb4caf8b82330c0c48bcf281232746579446a813181ca045447998606245e7815103262d042d7812d10d233247d28147118627244e3817e995f330c0c98b4103122f3c662942302a2181c2d785f900d651ec65e85f50c1a25c44e489c710d23324a23817f8c0e513465780d7078605faa3dc52701ae042aa3cc151241b04dc1e381838c0e060a3fec84f14be29842e086b10a661fec3fe858f0b2a16643d787ab08ea11f4332804100f218fc98186f324194b4630392d0a88f327409b83c12622)))) (q (q (ReplayFast.packedGroup 6 0xe1c0b45563872205baa6fc5f7080a537aa4ec051293955863c78440aabf088c136880d109955762af951705c1556e95c922f058e45caaacd33d1165555e2c5943aa6bb002c9ae55558086554e333936aaaa330fca76c18517611dee006801d024d1116a778803177220b43bd94ec8883150c220895512ba1a8c4af88a3136a051c22287d2937f20144164571aa8e20b22b0c0452709110e2fb848328d21d14a4644418a8615c42b08443028e230c451895f137e1102221c4430896257c4d987d2aa9f21446ab554d8bee157a22ec46f08ba167aaa5c6790cee167aaa4c82b2a8f17bc0b5427184e2136aaa2c5f30abd3da61bf8f68aa8713ec7ae55398b5e3782138c27109b1522ea9c8c3a895317dc254948b0abd55060c48c42aa071964a81553f85422d62a8ec12702a605aa9ecd51d2a7e4f6490f553f85860b1c8a9551da30e547494b53d3a7a617e2a9ecbe7030a2d62a9dcbf9030a2da2a9cc185175954960969400aa475494a9155378226049aa9ac5a72a671e3ca98c5f7299d54be4048372aa5b10142ae552b830a2eaaa94c3872661549e3d287a71a5154960c981851879548e5928189175d54863bf8c4a8427025c109551f8a3a185aa8ec2bf2471546e48889d2aa33241c4df551792b62412a8ac5290c2d544e1d29400aa2317bc0b4550fa5b65014a26550d8866146423e48e3882e0494471544f8e4a212a9e9d44f12e14e8e62a93a327a5542e37d84b4aa1317043588474aa0f003404355058b4a5232a81c65710615406269853ea9ff1dac30c54fd8e4e144e28984dc9e77312c0b643b1a9de0e444378803105a197c302815707623cec1ba8bb90d9e06942c7897b279d53ee3928f3a888311043e954f98e461362a7bc59d030553d69e18844a9e7214467a54f18f4a1f42a1cd4ef0722200c437882d0cbe2ee4a1c8848a9df21bc4018391105553b632f879ea9d71b3c31f422184420dd2a74c5a90b5e33a2a73c93311b95396427943a8e5b1acc3fa47298e5a1ca431f54e38cc21082a70c43d0b3d524e05c9492a9bf156ca4584aaa5fb17dc97e948b0ab550362ad940d0f99537649a89bca9b71ea44b089cca9b3408c1698fe6a9af203c42654d58b3211f2a69c43309b15346974945f1051533634a83310fad51d637c9474a9931eac3c154c782a6059aa44c5ed0971509641485ef02cd4e36214933ea63317cc2d184f9080a5222664c0d5004d331e0228422998b108c33084b89987060c071c0dd01c6009a660c869100632fe3d688448d5f1abc31f4cbd8cd24e1265dc94b12e93276219853c979f0e8ca00472b8e5e1cac4cc4b418d9e1c222e1c4030f0a4eca09ec3cb02f9032e0658b410b8604f4a668f99283622046638cbb2876185c03785b709c614a46608cbd0bee1e3ca1245c38b5e16d46618f99198d04f666294c901962d04a668f99198e04f42db943b109e0ccc0c28bcf02a24c6408c94c70b6e50ec0658b41030a2f3c0a89319023223bc7cc8cc70666170c65e929b19921e9442794c90a2e4e3465f848329a2327405b84c9128e25244a5894112da231c4e787d1028e20e43c280fb0b964ecc20184a4a98f32ec03794c6a9a304a42be817d098a0e54a42c94b139e20fa98cd3bd104605a22e1d43b109e3e6466394c901962d0452f8511197632fc03786930852170c98c8452827b53347cc8cc7198a53240658b411982521465d806f0d2606145e781211eba32f409e884f10a250ec30b8cc90b12162c2888803108a423465f870b016e10a4a69413d998a532466094cd290a32ec0658b4100de3e646638693030a2f3c0a881211eba32f42a194ab199217f43d2813d0b16423405b94d100ce144465f84290e22534e22994430995534602c89c7938e021a09ec0cb168201bc7cc8cc70c2650ec2888cbf0852114c49b931712be26ec09e85c2a95721b494d880329553d7620285f71eba1572a42cf99198e532452f85bd197a4a6c309943b0bee332428b884f271a32fc2418121193a02dc26489470d461e3c2af4c9d81962d040c28bcf02a21e94a42908d055a04dc1ca8c9d107e0c9c4e689cf118e252c0a380f50991533e629855ea99b032c5a081931985532e096831b028d532627180cb1682142c2848cc3298a32ea9fdc4c527f620e2a63c693113e170aa12c5290a3a32f465f8405085250942ad54c58b7a184aa61c04502cd53062f584baa97f010404354bd8f720f2c42654bb80d611eaa5cc6b70d5e1082a5bc157071e2024a5b54b380b2021a047c7a529650186030808ea96f20b441585f10cbe1b4c38453018b5e048498054b5a96211eaa59c711107152c62cc87faa95f123431f53e5878e4f92a56c5d5107152ae2c494a9879a211aa53c21f06e952962c0931708a5528e2db8618a94300f4043549f88aa3d367a6855aa93b223c46a53058afa114226ad30509aa125aa24c3272891526e21984daa9334e8ca4bd45f1055525624784b6a92710a426354918082107a4cfc139133d503e97a840f281d523e40f85f0a91b10142ae84a32917250c4ac53018be61e3c98040cb84fe032aa11d423211952262ae86a312e617e2a34c5f7080a51a42ae49af8b6e4a6a4a6c4c50e9625344d74c4f8852313aa43c131004d4c86990847aa90b04a4095908d179d51fe3328420a8f702dc0855471a81a156aa36c48b09b1) (q (ReplayFast.packedGroup 6 0xea41d28beeac2305d405f560f809e5802b06c3a31a7d582e02781c0ac13113434e5607a6ee06f2b02c6cb042d580e029960098d3318c5dd83a118d11d5633a86030c0a1b3c3aa8734ac0319cc0df55ff8dfa2232afec0530cde06faafdc1bf2bf31a74afbc96b11d157d602c80eaabe757c45e18193161d57c60c4818516690b3616682d122a157be2e0808aabdb00dc2049337015957ae01792c6abd3193caea93410ddd567633686492b3a575601a92c6ab83119c9b255a9926622b2aa0c3b92af5537e1c79330a90b1e944288838a5ff4bfc6d084ed1b754c8627f9320a87313a42778d9ea64313cc2828d9aa5ff139c27c8da4a44743ac8b682d124b5486602d95e6a39716ec3cc93b2a33f101427d92a481bf037c97f506388da196c02084229e9f17049904cbb8b4a537a5dcc6570cbe1fca088c1110132009a1dac137076a06022b9c4f30e2215cc41c85750af617e465d84c48ae7273c4e8894b12ee13142b985f894e71c444e287a929092976020865b08da108252dd5411bd922563d295a8869f21bc4018391105a296ca1c86350c4e21bc4018849069e1d643848289072221bc1db83f512ae0d1a222c4452276440c0ec8f3c888b11140e981df1e9d11167bd81d5233d0d3e401886f0c0a296ca1c84011772163c2f8862710921c1c1a7844506d657521a7c70714b650e4009862726d61c1c401886f07224c2452d9439177220ac31a8627069e1edc1db8a5d112a3ff2538c9ab12e9297652d94391772200c1c8886f105618d431387b7076e29bc44a8a5b2872255c539834f07222ee42c4886f06de297492c8a6b10ba474490f83512451296e1a7839110de200c42481a70342069452d8ffd0e4a09f45384a5b851e08941c88bb90f6e21bc4ab82890522577c52d4a7194da255c538834f07222ee43db886f2bbe243434a91ca9e8f449c0ba906294b70e441a781a5034e0dbc0d092191e8e4494ae08a5aa43309dc4864f478022068c0d38019010a3d1a8e5c1a5034e0dbc0d0912b2432488c8e5822706a2296e13b8a5aa86f19843328830a63f111c6d051958e0220b27b5c90d286e4c7c67b4f479ed6078c0eb8f469ed746540ea8f6aabcf00f40454ffdabce57a48e482331ff957a611382292025579e8869125045a3f72af0d5e1229208a481955e1845a089c7f355dda3c640141199116856b044c15a55db82ea1db2aecd5d92bb640041158fe0abb708c4aed55d9a06e453411491e6aba7574c11682332235574e80482271fd55706893835122194f163aa8384888b069436d844504454cae1c88a87900620b252ccb010d262b5a52bc6632b8206d2222c021279d0d3e43788031092096c4378391076e0d3c14f836f12ae295ca1c82770889295e1fa8347051229741508a58888b295c1508a5a869f0a0c5dc886f100621241c893c5044a0a7caea882d0b12255c222932b2ba657841a795dd2bce47b48ef93092bb20edc54394390346462c176925915092a1e5dc886f100621241c893c5044a0a7caea882d0b12255c222932b2ba657841a795dd2bce47b498495d9076e57a492c8a86abd3477c17682612315579e437880310920e4441686cf034a088c0109438869f0d3c1a995e70466096c80155e784b6444aaf2c5110c31578e81e822923d94f16401886f17720a7caea8589278a4964a9dd53b0326062458a55e18d9e08943928708abbf540c35d55dd844a0d548178231045249c4ae99144abb708dc88855d992ae0edcaec8a89151650e2aecc29f2baa255c1508aa5154e50e2aebc27d068d57561c8886f1006212412d836eaba71b3c33195c126d54cae3ce932b27652a1e541885d150d2a16542885d1501574616390f6ab9f1b7c36d83670be157360fd9344ab97572cae6822b0452405aae6d12d04623f72ae5d1cd221a08dc7fe55c98356571e18c9122ab8b5714ae3913105aa4252ae3c2d305a24302ae2d213216e0b7489155c38cc64df2ae0c01100264f3aadfc5b728754fe63d293f8ab7b17d42fc55bb8bea13fc2fc55b98086011c2b555b78c5a1ae2a86c5b92a1956d62db92588bab175426255b392da4fd2ad8c9cf12962712ad7c0e92ad556b6973882cab570abc3c0877f108d4fb6ac6942b25a205441568125026a4fb2ad4c7d1280a20e2ad3c493004d237e2dc88deab4b1b4c24b55a3824a05baad0c96d0fa90346ac680d08b03131c4a5858081a30344985d58d03020ab409a930a819b4f3c425407d819a034c013407782aa054c03e8077004d567e9e18c47908e311c424559d8d3a566e4b588dcab3320049e95597aa2220aaacac15d0559564e2c5859b08f5035621d80d509b55646319879eab1f04bca89d44d2a36544aac6c159026205f2ac5c7a905dd539ea738408ab130e44a8bc15102d13da62af95171ed1561e383882cab0b1a7403a95839156262aac0c4d30a7955fe24184c8aafb2eb44288bb0a91b1bf44165487826a521a4e2c4fb090610a44e253e789f6120c9f3948caaf7035c15655798a3e185a9e3c879278d17162e29466a78f50ec2c4858b278d5376a6e87d485c3546417054038bf6500aabbc5bd0a621862a52c5fb08525292abac44f262e1602a33c5a728ce157aab9c52b0c2d2f3e0978bceaae320b4415865f0f3e55be3198708aadb054cab5c4970be155a60a983aaaacf221430b556582ae) (ReplayFast.packedGroup 6 0x5a8e27d86931eb95a864d993252d0951c62fb85a70d261014a3887d6995f03846574c538b6217dc202878f18a5555eaab8180a953200ca54445589f61152ac8c6232b215a7e06d949b8a36526a4ddc7a510021c449fd41738bfe120c214844f126e50744af8173098d11562fb84050b6a4fd434989b513761a8c98b855d027e1152b4ed67907264f7ab4dc37d07c55a662de85170c2554ce2da81212a655a5e2c38612ad2b0484a34569381b61ccc26f56918e2213a43a7568f8bfa4c944af968d8ba25a02b45c51f0c26161c2c584db0bda05eaaf4c5f72a592fb61cb839b17d9557e11b95e88ae7215c2b9409b8136557aaa1c5a52a853d762d28f5ca8d31694a34567b8b6a59eaae4c6d52b9158be084962eac270e7cb0952ffa6424bfaa1cc4f32871260e32c8982ad1304c40bd42cd85aa0b32a9cc5b52a7151262da944888630fec2184979863625e2b42c8552d090d6e332835aa78b19d49e240df8926037aae6c03f2b9904f609b813c9253181449441af833206bab43c5b70ad54b962dc92e4ad0b20041cd9680ad071c442ea883cad031e9441d55a789be137421d95a68dff152437f4c5398a6156ab3fc4ed08521312b3ec5f109ab027426a493f890624fab3dc7a7064e1f4ab3cc39302d555ee0a8957aaa830544aa056778b5e16a457a5675acea59dc16782d9227959de921929105a64532b3ad26922fe0b2c9484eb79d6e39dc1638ef6acd716ec9d9546387fa1004a3156498b6e4eca8dec40107fe147c06d84da9e830ff41ff862f0c4e16f4298847508ee020c35d4565a37a3d040ee81e3220d0a4614888852cce220c2b294df0dc621bc42796650c6a189c0c48b01160a2a7c3d283a7100220ec4e789ab2cd62bf41fe8401276a12dc57584e30a4e1c4452c874a8acb537c14888852cce220c437884f072259940c48b0115fa2c1454f85b50f4a0e9c400883b13962734351896d2ce62b840b7816b023217bc41787852a9a1f3457a85652c9159ce1fe8401097559c6301965eab331e94acc566f8a4e12dab36d5c5219e0ae4852566986621f52aa3c1fb03690a461c895470521293eadf879e85230a44b348391105a537c00987072ae620acab188b52cca189c9b58189052a293a148c391052259a441686350c4e59ae1478708acd30e44b3280130c72009431396672b7e1e7c0939596accf06240c28a0a85230e440c4816f002618e40128627024e56fc14855e18bde20b28decfad237a07548bb4a5994b22bf2aeed5e12bb95996009839107fa472c012812702dd598e296950aacc306a4aec82352ba50a4614b802500264e1c99882b307fa472c1488a4f953e2c04527833100260094010801b14d658ec1bf81ab222244d48928355068e0ecc8a2565f8802152cb2ec157101217c2a85c3fd0802542ab2dc8030c0a5966200854b2caf05442f85655acaa218442d8b0cacab2b2c4298ad0ac9710041ff94f8aa130ff41ff9508a44b489442b88630c7e593cb2595630c7e215c1fe8013004a593458691cb024d592eb258ad0aca706344fc564b90061814200854b0be206240a88a24ab93090c38452258c7e489455f8859160a2afcae3c8030c0a10042a585f102a24db60c38a30a4a30d7c15952258c7e593c580884f00260094b28936d153e0accb2983e707da494491295c715060a8413b8a6b04fa572452755c788020ffc18587b110962c14388825f2c9549461f683e70026594413b827d04c229ac527830b03562a0c15095c6a44b2a7c00980250042006c912827704fa58ec5358a4f035644741aa912ea44b49448ad82b92449594e01282b3153e593c580965307d259541d98a82acab2a7c150827714d60dfc903831904fa293ab29c0132ca2213c1fa833b1506594c4ab8b04aca70a841fe8013004a0e9490b912723960b5c09390baa6db213c012880907120ebc1fa833b05624db2b28d36b05124e1ab27c85f10ba21445828abf2c9b0eec1a7564b89c22baab24c7bf07fa0ffc343869514b211ec0418a4e93732acc2028aba927713bca1a893b0ea517664388cbe8a3314644dc435b8ace108a1acc35b0bb20d62357c6a90d5d591e0c28b4aac8b2de46ba964389fa35a2b20c189144958fe0ba8c0eac7b2ef476cc18918e138be76c8e211c2608d47174e8d834e06941bb46e18dc218fa152c19b05493a267008e6703aa3a22704c7ed111937ee6fd8e571ce607746fc4dfb9d1a37ec0eb8e089d1b07540f18e8cac7706941118635004d3b7e0c38bd89d4339ac711c5930b2a165c2c28edf1c45385e7508e17045638ba750c229046e3a82b1cce131cb608c473b56319d5208a471b56238cba080c01f81b483ef07dcb114ed9ac6208dc1198ed8ac6f22ac46d56358d7a58ce3158708ac63399c11c8e769dbf08dc76f562f84121dc414e562d8ece0a723b2c67b0eca0e12b15d3670fc957fe41595ff105d58a660384051801589e593839916dd586630286072c32589cb09960dac1a303ab13d6190c0a181c5f18d132c4b0e9c67e56238cf601740e756218d92085ab0fc8531bb1587636386eea5db1304976561b807a0222b0cc6072c322f861d0839f07362f82b0cc6050c0e5864682839917d958663028607072e0e745ff5615a6a602aa634c6050c0e31a430286072c2a2ef4b0bc3a718ed5856302860707322f261cd8bc8ac27))) (q (ReplayFast.packedGroup 6 0x2e9c5c496f5166d2cae24c958f0c2e16d4a8f876b106220b43c285ef100620240b4952b02321e945958337030a54c459955df910a12641c887bf05360a3cab8c16b0bde55c2599cb672bbe2e12595c12b166606142a185ff165e2cc459584830852052c40096a5112d54aeb80952b2dea06145c65701830a2ceab7ac40500e63e82af8c69900e63ec2aefc6992ac5563ea1b841c823f20041d3968113962734351811eaac71e9440083a728a153b670395dea7e70edcaeb4c658c4618ac35d497180864e1a02ac28300aa0cdc13e95f080ab25c414181c907a25c1413e827729be1e942da96470dd24fcc02a8c6516d14fce3d288332e420e9c632c50318ca1a54a184971850625c419381712e0653b24b8c283039205c40c29551076e2d643d396f4890b11c436040558f4a04ac2ff814b10025a040c289cb139a27445d28a0514121a8cb52896d11a6150c241848512e205dc4b0878d0f0e015422a87d50d124fca9c4c04319910726ada81c88513044c15941c9a9be0a243c283912a4e0a243c294ef072205bc09281230506563c0e483f3067220ac9c49700839309dc1c8816f05060ccc0929647199207241f5825722864774113924883930f44b828737072212640b78123024a0a44ab782b30506558c18581c927dd5b6e3dd87b525cd549ea938830aca318a431b8708aac706145035405900e088a144d5b505114f3607380689a53055411149b788ce26dc2104289aa520a2267fc38702d50a26b2683d12e0a0a0c67f828906720c54a024289aac60a0c67f8391024a0f440b8970506660a2493683eb279a494a144c333116a1e741449651242a492415f9142851320841f5830b066634a4374964705125012694c17104aa5b6a67fc171066633fc694953aae5316d40958146ae4f10dc37f556f8c4a55bab92c6df0be15c8e36a8222aa4f5adc41744ab857e4502253c4a70b9212aaa02d40502e24f36a9d83a72aa134a6a938d2910025a044e6896d0b6a1f42694c171279a34a267fccff074e0e8c6944cff9ab60ea467f572196d20e9c5d8540582e254ecaa895f110021a54b4094050f9d563e0b8953d2a76563caa85709ae1e5c22b8fc86f150d5c762c4858b061d5c6ea0293f4ae3319a49664919923206bab8bc157101e0dd2b8ac4d10be15c4e0218126ae23016404254718f4e51c2b87c141028a3c9a099c30b062204cc159430986120c1c2cf570d8f72212ab85c5850be15b6eb6d953aae13433409f8f7c96670614599570789ce56f2664c66326d5033e0678cc8ae0b0a140505703876e54f2b80c8052df95bfe3339386adfb0acc9ec56fb887613829e6c3a3025e500448493cd2aa15be606d84dcadef0ccca9956f5aa662e92b79c0e7004d5bc63d29532addf06ac8a9559982421e3caa649718fa20504aa6442b874e4fe2050c42b27ba2b0c6c78ac70bea16b40508d6b09f217e44b889092b32343c096819316f62f14b7881192632362409293ef01a20e3cb7756f1a85610aab77c395280234ea050c42b27ba363c5638ac302a2181c3df96ef1a1e1e9c193942b03262dec5e283452a66362447186e727de4b94b3c838f01964b3469d84250542404490a9123014208a48e356ef88564f746c79599826e17d40c983c125a242345bd8d3b01b25664b76c4e71b0156662d68395079656646cb56eb825a544aa38c7a51a594b6606c908c993b11ec64e8478885710ac6c792cb8312302a2b0c6610ac1296e3d392d89303137427084330a81157627c8b8888570e44215855d146628d461d81931646296c1db8c430f4a0ccca9989811869296e2ae8be9025a537c5fd951314b653bc1a78785072a4b6c96594008abb5bb42ff842b07220edca6f812b052251c40c48a5b15f6355c3d2814b074e200441d89cb13a2234c0bb80b70aba5a946ef898191c64fbc069c13900f2034a2aec4810906526c6ea448780f211f2216c5b9130110aeb758c3b03260a0c591411f8aba047c08d96a512c2156c2428487085a10ac3c6878728295baeb7596eda9be06240958d571a4e544c5e78ded12124f36a7789b327995bae1db94df0666296ca3887a50b6a06246d68d57074e200441d89cd12da1f5434c8295192151c60c4948a9a0b1e3ca384bed8d261a54597439d873a0e646824be197c22fb45ff5431a8621f52b74c2b306251b9e0918125004d1b9637386e512cd5b9e2da83350fa95b961e493c8a81b16c42fb84050f1e5032b71c86d278126ee241842913755b86309858709bd5b7e5b896dd830a3002b6dd24323b20d4c9075079a11241ac1139078adb305540b556d796ea5b560c28c04ada70ffc2a5859e8143055405096b702ce5b462f885490ef555b600e854f2ad95b3e605818516f55b36374874ead972fbc0c28b60ad93303cb63c18516fd5b161c286572c655b0e130825d1099034e06981c92d655b0682d82c720355afe12b825506215af6ae1937d0927199c41440a382aa124c05156bb8bde20640b456b98b1e1534159830ead6f17bc40c816aa1c343842508fd0ad6b49b4868855924ad5ace21b806897db0e645f656b188fa11dcb57c65b27095ab6401872510d62112b55d6ab0316065c61956ab963e063c5d253cb8b4e4f2ab54c50309fe13a45ce56a79396244c1ae56a58a8617dc4b24f538f4a3d4a7a6cf4d089d1f3e3e785750fad) (q (ReplayFast.packedGroup 6 0x32c9b881ab1fbe44f4118910ea49b4c54bba40a1830e200cbab924d2ef20de4050886b26125df2bbcd77f0f7e0d2440197792f0349241c980cb2d7a450c0c481ab18e15dfe19b832718b95de64359778a49b5d5c0c3924caefb061c0c4977b80aa35d2050c0a11aee537c69d837f01965dcebb985272ed5493692697798312363abbbd34526e204942b75757830e18243fe886d2ae65d5a9fbc51f27ed4bae703973525d620a2bbac52b02d617b46625773acf225441c987070bda20bcbb8c4bb06b701141ad576f923a23a20d9c32d036551463d29450aedb010c9a254698f4a51a4b42576bacf21c1ca44576984ce5d0a1cec3a1073929c6538875083671e3c3d281b32d095d9e94d85892dc55ace0e396b2aecb1a543a85763834e06941b7576180865bfabafc3932db15d76131884c8c97036c393864aaeb7196c35d5759885213942285413828e504ca1a575780aa35dabaac5b5064e1e9ca6e57538daa0d9a191c5ed06464c0aba8c5ed02d5171e9b884ba890f171c24345c389f6170a662ccc5096d5d3e29588eeae9b4d54377574b8c4e009aba4c48b0a2a12e22adc4050ab64e36272938cae8f4ea4ba154a1a6ba5282450c40f0b72171c03c84768f9f22843e752638d82498ab4bd6971b421a6464256978d2a1a4c63c546d8a225a5ca3657458a22184aaf8c8e32be21b9ab9cc2070d8126d627d89b4ac4b1a4c1ae43a987525892a34d4691399156eb82855aae5b10142ad5721863a2d524dac5f7080a1a4c4da455b8b4e17dc2ad56f18f765112b6fc7b910065b5e1e48846ad970d341bd82a1055e481c4119214ad63198420e49b58b6226d2a46c39329195686219851b2d6154ceb42952d92365a6aa7dd4df1a71439691490e5058a457aa49c40524ad51a64b693ca929b220428e94a286bb1e940a583a71002558cb4089cb139a244c4b687cd059e0af41ae405580aa02ec4a653e1913222ca9d0c38f25e13416440951e958b09fc3604ac18b7a145c30c49b58ab625643519317136a4f824d7d45b089d1f5e27e848329251d2e47c89248e271a4ca244691878a53ea346c5b72779171e1ff93a08b8717dc349952d28d21a8c2bd89b527e902eea6f81870175151ea2f95a081770ccc05d411f8cc2195c23a40bb817605c42a38d3f023e5b2a2a3c0bb02e21e94a998d370b6e5b2c3d293150ffa34c43098d3b0a3e4fd469a89b3283a271205dc333017621b408f89af0a8e06145308b771a0a2dc22a3c80310da05c40c296cf28a6547c30b8b770b122dd427188450e165c8208fc80310da16d498a97392af250ecadf86170b12138c422870b023e151c2e197211a0a35922e1cd671afa1a4c241874a8a8f1b8c374882d0726032a08fcd892e42360205dc0bb023d1296103834a823f16d40b881852d921e9440083a72ac654ccb408b77139e16dc47789ab28a6138cb6786930d2a5b7c59696992dae1c44b668275019502f645888a681774c543fe80bb017a047c6b396f11add047e2da86932ac62ccc6c640bda62a1ff405d85b5017a35bcab1869504fe31aa05ec8ef0a3e138c2db93150ffa02ec2da86932ac6361421480bd13525cb43a940bd92da516c3eb85c3089d02ee0a5812b0b6a17fc5608ac51ad6365c08f87a510020e9cab18d892d021a4434685b711de272c4e689cf13a2138c28f894112da516c4a588d31b021f440bb848308521e143c480bb017a131449a93b30e26171c2a384030c3e1294228802b11355d0e3dc83c91099513e3dc83c9289d24f643b944e823f10142fb8543029604ac2da85ff0f4a047a464c93d11915d0643b951eae7f1ee44225727933e1ee4b93573d8a3e23bab9dc04529c55ce643b93fcae6f1e9c19087d0ae6b195c35c573389065a92b98c2a5009e2362b97c8ab00e95c063ce8703105d2536a6f80552e0225340958055030e2af455f8d0d179e544c48481851b2626cc5bc92db28921e14b9788032d5a21aca3a8828929b01544a69700adeb146c987548d900621aca46494d830e2532a30d68528c2274a926c3c92539253602a8333129a1264b9888030f720f24b56884d01421c2c399872f1afe13a4b908d87249a09fcb7a524d8f7e0d2c638924b0d2a14dc92692e50d755cc62da80551b26558c0c28b79050e5cbe050869504fe31c2ad0c82d10561e54973494d929a0154b80494d80aa0cccb81839510061ee442687330e164a742da8399014235fc24184e9030a2de413f8c710d2a5cb43a5c74b129a26a42bd95a0ae5b1ba4b95c27901955c8624185b52a661e3c090857b2a9a1314b82c94b12b150be3e7942f0e955c0eb818d390742356ab81c399074e364ab80c1871a715bd60c28b78abe3267cb9355dfa48e0b5c8a051bba2ea49840e991baaa63189c31786b8a99f01c427e86991eb94fce06d85369657169ca6741c986220c2c3da82b280ab072402a8b2b09321efcaef839124b222142de958f2a620c5413e9529011a4fcc0c287bf0e6e1b042da8bed255257c4b7a9563080a2d8aaf8d7012be22e32a98c73724b216f444287bf04fa02343609531030a2fb2b7acb8516ce1a4cab14cbd808e32f2aefcb2b0e6e12643df828f072255c64429570aa6349940a28fb0a7ff4ffc20f414182820514b51552b8f4a5bda599c3331a092cae24c839124b222142de958f04fa577c0468b2b030a) (ReplayFast.packedGroup 6 0x1314adf87111116325a201c94f1672064463a97dd192606145e393c719364d3c63087a9025a17f44a4945b118e295463f85b300de10a4278896108a2150c2018c8f2d0e0464a654a55929e2ce40c88c752fba324c529c5bd24b1253ebee8c93292631d40c38bc7262a5a2c63f8c8d2fca321cbf38c972e0a50ec529884f129d294e2728483085227142638c9b016e0f34156494fafba324ca498c75262a061c5e3815114aa294c0b3811902d60de4bf28c8718fe251c4a786a3124e260c647812501a20cac1ca83e2ae0b524c63a8187178e0544bee8c9302ce046498a8c7f2d163234bf28c8709ca120c214858b0b6e423464780b713065c1426357e7afba1ff464957e5afba324ca498c75030e2f1cbf1d2f32fc3162cbefc0d72119524e1c897dd1926524cbecc52b249a05ac0b785ed008a12daa49d7dd192628fc64b931518fe321cbef97d918c20d1c18d9259110a16dc64793ff29255f66bee8c93262a31fc51f8c97269e2f1c27d97dd192649644428fa1076e16dc6468c9b191e5f64090895513055f7ebee8c93262a31fc2d9884f2af256fc6468c8f08524e44221524dae9e4932beec193167206245e381952a8231d2bedc7a9025e052c1bf880105424e5abecd325283a1c442648175284d5f5e07494789f435a6468286c1192e31fcabc95bf0c2e50ec0468b39191e14442c5806f190e10147d097d5ad62107c20e80450cca50927d0cfa11f361cfc0c28f9f178e134c846525f8d46497abe9c2572b955f461f28344af9f1d9c360567d900659f442257cd85e60eaabe5c191030e2c42be4c0cb032206545a557c7af7e32742a0553faa7e2da2be2d7c52f8e429c1609132af8f0b5c15f90c2af8b454c86f82c5243d5f0e7c8844b24f95f0621a847aaf7f17042df8540af7b00ec46b892d035e1ba4204577d892213826f7d77d2f7a21644318deeaf7b37ac42d8df0af775ee46cb88531b1d5ee642a885f10c237b2bbed77d1b21557e250955eac6f58dc0d757b7a6e24e1c32e847aab5356a4204574b83425d2c9c357b5807e06dabd9c77d055d497e92f8982af63013401580ef00e953de32382a5248f102449688e0a42759f4a7b44ab895644c490e82cb242512ae25591510572491a255c2b70955596630396588993507499284c8af5f16d419a87d0af5b16fc30c49b181160d2c1a087b10fde26c2a70c053037d425e84b82c922810ab60a882ac8d031a04a7057ab900621b441557a987a20cb496757a78f520bc2bd2c809071e20b2bd1c1512cf15e864018828a95b43dc93682d1230d33fe0a88cfe8993132c264857b29595a2e06c968aaf3f203c42240a787f22384473892d112622ac20480a700e95e76007800d06c20914111863305655e6e015864309425e662258408848f091c66450cf81da5bcc6b485091b1d431686290cf05b2425abcbc3bd069d5e566c688571b115d1e3838393105d4f0e9e19746abd3218c6f355d79a7e1c4469d44198f3616ec20c4be1abae0d121cec39d17c113562f684d4aa8b168caa249838b4a57a23adc75b13055a260ac9688a81725eca0553e788524f9a79dd3271e7511062d98440af2713dc3a8444389de110a4c6c87b13195e46ad193eea93f1694a4f4f2589ca3c92bc7c08d00cd5e3635387f2af171e6497a54b18b0e52c2bc4cb7d10c62ecabc3d78710b6218c5da578796fe215c5bd57858e621382a6bc3c529ad176639285d8af07153c09357818cba4b32bbfc6a70ff55a0eaaa9389105d509e41f857b2d0521c643887ad284e1fcc3598340aefb366442b8d94a99b10e426d52f9a5f2099c2874e8da99a3a346b554cd8a0a5332bbdc5bb27795de62cd8310aeeb1c1c129497b8a9625eaa7cc39329f15dce27a8d64ade75bcc5b8850b1ad55dc625d84bd091614fabb5d121230208c47f857578c4e18e43cf56f38a0e14145bd56ed8a9a1e7a28ac0db0a2a59a624584dc989b142c27a8d208d6b1ad423a45138916144a2b5c6031899106e20d856aa9fb122ca7e40e181c25bcab12d45d02d955862cc80688a1f122c28794d2aa330f1462354f989161c1c41688310972143ca7c45258bd612e429294f98bde17acbb8816c8a431484a7c4e8d8a0a3a328dbcfa322d607548db54cd89e63592a53c5ed02cd512e34c9668a843011423b540f89fe5bb27d3c9451f4d057e0af94a7004d0c9634a8324a80f200c435930888ab5b94683414182821152050c27f0141432eb728d089db3598c5634e8d89da36024dec661270914b6435880328950d760ab8e8c814302840c383330f7e0d2c39b852d0c124c5402a8ed910da0d7429592f329be23bc2d089bd18ee318cb128c6a937b1cdc3df86c10d2a0ccc3df834b0bfe04ac4de95631b1a35bc0908073219650847bd49bd9a7e34c469b87a5024255821aec3331ac65a5c6368d7b0b6201cc09587a506ba1f5469989bd285a11fc08c81469db31efc36095732d2e4992296c1870a5a537ca0386951db1501e0c48d391b2616d41ae452d830e0ccc3df834b0e6e200cbbe977329be032c0c48c711a7206ac2da869506fe5e042968d8702421e3c1719519299914b629686c10a4e503a296d2412276208cbbb40a1830e0ccc3df834b0142062429687fd262a31cc6cb8d6b0b6a1a64a6f95631a7514b60c38d8f18e25dec29686fb280e5daca6f84bd0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x52d2692c85f0141317e62f89829a4304f42f794bc9a37217c02a4d17a90e167a265c42909e2132a687c54928521e648e588291a03011446694e298bf2554a0e938c97d3213cadf4b5b8fe61fdc35783408f83552c35e472b8e5633020b9c1730f82349a0b9c1731a1e2fa40b98d0f16b634b4a93886d2ae6346a5adcb5b29be34025adcf991a561e940b98d0f10aa16d4b4289cd032225b45ad93151a2e512c13f8c5e9a3706445ad4be9830e2fa23e0c173032a343a36cc6d9092d05ce9ee8be902e606246934173b0022d6c9ee8be90c12222498a8d2b1a2e16d444295732b7e55e430b8d1b1a4a0a5469084e30bee0154202854318be1a6403981730f82527ac00d3dd030a2fa2a39c5c128e54c6e1f591ec820b17b429381049147101427c898312b2257498b88a326361142bffc5c108f95ff6ba884baaff72cdc59d885110ae100c7cc8b34aff3069c0d1830aafef21444298c90af33191cbcc57f581f602aabf9d37726b64cbc30e821488c3164c2c3859b0b1a552c10484610d795fc610386bcafdf5fbc88081dd236d5fbe0d481e3236d57de0df95f70d355fb642a87a5107d4b1601892c4afd70f34074884d0bd617bc270859b03052cae3c7833316553c3e36f86d51e1e088abf4c88507e94d9e9b38216afcf1a4c3e757dd8a9a0acabedc5f716555ee6512805515655d1e58b805516e5270e11b89c3163d4cde99b80b2ae43112caf6571582a228945109302ae0b362c2028d6cad575c845be40998132054407556a7894257b2b46c7a5279505e60bc9714acfb2204a8a567b8cee552c23484230b761b02aefd5df25ae49fc39c9280abbf4a0c9458747251d53b62dd97e6a77749248a981d32365458608c9588a18b077c0ec90fe989719d43679224979f46a40e991489757200ca76496fa18a25bcaef4ba985b2448a5d3c2c309552e6e5cd82bd05a644925cdd135058e481a5c8c1fd26c10eb60898c4b075a0aca5c2c4fd080a527a5bbc02f2c164eec963489183f222425b3c24b2b992d5e01e820502065c425a4c36105652c7e32782372ba9222e445916d0c9a4582445c6550c9e4a9241cc57b10710e8ea6f83a28a4b222ca8a43a3874614945c88b77269e2224bee8b1e8a4b0e8c5d4852517222ddc1db8bab10a20a145d3452596922c7c0c4852496930e8c5c8934f16ed0e8e5b38b9b163e5f741d18bab16ae2e445bb888910f250ec30b8ba914c216245e78b8512120e449a697ab13661d8c3c28ba70d2659ea1d1cb5707460c6c5c88b772fb609dc5a4566985425a9ca265563a8ea1d649a64b9b97224f745bb4b91ae0a2e6c0c38b1e8a4b2ea4292805517211ace35987f2aa5b138c30b54ab8a2259a25cdcb9b2a5a2e125cdcf99175252ac5d3885f02a2297c2de96991722184c5cd84e325362eacab18711139e26acb669679169154b62928f99175250245ab94ab174e217c19087a727ea26cc99295631756549e0a88601253621b42c185890b1659f484654238852120ca1154ab9f322ea4a0d8b850b620544a048b570f4e180429294531a0a22045c885830b12162c5cd84e525a242342fd842909060e5405b967d025a131c5d58949129621544b089cf2d192e9609b92d08a4b52ac5d5952d17521e942928ba72a4e2ddc42c8335032a2e9452f8b8527ea26cc9929563ad0a558aa96d4ab175614945d3952716ee5d1c5a48f992f720e3c5b3952d16ae5024b55552d8736216418b952d28995ee67cc95272f715f9e41587f50fee19dca2f5527aa4e558ea6f8b66aa4f549c2928ba729562eac40093dd163e06245d2888914be22145d48b850b6a185c42896810d26138c28889cd2ac62e6ca2d97e5828a50d2a93d4ab175654a45b383a5074e2c7c9a78b568a4b14941c88b772a4e2204b8255278a4a0e44a8a8ba5032a2dda292c6fb2a4e1bec0b585250bda20b43b984b8ae8f1c1c1c9816f02d617b42f78151097612e4ba38b1f06b6148cbeec18917495ee6bdc8b76af771c1c1c98570af734e3cb5554aba95659345bb54ab830e2c7ca559705832a2e92b21d3cf26990e36404838d105958de32b87f4ac5b04dc0be5395a72a0852425c7ad10951b862a5854d0bca179c37055d98cb6108aae9c49b08921022a49c2250e11487639e84c10a1943063b8845d0d8142e62c5830100c942566c08dd510b6376a7d0c62b0d7937be6f797b92f7621744288d929123092c9be40659122073c032859e991f1d9c1c24c8d849e58b2643d64316f131fe6b484f11afd082e3ef820b05fe0d1a16dc2db18fe321c16c82bf21810b6e64682db22a20b2489242db85820b6c8984c8da12a426416190a4990f31fc85c82c721b931fe16e82d7058a4872633c015001a0212630d5d92ba608e41178fda978f1cf4b0e446f8fe211bc3604a55806258dc03a4979812e1f9406188bf11e5253e2de86189143149c47188df081e525409188a10dcd100e4a78403191a5f747d08c92929f253c59c819118ea5f744428c929187222ca8f44038806295463f4403929e2ce40c88c752fba324c0c28bc7278e326c9a78c610f5204b42fe85b300de10a4201895f12c2230c4e68c6712f2323a633c94f1672064463a8185178e4d3c63097dd19264f1c64d8cff2b7e319c427944c8807253c59c84f10852100c0c88c752fba324c0c28bc7278e326c2a185cf191e) (q (ReplayFast.packedGroup 6 0xe4414a8f6b19c5338619f884f082a56fc21485251e9a2d4467793fd2ae633e467886932d2910560c2833f109e56fc03784290bf614942d887bf1e9a4e9c4a4945b282e114c228890d0f861a4c9e48ce11eba10542a180cb12c24d3c096817299c30cfc42795bf0a4a3d34670840519de215414b80caa7930cfc42795bf087e14943df8bd727061014a8a8bd2a74f10a42928f4d274e2f7c42a885101960a145ed53a7909e0cfca1d858b0a4a1efc7a692d1211a02dc263848319c20ee49d34ce18a4a3d3419f884f2a2a338442a828501954e9ea4e80ca8ba714943df8f4d067e174c42a84150ffa2d42678c5251e9a4f22292ccf1067e213c7a685250ba633dc9fe98108a4b032c9ee852494cb04dc3d893e48a4b33c419f884f17ba1494adf8cec8a4b149467b981b1e9a33ec42c87d78506032a292ca65169e062c5328b4f067e213c065943b0c22230c30b85a10a4a335467284e319be01bc21487d7080a4e9a532ca65067d53664af89552e594ebeadc9552a7072f6c5ee869317a13d3619f884f28761624a5e976699e72f6ca0d8bd099e3231419f4681a7061a02674c5a5080a13942148f4c8f8311743e04b8580de2e12533d4d920910cfeb2394e9019633cc67a885919e229ac5339813067e213c67487f5131a20149d74ce999e653a406598132c8e33d46748785030e2f649c7838f196a60bc0948137194e1ea4971897d1202242ac17d4e90196591cbe481872fbe2f62c16c90925c5591ec0c94e987220cfc42783f5050a591c67983b9302a215ca745647867e213c1fa83b90506591c5ec582b81265fd2679d829032a60ac427982d19e61eb4a5449af92921f144d7582db0565e5c065885f28aa33c2c15cbd9030e60a6b2680cab04f200c42796d78f725b5abccc0312f3160960c28bd8b02f43147a554c78a4e12e2792c4051e4923262f4816a87770eac21294c6867f0cfcc0b88c912ae0f241dd8340b04700f4093581d808a107ac0bc84f302e4fa44645817b02e0cfcc0e83410196061ca048bd8b043059c1ad84bcb03b6064c0bd81727ba6054c0b93dd10ae0a14a745499a3961e64a1b9498b02f603c9ee8bd8b01f06141418b4a9193232419f834699c7243466e807319c55dde5e88bd50d325292a79c18507454f26670885119b94e7666b885119a53d76677885119d5338e27193911eb923269e4934f076e4e74464860930392e162fb8b8491934f241c8939127924d3c1db939d119253cc6719816ae53570c9bf883099c70a6cb2348c9a73a16d4bbb93c9269e0edc19f890d062a213c30b8ce309c61e3cc1085ff0256603c66b869900e611044649728b01f04ac2ff8315109e21443d28441301e06145a158218b6a2f7c5e887a50d3201ccc0fc89f0fa5338e427861709c656fc2da833f121a0c546778ccf17ae214434c8073025633aca098d0519c560760c49816aeef4e749e483b7269e213c530981729e60a6cb2388532eee2d42c0bcbdf10a62f629e4c33f06954e7619f834b109e4f24679818927394f26c0b8ce52af24f22c0bc3b719f64f2451f98170e2233dac0dc185169d605eabb95bf2ae6335467693a319bd3c6e78d8146b01f4ff46695777830a2f7a9e4cb4f030a4e769a78bdc9dbf4dfcbbb4a65909e4ff219fcedf067e299419c833d01964e749e4980f10aa2e945ef580f974a2f72a4ec5d308294e765328339030e032a534c397273929965f088c5067d174e42f885919f5105667b885519f10cfe20a8edf109e200c42387b912ae0cfc1a24415867e032c76f831530260cf40ca80cb302607444278a6914ca33d46538ce90bfa21643d4839f025a33c420a980f196a0dec97182a11002242c4879397120211fc2e9814d029e25f416f94cb126a194c017949d2bd5603e42780cb030e2f640ae8809071e4f441b987931e750cfe76f833f069e0a5ca79d4f319f633cc42b8cf6a9e7603c42e94f2b01f33c44298cf8a9d333c40c48bdaa747048462f4edfb01e3e64c07833f0196606476f980f067e032cc0c8859302d10562d994e919a2472c3cc841527c64e8a674c119024250a467453a394ce29ac2d085b329d233443cc93a2b03306540655817850233c2c0ac18917bd604ec098cfb10c233d2c09c85510b633cac08c191169d603e13e80cb301e2154c08818717b960461e38344b01f0f441a283c7079260360c38bde9dbf33d41e68edea63f127498f580b80a64cbc47ec0bf033f22fc4734007833a086c47888fd12fe001c0cf5809ae8632fc1a158078d9e1d6438455f78cde076c02995f6b00b19b434e898530074ddc15248c18e7a19cc26080c30e2e2474460537b83ba4deaafcc01705654dee337844b00621934a7b82a50dd257e201cc03926f56006027866f03ba0702afdc1d70cde014cafd53f183e64fc2375c92f0dd5551e3008605111952f6132934c82cb1d9c0b254b58cde57daa4fc2050695512e01f9546a8030a2499381669a5b0104a714d2b80561274bcc4c8d87da081c646478183f21fd21b2c3650f020aca68fcd2b17323e646e74b999a3e309c1e8818f031637245cc87fd1a4a37321c6c6fd0719347e6968151066a1efc1e897a319c20e0476a80d70ada55ec68f8345211a353c1ca812d02620a84a0083ab2022242c0b38901122604641ac822905bd34b60c88b989a5706546e44d278b82) (ReplayFast.packedGroup 6 0x588c9dd4a7394e62d361fe91ca968f1f142274a738b76526233ec19b0ce619f2537c1ab224529b618d8f688adb596440f9672882b1ea4536429584320a542b687d7082929b662d944c8faf0cfc2c0d44d139a4f5c1d287a916851056a6f8219082a32d22b6c2191daa329c20ad54130310a5667a938f0722606210cc33f052a1f5c10c87fd082a3e645ea8bd10ada33dc67c8a6d14de2f14bf18cdd066604b4629951319d632dc1c797908adb5f8c7cc8bd517a21054b4587fd168e2214065856d0b020e7c67d456d864215b419f93f513662424abd839514e62d0c65c4b47afc250ea539c5b1067e4fd434989b328a2507499288010baa32ca2c0c33f19f633dc6728a7319bd1326349945084330a543eb8581082a2214065886d11023e6419f821903222d3c5a88b4d073e327c385871128da2d1a10ccf99110a105443688810c12032c18f833f0b6606445a78b51169a2d141cf869309f6514410c880109922cfa2c0c2950fae16049ee80ca8b033e6419f8191169e50ec09687a70b6a1054adf86170b160e8c8468543016e16045a6869317a614445a385fb08525d525e9d43b0b16423430b8a6101d214ea2c0d5bf0746150c30b84e3082a3414a8a8b47168a17ec21484830b012f463d487a719f51f5e14a87d717a2032c5e9819116792f4e7cc8cab082a0cfc3fe968b1952328c5e98cad17ab21b4ab9952697a70cd427786930b623d4a5e8c2950fae22147cc93c7195a17f465587a5195656fc652841514c20cfc3c7812106662f84220953521a204ec650815126ba3e0cab989c691871ccc66045258f3220aa14ac5251f321f5c304833f052a2f2c65580a1110a55cc02a8ca0852b14944618bd10ffa105421f8f99030e032c44295792b7e185cab98ce519da0a542718cdf08523dacb4a4bd18ffa3e6420a8609067e028444295792b7e55cc6678693025e17fc19f8bd319b2336c2148bd097a70cfc02a48c38ffa3e6420a833f17ba2f6c3d388c3019622145e948c39f322f743d387fd17b6105419f88c317be21b45e9d5bf2ae62f5c0a08bd2918704b419f87a706424fd44d99325283a16c41cf8c9f0baa5a3c3858bd5084e4fda292c7d71f321054304833f2f96032c442943b2b7e185c2d088c3169e2c442928b3d199a0e8c3d383270bfe04ac28886930a8653742148b46918722147cc861709c650ec2d095bf082a10fc037818517ba2f5c5e587a70a8604b466a88c32eee09f44864cd58a862f74271843f067e2f6c9c18141294a2f4c2888bd494a7200c97547d78fae502452980cb2dca6032529d6e5067e22149a7888917be105466b8a5304fa3dac48686c1050601cc0468fb08bab10a427787110baa5212658c0e929f91f5e3eb8f9919aa06140c380cb110a0e44ab98cb1169d1f5e7cc8cd50c1206140c387d70a49333e19f8cce99af3e640b8873711021ff40c28ccc99ab17f4a0484151f3216cc5ee8cd50b6e2f5c2a194df179a200466b873711021ff46829515199a2f545e9806f090617dc202975919c224dc08c85db0292059a670d4cf0502243266bd40919aa16dca6f8bcd10022f5c7cc8bdd082a10fc5ed93830f4a10542d9833f06661e3ca06889517a61c2c388946d17a93356a048f9917ba1e9420a833f24b2514c0658bdb066a4fd44d993252d0a537c5e6415f86ba057a667ccf700aa3372666c60916221494a8a8b4c99631e94adf84150bfa182419f812b030a01540b7811919620e8cab98cda99631e3c1998440993f1e9419a971b2fd9316ea8d8b4297a3150cbaa4b43825a0a849b449e582421e3c2204569a64a507438884f7284d149619f8b4500aa2d3a217d685139a25b4196968c882b10bc20a8cd30a4a032c0c887fd168510562178525019615a4217841519961494065833f25e655ccba7858b0b7e333c66a83351a4a2f44b458ccd10da335c38889e513cf27344b6968c93cb5fb4b42839518b632c22e9c3cd2af510562178525019610542b4c191168513260748568882b10bc7cc8cd50932182419f805517a2549c66b842f067e15b476a8414885f174c52f85bd0a4a032c30493152d32184c2718f992536064410c42f184ce09941564219867e2d145a38b4f16a201543d287111622086499284c9107e02dc1ca82ac84332d443d280cb066a0cfc4d989a52dce5ebc10c880129be2cfa10cc68f0d122d44388833f2eca2c443d2848313ce2794a4293fb139a273c2be842f27ae252cabf80b7211a0ab409b8395167a0bc4177877904321b9447081be84331c4424194e111c2239c4b388bf04321b322e9c5252836032c98a8191169914965298609067e222466a85d3168614945e8805519962214ab945259112335419f85248ba7222466a833f030a2f44292d3c7269e33fc66b8415993e5bac658433f909e0cfc29284150ba6215442880cb19c2184451f8b4307224e3c0c28cf299c30cfc20a85251e9a213c530939c8ba70cfc20a8f4d109e298466b4415867e213cadf84150a4a3d3430b85d319de339c28f85110a3a2d446788cf900de0484b5145d3882a0cfc427852510aa21440658ce30ba6547c5a38391271e06145ea45d38a4a2154065885119c62d341c8938f030a2f6a20ac415067e213ca9644158a4a10542e980cb19c2214467182851699338e427833f0c2e56fc21f85250f7e3d349fe95731eba))) (q (ReplayFast.packedGroup 6 0x3356042847680af276c2fa89f906fa015cb2a941b157d276e4ed8abf0bea333e0c989f893b7276c2be8a450bea27e4036837d15960cdc00d8013010a234c317862719b206c456386bb06921a547bd49db8bea27e42be8a4506fa2b2c1fe862f0c4e015ca0d9453155e1afc66788810b6e1a644dc92a891a717d44fc8185144917d62be837d0bea2afc469886d148a2b2c1fe80130c5e189c00d95772ae656fc55786bf011626e434c80731f35234e20a837d159617d455f8ad10afa291400986350c5e189c00d87fd158e3d0435d87350d2a1c44557808b00e63eb22fac37d1596105466e965513b6234c2fa8cd493b713cc27389da8beb17d455981510ad933565658ad10f4a2004b2a85ad27a60e9466a4cdd86fa596c5658cdd158e1824b2788d299bb5154b204cd59daa29ea469c0a1144915f62be88d293b73b6455948d385022b1a2bec57d13f20df456584150c6a18e431e862f0c4e1cdc4698a250142213c91288511e822b44557943b2b7e1624ab98abb269a335455948d386fa2b2c66e8a7b064e04b43d388d30e6e16d42be89f9082a17ec4ed9531155e10a406b8cdf19c253741a28ec899c318d431c863d0c5e189c42795572449337e1ca83cd15a22004428945093b7596c4ed4cdd8afa27e41be8acb1daa289466e8ad110a2028266eca250c6a18e431e862f0c4e0284b72922499735a1caaa964893b710541be87371e822afc27986351596593c3178ad10e6a22344008711290a4adc4e8852712ee56f455948d38e6e15f44fc837d159610541fe83ff0d0e1a4c5578f4101062afcb27847b09e616e49808aba8afb32e42b9c0570c0a10042a588030be2004c00d857280af336c563841506fa2b2c56888510e222004a4289cf129626ac1fb8aaf13a2234c27b89db0afa015c0a583a7017205da02bc41506fa2b2c56888510e222004a4289cf13560fdc5578a252cb2502452f8a7b00ae2aca4edd33f14be2aca1fbc6932f25015e1d288510f4a13dc4ed83fd07ee26ec5578a61102a592402b8aba9973004c00d8cdb0d6a0614b8a967901962abc07683fd0026006ca298ccf0b6e2acc04389b9015232e266dc193157d1ad61fe83ff0b7a14bc35a4cd990ee06145128875a87616249d54573830a5c521ded34f0b022a0a1bec0251f32004c1de8a990aa2049c7cc837d157e56241488a30877b064c66c857319b6286443a8f9919ba27841de82f1109533760c48a0a99b70a0c66c4ccd999a571415e82c7212d33662b9837d15a2335e4ab82651981335638593a294ff0ff4200966e8ae73e641be880119aa2afc4fc85af19ae289476a8a7b025a1ea45128abf082a004c00d97150ada2acc2fd83fd090617d42b98ac723962aec2a18a7f155e10a492f889699af0df466a8f9903122afa66ac29105064f744f04c61acc231825d4c4ab196e2ea45cd4cb789560b3c5cd4ca58802152c651c1630be12bd60c68a24949717bc414456d8ada05aa462c18b141520d61cd8ab686fb06541be88c5153218e431e862706fa18d43178415149623149128afd02a217ec2a185a92cb62c1457a8ad708520644505966315c24e8c92f8835112e04b45764af5aa1214cc578c1911415292e0c38a4a95df06440c389e114621ff451a4a7f8a6654221bec18706fa292e7cc8a4a86fb29fc7cc837d13a65134576c19515d90df61fe91cb082a3e64b3b8a7f073617ec493819515325e8c2a18a6b06fa2b5c2148aeb15db5024541437d86fa17046528a83063e0f8a575c12d29b65132574d44d156e05ca53fca7f1f3206545824a65867a299255bc8010e2220f254cc3fd23962bd253fc1872cb606544c48a30949706545184a2b80de2f4220ac41519ae2bc24bdc15712f510565258ab719aa2bb45258ab719522a641cd8a2b082a29fa515caeb145626cc5768a4b156e0ff409b8ca315de0cd43d285b50fa21e14b24968d15d1328e3d88cb694572bac5768a4b156e4c9466c8a2b19522a64400839b2d0a513441d8aef14fe1e842df8ca2995320246544cd99496061c55b4aeb94962bac55b4aed94962adc5768aeb832a2baa576ca4b156e335c578885910aa2bb44438aee99af292c55b965b19ab061c5154ccf8a52542a65cc06f1e1932b60ab83ce9953181c0ae897a9497292c40496591951298e300965e94972a645258ae914c632e453f4a63995a2bbc1488a2b2f2e2bc42c0884f10a656fc5754a4b804a18e41598a99195a2bbc00986270aa21e3cbab8cb914fe0a8413e8a4b270e44c40d5827714c53336ae2966d05760b148a04cb9a69e32a265bc6010b7e5b4a659c2032f6932b65a680250026049c1489589145532a61488a2a994b1ec4651c607026e5b4a650c5e70bc2167a376c6c70c9e1bb49a095ea98b7071414e4bdf976a310c05c8dda8e373f7c7ff822b204d1c6638c861d0e352f761cc8d5e97b7326442e8c9497af092c9bf48c1a0561f2c8274873906e1cfc1ed8d968f1b247447a470d8f621ee444646e58d8e2302366c645089600e2244c5bf10e61fca218c23f28950d5e0ff96fe864b09345c8405790a24fe44e6896d0b4e0c942a193d7139e272c40085fd025a0c9c96d94492f4e0bbc4b0878d0f0e1a2402b81bf11c2239c4b386e50862122438686cd06ae5a925eac5a51e36260a5e9d6ff0fe52f46214840509065d64a2184c6969f) (q (ReplayFast.packedGroup 6 0x5ae254ac5f72a0901ee03d96b287530e841d44a838076103253ec3b303ed29de0e5831094d7025499b4a638caa539c0d74a598226158c022812694a32944aac8b1e94a300d424f80f3015d045e1b181171f49291e8a1913b0f8a4502522c1ab1e6628d689d81dd21f928ae16282c9230d28a6a1d853e944f3e0c7be873b1efd286e30385f10b2205f2273c4e7173d28669be93450c4600341114a038b2217c24f8c4b90a7e104c25d49eba0964ad411b9172918f02fc45c88ae8fa31894a4045738e665faa20ac80310d621221bec5a70a8617ec21494d8866f01545704057a9be015a0a3d653157d04a62c4934c80af015c0a38129030e2a420a3c29102530df4b2c8803066e015c4f589f115220cd41be8573153e59643ff85b5082a0ff41ff8aab10aa1f442c58129026e50eca298a772d762a8c1cf92ef02321c44a2889cd193e1a1c463814715291f461be80570ae627ac54f833713e22a4419a8aab10aa59643ff92d1072a5a044e6896d07fa16d43d287d10f0a5924b468a9a93e34f741be49eb99520df24e2c76929fd220e4a489cd0ba915ce1be88830ae5234e3d3812d12bd220e6548057032655044f8457386fa015c65488d286fb0df419b89eb00ae287c20a8a310ae628c44e2888313a3065451249c5938a28c4429965f2f4a1dac779437d940610544f58a350c6a0cdcb278057143e18bc1be8a3d0e6a1c444e84a0380ae287c4f583370f7e0df4a94888c93d7015c5318a1e92f71c4442c883e866f0cdc4bd805729be2a7a4edc0a9208d0cde7cc833692f725ec4ed819500ae4f7454849db995225ea4e8cefb2cbd25ee02b94df12f527161be8a3c92f7062450f49778b8211ea469c1951521205634b94348bf30ff4200852b096d0df6407860512f50cde02b94df154d015e1be833700ae17e49ee8a388d6b1ad4349869914a11ad656c8695148d17e61488056866f015c14883368ae713d427389e12cc628a21fbc6390c4e1e7ca77433787ee0cda299c19314610fde1428056868f08044b8433780ae4f7451a837d00ae0fdc4428a612a6209f44428a61144e1a4c009801b1436022c19b80731f623dec4288a3d076e0d1a1fbc41507ee28c451a84f310ba16b42998a3d10021c44a4289cf13a2252c4bb97070bf2064c51485c913c229fcb3f8a268a67593402b452fafee2f6a1fbd3dd00af015c0c8837d00ae0fdc2b9852f11a6271420a86b510be14cc7a089db13c227ac19083972cb63d044f5812d0b6a59643ff8a610b7a0ff41ff8a1915d25aeca2889cd02321a1c4638147a976051a299c6b510be28c4505881509d2596c58296850e22273c4d596cd0a6527160c589c493b73d04a0489e0938b1ad468d88151e82297c5014815941629fc57046b594223d0457e453382a23d04b3c8a6a8a5f015c0ca853305ca0fdc02b852f030e2bb451845338ae60fdc02b88d30a5e2a0c19a83970322282c29986b5030e28c42da83fd07fe571cb2c8b052fbe1ffca28858b28c91ad642a95c7160914be98a83fd00260ffc00d85bd0d6a14bc66a457386fa015c40a8572906b216441a481580ae0df41fb941b1e8227f22bed43b102a59622b9c19516010fde1be80570ae60fdca98819514b2571c2be49bb8c6a18e431e862f0c4e4894583886115f915f631c863d0c4e18d43178afd244a10545828735111a1c4495f456d825a5d521fbc57300ae15f41fb89bb13b605441be841515b62c3442c8835139e252c4e2856d15c9276e4dd837d2a62105442f965902a218d431397a30ada1c2410c89db1a3e2b7437486932d6e4af24edc85f2d0a1c444e789ab13b62b4c27496cc93b713bc59449bb82a20df420a85fb07fa2b645838b0b085216c442a96850f4a27344e789d112da252c2b68ae30906139426380b7281242340b981292e6e24d43c285432c922bda1fbc57300ae0fdc0c38a3487ef015c1be89b90c6a15cc317857d0e6a0df4a988057082a217c4ed8a27147a13bc34996850e2226ec4e792b1145226ac29583f713c1276e0c380568afb015c2be965b030e289a2bec0570ae615f41be8627100621b4a1d95bf2ae616249a689db16825d5cb4e49dbaeae20a243ad18120ae08a4900457dacb60df4009801b010e54c443681871472278451a806f10be1a4c7d8457380ae1cdc2b986090afa1ff44ed8aef10ee21d24edc88113b527f60c88a1493b71cdca8a860915de16cc1be8415281250ec30b95bf0b16138c84680b713b62b9450a8a2b15f1276e2d984290bf6276c26385cf09062b9c53e885515d5276e4a589cf2d0a064450c49b9830e28e22bec5730afa1ff44fe457d8322015a2b9c05706fa10542b9857d15b62b5c2d68187144e596c56e968513a225dcb838ad32cc6065c4fe457d8afa234e0ca80568d7f063c0cb89e08afb15f4570966315e2015a2bec37d082a15cc2be80568beb1394a11457d89ca120c5808429030e28c42be908d016e131c4a589cf2d0a17d22becb01025204dc541965b2a262c122b9c05706fa15f42b9886110aa17d6b2d8b048afb015c1be857d00ae21849b6457d9602063c51c457399b22c0202bc37d082a0ff4009862f0c4e006c565857d148a17d44fc88d313b6213c02b8aaf01121afc278869900e23e8c7cd857313722afc66cd65b2ca926e629495bf137115ce2fa857313f1015e469965b00ad) (ReplayFast.packedGroup 6 0xa8490346538ca633b477646e1ae9a02d2361ce531dea15647734653893a33a2306d3532fe90806b0a88f2836f08040db42cb8a92153cb8941c1859639642a6854f0382092c749865303f23a4430682b3056e3a3a306c60d1bfa0b2c72c865303d63a1402781fd1d3a07040e88e150056093474f824b0bd2179c2a685490a9e0ddc07d82b105ca4c4447088e7125a22acbcd80751d3210fc9b14653859639640e0824d0496179c41782cb1cb2070412585e92ec205b20e0c2cb1cb207049bf860d1bfa0b2c72c81c12aaa39140fc81431d21070630682cb1cb23a9432986c303a207ac0fc81fd1d0a3a4474e86450f925c6474e866f1bfa013c74c844b0d3e26149bb831b03811b0e165976d1cb1194e722860d027e37f2306c2cb1cb257341658e590c1a17a4125816c8c1b00fc2a9c5492f0512d602089bc891319240eb866f0d3905a62f4816885973d042f2858d0b0637f42a9860d1d361b0c71e80f715b60b2c32b865b1d3e12d474c8477093611245c042cb8aa637f416581d51d0a19ec0d18adb19a2122413b89c489131d9c3af86e085972b6c3068e9b1bfa1b0c71e80f7009a16342f284db05963a442a98207091200bc3298b31166a236c276972e8c1b37f4017860d0ec212246fe8cd105963a442f485e70b1e164471e8b3707d20fcc147817b1d2e3a9c42380f502ea2c9c42b8b20966f37f42a9877105963a441038adb138a3bca56dc27919a11d862a9877119a21b0c13c8e3d1bfa0b2c74885e90b221d844e283e902f63a5c07a8175164527166fe81d51d0a0b2c74885530912179c2c78f532d86382475347619c7a0b2c7488553040e37f407a8b368d8737f4017860d84be3a140ea865311aa4ddc7b545539d3a154c7ae8dfc8aa737f401781e30ca6236c45593530912334411286c31d36183475185530ec610fc70a8761093202bc0498e3d020e54023b0cdfd08963a6421f8549303a0e1a306cdfd005e078c32988db115623743618e9b113a23549bb8cd1044a27143b0860d1d3d271603a804d1ed638f2361c44d0aa701d4026804f1c7a097c74244899bfa33441658e910aa61b0c13a84888ec3152421f844b1d3212ccb5846c38b060fcca1d4553805e1cdc4e28e9f0c9e154c74e81e30ca6237444e896b0d861d843b98ea31d3619b4b0446c38aa63a744e28e9f19a208942c186190ec6183475145538b061dbc3b88618891337f41658e910bd2179c2f285490b1a163c2c88f4d09123b642718ef303c6075474e8e850fda068c33d825f2d86098412e86c30eca1b8471e817b09c23a5c232865901ea05d474c8ea507462c945938b23163a154c56d4ef3805e17a42c8865311aa4ddc7b58e3d02f603d458781871659194e66882250596194c7484ed99bfa00bc668822505963a4476c8fa30ca74b1c32986491d4a3bcc74e4fa39d3617942c688d511b64ddc4558f6b1c7a136c02680f716622cdc27780749ed7099c12f8ea32c1e3a12244cea71ea612247aec0fb1c2912262f3854b165a278c59b885f10b22ce459d872b197e12244148ec98cea3b227a9ccd10bd2179c2f2858d0b1e16440ea8e8504be5b0c130825d1c7a3a8c2708e97030620dc5ef873b1d3e093c7498e1507aa03bc5bf4f4d8b0650ec70a80ed1bfa0b2c7488f4d020e14c42958e3d01263d4c0f18e9d0fda1b027a9c02f19a208942a4961511b64b1c0d78641083a3a627a6c5830c253b666fe82cb1d2216342c181e303aa3a7474287ed0d8219ecbad847699a3334416c8ed91d253d061c38f1b8a92153cc114efb906e0f6cb1f4dcf84ca211a5edc44b17b527162c189c499a333441658e911d4a152432f854d0f3e1f8c75388271d26373c19f4cd19d3e334411b8e149de715342a486590fce1e7a668cea505963a4419f8ea707e61f8c2a685490f3e196433282191de63a6474e82cb1d220cfc75383f3019616342c1890d040a37f423d844b032a3342779c2cb1d2207441a54ed98a9a153c1638e8f071e0aca764c54d0a96195ca754dcf846638521c3c5e902cd0b2e2a682cb05a20b4c15c8e931c8a3a947478d2505123a5c4138e9f1c2a08dc1c5838707ae032a692c54d0a9e494268fc5e50a92331420f41bb80a606ea286c5832e150dc620483710a1933ee36f84b899f322c405646e581e61b9267bc6732c065dbc38b4cf3898233c6b0188e7117e030a677c96f1af533b62508ee299d3127c7734c518a0e142c6d04ba78a9217c25cdc5a518a12e665cc850309fe2e1a5cccb810a16367a4b7cb991b9d0b364b78ce9059a426416990dc89572e9c5cd84aa975316641874ba7974e2ea2675d7710a8133a64b782cd05960b3c8524ce78d96583c9ba821699cb00ac07e80748dcb014c04986e499c722343f0882e99c321b430b4cdf80de3e6a66ec44b081533660d58c9099ab1d8cac04ca98b3a42e2407c80f2a31327e435956297b700c4a7b4b298caa5ef2221c4290885298e01d8a6295f3091450c4a7390f629ca047c851011d2bc62fb8ce894ff1934ae948a194fe228254dc54f15352a0e32a8a8289131eb42444aef80d64b1201cc65100712bb6435938a80f704e403d4ae9a37a015a26ac5e509a90d5e01f835684930924ba94ae7ac96015a570d46300ad0736bfc81cc95bb16cca094adb90a23d4a555c5f727cd170e2d385c2888716942214a9b8b22)))) (q (q (ReplayFast.packedGroup 6 0x12f425c8411295d3bbe27b87110ad23bba977c3c72c59458632b93f09bc710a4272941d2879370e2028c1a92fb25f420a4dc18a2251026dfcc3d10c631022b9c3cd0ae6563402b91308ae70f342b980e90b3a0602690d34d0dee4f3a4bec72300ad23fe0ca8a0a8d03117434045778e66015c9d44575854225f4aae88ff0aee15d4c16481589de205262fcc1918be30b2627c4051831232e6f088551bc504f6284888328b616d40378c4e80c70f2c09b87b90c0a148c09e8d21030217a42f780631196183c2cf4dbd89fa019a6cec9810a7935ce2f5882a9237246c9774c1f9b3a307c4298d8a8ba335cc2e84db789c2015a6cec85b183d35ce42d9794983f36344308de88ba357a46c6429b8ba20a6c9ee8c1e85370a6c0c48dbc8ba30a6c6de81951ae5173e39283cd10910a6e8b08c1f030e35cc2e78dbf053653ca2e7d161183e061c6b9888502564c046e185fd25ee0e8cabc88892aee36dca1d8dc11b3a1c4427784290b421e94428888312c217442e752f7a2c2061460f5161a5ee0ccc8b08dbf0ffa0e8c9ee933ea2c34c046e188510f4a458498583a2a2c34c046e188510f4a45846ce85bd24b24cfe0c88d72a2c31a4c284806f27ea064444f91611ae54c2eb4593151b6e3674ad98882a60359346b981872a4e307a97bcf991b814bae97592f7229608e47f452f7846a08dc81a52eba09a45d41199288a5b7075c7a445cf8b9e4fea55bc3a7156d20562d9807310294b16a378f34a57f075c8ce52bd9f22454c0f1928ca56b00f408552b188064ac495a50c784623df262ec32b0636317274fd0c7226e0b14904471b9d3e476438d822922794ade19992cea56b31d4638885318ed4ac6430885519294aa669f8d3910a634f27d3cfa72c853a96752921522660b4c91c4ea59d4a450c163926ca4e71be437d91cb27aa011462a94e2a02f4154164901699933324aa98830a4bf013c3379584a4a30ffc20084d900ad48eea02882ca42f12d423a409f813e05aa5cdc5f71735484e4028795105547de2fd9732855718ec3da802705561e0a8dec62d0f765ba2898c0e32615437698390dca1fb4b3431282889f5b3eb4bce936aa1bb4ebc9d950b9900a4bdca024c898a023222852c2bd1cb93d764e28f5ca12f52b4825d04b05a60b54853504ba1a20b748a14fad8c46189497b82229f57494c86382dd226d37f67d58dfd21753eae15c82bb21353e8e01f93449ed70abc1d58633003a088a2f0c5e110513d7608b85f09ea7120c54a4f4d8e5e1edca6b4129825250ea7a0ca610a7514be29784029de756fc0934ef18bde561a777c9a50e9d171e2f685c698930fc49c7431d863a3122776d23b228a3bb416982d124e622d48694eeda476451415c92169dd75d442704ee3a7ba57ca066c6210c56033276cc15128f9172e2e588949d93144430b4ec78d2614243a8492f8c9a380c49786f09d4f406c899822923a13a9615c82bd230d38367068ea5032606146044ea583223832751c3672e49294611b8a50995732ac751911304623f8a751c2370456400a655d03f22b208a48f7431f866a0c7c6554e9f8e3608c411b910e9d17163c9094cc3826e0f1c6614e6fac924b743464e0d9c1a06540c38b209c1b2de40c48b169c0b1ce4b0e4e038c9a00dc2044df3971a36a405c8c1c8aa720dc1ec8d1281b303642cf8387008a154a6efccf9114d374632481e3258d367e02781d500e92bce114822d1cc9036614180d893871884b19424f83ba3a6a06cc103020e167c06c8e051dc60a1c6f985e5096e11dc309824f1b3e112c77589c31aee06546e249c38206041c702825f1d163b8c01b85e5096e11dc30980ed15e63bbc6e88eed0e7638346ef81d103fa270c7374ddf9c0a1b043f681451d8d374612f8e8b04b207046508e6f049a3a4c3158164994302540ea822919cd2bce07686751d2639bc0ea89c31dda195cc03828b0d79093e08181070b3e03647028ee3050e37cc23b86130a9232843298ddf049e2bcc13385e509b23bbc6d187112eba36c2579c5e50a92112c2028eeb15e63b2426c8eef1ba21c44bae8de2849f09640e081070bd2380c2f4816b02ce093c12880cb045239ba701c8631de220940b54ddf9bbe380c20281951ad5380e0ca8d889bbf36b42028dde81b3167c1438df3020e179425b810308ee184c1418e9f1d4a380c2268ee501b2194c27c84e509f6375457d8ec909b1036608385e5096e3a8c06c4ea5820e179425b849d1d4a03666bb8dc5031e4bfc06c8c229d4b041c2f284b71d471414a1c80db1b7137ce08385e5096e040c23b86131c5237cc713844905063a7e6cf8e9f1b5a35a4a1c8da301b2061c60b4e9fa5fe13fc06c8d6b031e3062706c6531dd2383477884491b3f358c0ca8d9e9d3b1e4c3c14e9b80565cc274cc5bb0b3d3a5e17e859e9d2719740fe86bc9d23412c07d8faa9d1f170423b4e85a3ee411c114916c9cb3015cacf8734805b013c152844d005a2362128c66304a24b32406c5a92a71202e405880d27520332722c2cd051212aa71ed275243e0d548f64b37966e3d2a70ac2292e5538261508d0c8f3716ec704879b0fe51d8618d87608b9b17349cb4e098cb619649d94dfd85a2449a676c00f011133a60778f4a966f2cdc8d54cd18c7e072c0994b3783c643fa56dc13701ae060a4e2c54f2fb926f6b3880568ec3) (q (ReplayFast.packedGroup 6 0x22bc99a88a9023649f4b588407ab46538a08dcf9107f21124203888f081201d408d865116ee437c94b824d2aa903067c8903d033e182494994f301da2fb49438537020e12fc0b7908b0182128493e936527fe53369cc92dd0246189499896fc8183024c7c8804d0056067c05688af117206240604beda526127c5f6928d0e8e11346d04bed833e4bfc27192932f4a2fb411282370462454c8f68e9304b21b7ca664bed893e067ca7980ed005602d4459933d266a177c93e93650cb6454c9f8864f17da5752a79c6090a824a1c07e849f29df2e542828b80a9db127c24e92931a5a49f2a75c0f12115536e24f84a1250e5366233927ca6234a5465091b296ef3e448a992bd03aa195c9f891b280cb1f7c03241c784da422a0ddc2eb037504e6196931c80970b945bb924903a2002c0258139038e10ec8d98069041207ec94691532622238446b81af24fa0b4ca3f929696ef08140fc820703de3e448a9928d236619243378b76a977127c24e94baa9af5db40b754af84b2422a0cfd331033d529684580f120794e8e38893a2a8731b2c45e88bb11324dccb00821703a24bde112829ca18350e46d184fb1b71067e9c7819e989f13ec5c94c3f9aea140c5bc4bed83aa46ca0cfc19f17da30fc9fe941b2b7e221c9ff927d2182313c55b50c1ab7e4ffc93e81870322529261fc2871c1930f67048d3897db0a140cfcbed033e3e645f6819f187a30fc0c38c4f830a313ca578b7c989f01540508b72987f30fca1d95bf14c21684ac7927d21824bdc6e1833529ae308c6278c349b8730946e18c36a5ef4bdc5fb54d787365a144009451139a1a4c4b6968d18295296a6d83a3080a2c62a1ecc051582300261fd5bf294930f65f6819f187a061c5f6819f187a535ca6c80a11af130f6401882d2f56197c09495bf14c22d04ac78a5324fa4a3455b876d03220a2c387cb19164a1a4c591419f9c1a30f461f970324ea0f3c172970324ea03b40c38d8f1b26099412b826304ba4a548f6908b23661c3c3888053012e067c0614c3f9c1a03b46048bf9187630fc1cd9275079e0b94132825704c6097494a91ed211646cc387871100a6025c0cf80c4987b335c706943d29d630245fc8c3f187a0e6cb4283350f4a27344e9896d124e5ebcb4d87852d3a2f62a1ece0d287a53ae05092d2a87b200cb6b8c09187a0cd41a2924897db50f47cc8bed28795216af19152a75308a481e50c1984e30e42028c1c97db2984a1d85b727fe559c8608283030a4ea413e846f17da023494697c317114ea65309249028a09f49d44bed84fa11bc046928d2f862fb45c550c1aace50ec2c5858914c23b6c76e827d21825212a1ed64d287a0a0ca9d543da87a53a4a7594ed0506052c85c953ca9db0a0caa854eb97f230fc2c08be6a9d30ecc19d83f4a9bb09848d9543da87a0a0ca6e543d84fa2f0c13b943d17b15376a6e80552a45539e33585f0a9c30cb41f154dd830a2e4a201c6970805536e0c88b1aa9b33834adf94d9294b29849ff94a4a9b3533ca6bd5bf14c24ffc4c4927d00aa5c12a67c18516e552ee94996b124f952beabb95bf28764ffc2df927d1ada35e42028d8aa95b0e6c58a54a5956e49f2a4ec1f323652f76a52949d17ba365aa42c76d2519353ea428d7b0732353aa52cc0b18860e6c5fd549d87420e9c69d549999de52145f9839b180552161d083a71a65520613093baa8fb061c61d546fae063022a32c643296947de69e80a117dd20fe41f883d0f4a200469e4ab7ac52300a41cc4830e2213a441c49cb900247dc4e58ab6907317f44b28947139620e426252f1844a4bc4417940518c1518e80e91350452474aa24d01d226a08dc9214a778f7629da90dd14d0572486aa21cd6b080a35daa20d14f207208a48f4543dae525bbaa1ac1ab2295509e3748f52a847508c596807316e1508e037806d18d5505eaeb8d348bab14242ea541399663e42a06c673037e5dbc38a49af8ab626bc9c653e388522e7a9a0c4ef0bab1a4c2ea467d8cfa23a2976c48f19892b862409340934b22044368c428ea316dc1fe805715c24ecc41095e48bab1c443a889a5283a4c942ea4b7783aa2dda85cc80127c53a7692895a69c0b190c7024e0386da42e266ec64719b929460498a5099ab041c66a4cb7862a32da6e8c74125d932a62c88ca8813709a404d412990da04a256dc02f1ba129fe2508e028e471eac74e4721878e2b6a2efc03114fd13562ef84d48e3f1c8438f872300ae18fa053c02b014d4fee18b96caa7ef1884b3d53e78f3253b29f2c1dd3009228e2d188a282f3180c0bc4c4b8cae312a9f1c3a52cd12aae2d28aaa91a716d446953d3812e602a691c6492bf5347603597ee965704845954cb9a60e32e268cc3cd1015340e0b98d1d1a46346469788351a0536de5db8859176520d6ad88834993f327c3b58ae6988f0ffc2008db69017202c62353c9ab7e0e8a904c799285221ec9f1880924e620a20e2c1c5041944de9299137058e48229d7c35f08494eae2198e8e833f067c0e153a9811a3e429d3c837205d4e761408340a717136c02b5383a5ea1af25e8c5a509ca2f429bac39f0736340a03ec05700f94db62f795fea6d31b8caf05341816e137299fd27f2292075c8d4498d90f617bc402817b131a4c2e2c5859d0fe54c069b184bc96a70e7c1cd8b52a5ef2fc42028bf28823) (ReplayFast.packedGroup 6 0x49f4100804b22a640f47c8802b0cc210fc149828f01fa4a1c20384650c924a32149d1531f220894114980723da4a5436a82592b9205948458737251a4af4324866d2f62560c34e428fa07a223c8a9802b015622cc457933d11524d6c56d928d051e422c12f8d9f23650a3e3b395c923da454c81e97b10fca07541494201838e49f4025843f207a4a4c100846714ba536c147849f83f64dc2244c0950d92437c377803326ad0a3e9469293250e1d1c81e9153091246cc14782028913075c244959b163d0a3e11b80350c8603cc528828f03ae0a4ea6e929484034a4c02581c724fa40f4100829308d308949834293838e49f481e804b04023e4421f819f0c120a4c9438465251a190c234908b19aa4a5439c93e5236607ac9b84469838e49f43348047207a00ac025843f305622cc45497b103a24e1a149c1c724fa40f402582010cd2011c7c8802b087e03f424f80b5116622a49c381d103d6339402791b28403454c11b8f91005610fc0cf860904024a1c232928d257a2b6c46d93533056422c66a92950e725672100d153046e193c7c8802b1db63b7407e849f051e02d494a88b3267a4b1c0e892bd03aa520432d875f270219d48d98ca90fbe11a20e3c2010526071c949855d8cc6085e126944a838f0804149804b087e40f4a6d81c7250e11c4946821704db0894ae6421794fe24c44ca864d033e18242ae8e0501264a5466a908a838f071c11282312c4647b494682592116024c10b41c794fe24c44ca864d0aba2f1c04a8093252a071c8f64201a07a012c149826d2526454c0cf86091db63b744478201044a08a48f686d504b20594845928d042e4a1c084876b08be183429e421781e61baa100d03d00960a4c1369293111e454c32a8037087e067c3048edb1dba157424e928702121dac22f84710a7a4a3430691ed0dda4a5410b908b294a08043f24217842e075c12f91b2842f1b2c0d788d526b6085a376ccd504c2422c8d981d72fe623540d7460d848652dc12d8caf2e45157601b9337081109b68a98037087e536c53f8237126224cc4ca88b7016a02cc04a809323da422c13680ff250d09b6238826d251a381494a429385262fb41498f91207a00dc025843f252619342508a7f126224cc4c588b7115a1034112823123da09548d9855d251a077433797b10d3a422c39c826d2529157632e81fd0a7306d422ec04302dd103607d80b485273e4481e8037009610fc8a9865505264a4c447831f250e1dac203822923da0964ae482552116195c8d980ef251a4af474d4407911e101c9468adb0c1a236a203c76b111e067c3048edb1dba195cae491ed080e02ac459933d2bd607440ea81df236649244cb867b19521f7c22e440781da03bc29e908b09a6097c988431f81fa1274af64293a2a63e4401b84a114fe08dc531893303aa22dc8d9982b0407097c845411b8cea080ca3540c1a9de13fc2ae404ba07a030408d804b0ece1dac447928d250e34b493e86eb01da030481e811b00961dac94394ed0ece4a344478759033e00dc37584470c8e03cc27a84092116366c4998259081a22dc8f69153045202ca025c11b0e6e030481e819f0c124a4c149928702121d8c29c92950d8e10348a98237080e49f4020947f011a52cca5f828d052e081402580cb24921cb418f440d83f600fc044805f00b23baa203d03d2abe07440464293a526138ca76840701da0a4c081908b01261034946877504c246cc375927d26ca454c0eb8a508dd7111c375440d8ebe2974b11929524fa454c01b864d046e0a3a203d4ed2526101c94680ff1702111c93e936522a6023411b828d1689101ea76875f14ba4a5493e80370c9a03fc1478225046e588c8a9428f816a4d545e3411b818240f40cf8609031e4a1c97f94ed0236314494994ef111e040c0b78bed007a454ca71927d0caa57b4223928d0412195c9cf846109bd063e08485408237030481e816f02364a343a3931f24fa4d94a6694908237067c24f8c5129de040c84580930412297493e80370c9a486484680ad2bda22cc2829335190a308c206818f02ea510c93a828f07d229f45a740c1a07a030408d9293050e101a375c49d0c8e57b2203cf910ed64a1c07e8767251a11345c0849d24fa4d9495e8281165d046e39b8f9102364a1c3b88763080e4a52370c64309425c82203d28d1f22101c93e936522a64af411b86ec880f1b1c32184a10dd65e6a08dc0fd093e046c5c082930532332c63c82370462454c8f68255236607745c8928c8237127c07e873700561134224928d24fa1d7c9b2929522a61b1c11b864f0dc103067c8903d033e1824060811b251a101c9438541020e03b40b7908b009a2954b9d927c94ab2fb47c8844b14a92fb60b7824d16ef5554aa44a559f2240f476d8edd22a62ddc52a8225045247b4a5b816b0bde3c3a203d03d0182223c08d928d1f222fb424e94bb080e49f25f6c44d01fa00ac6d080ad0e8222cc94a933d266a34ac93e93650cc2454c5a0822515b5223e04a8093295e47b208dcf910056067c30486572b924fc48f691b3012a013c08d92870a8214dc08380ed097e422c06188bb116260ac112822913863a4c8a9411b8cae57248f68f91033e03f408d84ff09f212745c4927d26ca454c5bb822918fa0a2c669411b9f2203f432b93f12366013cae491ed012a067401580ad1166))) (q (ReplayFast.packedGroup 6 0x501442448dba502452411b903291733fd407990708dc3024c07786e08d3719bc34d46e5a44a1b9245bc65d270122a60be8e0c911f4c1cbfe475f8c0e345a3aed48721191bbe99a80388dcb2b1c585885b15f90c964cf830e816b024c19240b1acaa2c1455f88551601000e058800301691a763d883408c1b0d6ca6044d78b1e179c4224489a6ba57ba218d35d010910860158074881b0f24b8644098d0a53d2181cbab1bdd09be2c384e084072984046411b93324f543fd85870d0902f65d68bb310a62ed2059c5870fe5019633d87f100c9012e21f853a8077182c6c7402f887e1082004c009023600bc2ae824d1f222e44946803b03ba537201dc009023600bc1268b91251a15747c8804b093240f4447802b04c246cc027803b09664a1c07e844d015a02f403a403b8096126408d802f049a15747c88b91251a40f4447927d2f86191c07d95ec805f002408d804b0932454c01781d101663e4413091b303ae4a349cf843f08da49f4206803b0caa10248f68933116e40f411486ee8167454c0ea94dc805f454c08d8009009612640178f91081a47b481e803504521bbc459933d258e06bc324927d251a0824236939e805f454c004811b0eb2012c24c80b32366013c1019287081a47b481e82290dde00bc459928d1152195c33a8ce5087e0514bf892488407454c08d804b093212cc93e903d0caa10348f682290dde5564af5411b80961264949811b251a190c81e84d704de07441018f9106064a1c25e87470cd24d0c2188971044a12248f643038012080c7c884d7007e09bc0e8804b252640f424c810904ce096c84591ed012608c4b1088f326a64d2c058803729b20c0a137c0092526046c946903d04c246cc33782612366099c845825b23da1b2411893948407046c94682032366012c81e802b093209bc845809301de02b44598899054909be133800884070024949811b251a40f426b81eb04de095484591ed012e03bc370860c82374a4c004804b0ebe19d481e820309ae3a4c08d800903a2096c8f686750ebe3a4c21f804b093200ac9a588b3266a29fc30644d7809640f4949849922a608dc20691ed012a1b94377440d84b60022101c04b001202cc8d9903d0cea1d7c949820322a63a4c12d91ed081a046e7c8811b08da12f2206c04b0932013c015840d11664d2a206c43f266a22a453f8ce524fa119494342038096002481e9293093208dc58f88db26a61bbc12d91ec81670984004c04b09324a5420680090aba3e44059928d040646cc0ee903d111e00ac5ed960f24fa238425988b1250e03f40564325805603bc34e420381664a3420680090aba3e44126804b093207ac9a1903d24fa5f0c44786472bda03bc10140b3881a0c94004d153001202cc84582592bc502ce8a9875d251a02cc8d981d7252a012c24c960311c222c481e888f006a135a059d153016600223aec00922a61d74af148af8caa00ec0ea804f0892491cb00475d809610348a98009016646cc3b39295093209648458053207a223c01a80f1015a22cc45788991172580c06181d12776075425f84c11f224a1c084847108de28a2059c2552bc500268a9800923da4a54365804b093202ca017c04b09322b6c01788da8013454c004928d0c924a5412c908b04aa46cc0eb960311c2235caea903c8013454c94a804b093200244c940b3a07a223c4c8402fa6a61d72004c40d22a64a54025849904b2422c01782552366014c81e888f006a02cc45988af1172002493e84b3250e130407980c280134cd40cc83f9150600242a8810d023a608c86f402fa2a6265412c908b252a3e44017903d305622cc44c890d03aa09548d9490d921a580ca4e4995881a4a540258499044a090c4c9d03d23da223c3658991a6ce1bba206c40d13260894ae689909327103411292952526264c4ca91ed046240f24cacf910096126412a91b317224a340ee903d0056096484580ef01261a724c9c40d13234a4c8a986ed846e40f2206d2952526012c24c840d251a38144c8899326b64cd437689951f2229448f69605012a40f2528c1fb086208fc3338669252e49f4905976d21bd265694a804b093238144ca935313224ddc52882a523652946025849904aa47b481e8095005602ca376d29500961264702899526a6454c37691ed0ebb40f4377c03527351bb602584991c0a264c99e915304aa46cc0eb8b1f20791036949840d282640f4025849900561bb40fe823f26c11036949804b0932454c81e8035081a1bb68f6809501661b96457935b2c41103694a9293081a3e4481e820904aa46cc12c908b0dca4a1c0848471011910368a9864f252a00bc81e840d2366097c12a908b23da58acc15440d805e012c24c81d52bd6236c9a9840c8d3b580c9f080ac8c1b4dc493e44e7844a4d1208dc4710235101e01580931bbe5ec2181c08900b253aa147c64d2d4d046e3ae811a842f0c0c2cf418f8ee211c40c740c1818208062808c50838f139c5ca419f96522382025c1c724fa0804330828f042e071c93e828f14ba4a340258467250e0804330843f207a454c0cf82250452601c8f6929504b21d0484582551a4646ca0cfc1c724fa0a3c52e928d0096119c943804107fa067c324903d006a223c20388b3267a4b1c0eb91b3034601749f7440781561404059428f838e49f4147820105270934983428f838e) (q (ReplayFast.packedGroup 6 0x5bc05ec03d086102660308d230076103403080990ae20fd405e8bcf0c1609dc19f94410e862eb407c846e817b098c38e40999a46332a030c03b00c2264448683e9041609ca030c40d0ae200ec5d58061090a5f3c13b833f2d8a5104aee850f0e8602f404c8dd5098211bc1f486a088df0fd413180ff1f81026627a961f1bb501866578ccb07d21a8474483850cee5f3c13b8273067e5b1428795dd08de05ac2f4806101311b4605e885710ba2eda350c7430c1602f46f680ff274d1466abe8bae881b0a1401d40c98e06348201dc03b0a3223d4064840d0206332c38c8990881b098ca0f8def11ea15c414e8707081a1a8474c89e313222d5c4a846a187b649ba206c5710e061c1c37b84e324a21a84368899b132610324cdc8590a0637224c9cdef1612381427e8dad0d4e218e4cc94968da3218c4c9403b8a32032401d88f50da2103201dc279020e0cfca20803b2bb91b46131941f1bde23d42b8829d0e0e1b444cd89e39a463a624cdcc51179e45245ab87e721ae0b7494246d189c64944368899b0a1630fa4cdcd8f1327140470245198192098c2b887670ed609ec143833f13261bec94e92b11336278caee86fb14fa29346418a7309fa13ac63d8c8b08665ffc2e084b50a3129f642d8c88933731c45968c6d18ee140493788372505264e2b88767081b2644486820b96ae05ba0b0cb4f20e103262b8827302c223d4064907120ca31e40e981d71e3241f4843820b0cae11844c98def081a0d224c9ce3f1c821fc4695859e91eb1c5c66b878d98e61e3442f886319251e366488861192d1c5e6cf871710c6216464a47179922216c64c40c982c2032438b89912366042499f84c10e86182c6ea816f2dea137c02f95e68e2f032413c833f02c215c44cd878d02125774a2084c10e861c5a3c6cccb0e3348fc74d4717a47e4252064c0c902c2311c2b8829d0e2e2d1407886a18e061a8238bc57102c20a7411280c9188e195c35087190e3a385407987170e8640e238ec65708c232fa38bc0f3117240e4800867309821b2c3f2878d0e2d1c662b88c47053a195c54186a18d42218c42c8a071a422ec2350cbad141a1a82064c161019226448d9871902124cfc01dc74300751c666238571168a03c4368c29d0e061c62064c6d1019203c481c40c98ae2058436880ed053a195c53e87430192118465f8e14819333a406481d501de3f82064c57119d219cc0298bed1996089407682731eb2264c04b86cb287223c447a8899123a070c1728b81097e1c74064883302e237bc1e787e727a12e060768c6e94fb03b432b8a7d08c22e0465fc18f08e212bc65f4b8189be2e0470ac0f1206529f60768bed19d2385453e8fe099d333a47fa4e15844a19cc0ea8f5913261b2c47a891d0e2e12fc637c7070a791b462b8865702c2311c38c86d1229e47a470a90388da315c40b08c470cae1c6413c899b067e09cc5c095dd2c5e332c9058c6f1e6a478c3688d7f0e2248fc6c946d184f2215c368923f99ae2eaa368c6571bde1f9c368852700e635ba905d18b21fe38547fa51e39b1e3a6c1e692ca9d3737bc691c7e72a911b4638486d1105531be0ea8f591c2a3c225c0c7431d35266e32b85152dea58d238cc29d13ea2de4350cd212f0d058613d833f02c2144e83b906504523f020b0c2870ae21dac3b387371702144c4f18161235e4a2c8a792831a46141c27e86fb1905058639b8161235245248f1927f00a61b2c32494b510aa50320b0c7370982058464594fd18b2320c27e8c7a82c3130442d88610a0e1c644cd816111321a84b0191aa93c7278c59a885b193e2cea289c73718e22cb428991a92292478c93f80530c9252d442992830d965032289c50109ea31b42898c6e97030a1c2b8876b0ece4cfc8d984c1170226443058b9d18b202328d9d1af2516075c8a74e9b898236025f6ce9b17d92f4eaf78bd2a1bf01ac54150c58d8e5032842c59d2ac13e3640195869dd710fc2a04edd8f9652d276dc10125013a6e74d903301de421274dc0fd01ee3f024d6c05b13591086027842095072a0c7e080f51e113a66665818f121932fe270853e968b2d147fa47ad8f5a373c65f4e059b9a35dc42d8dc49bbf35ec6ba88531af136865be8b7f10a62de2639cc7318e2217463a4d9f98e631c442b8c769a570bf41a0484b84c209744254d178ff617040464ce59eb23e2c1188f0899ab1cfc3a2928e979f2f3c91f4cd3a3a6490c115913498a331447c34b0995f62b0c42d8b08973314245cc4ccb9996605c8ce4ccb99960754862913499973cd40e98f72995f46bc8a781d51f1932161a697b2963f181c706490d921a2c7c92081d3229531f62b98e0c98f341940ea907098a345240ea91a897db3e1c78480f31e31264e4c98f8c978f2f1c93c844d1f092f1e22384491f112e0645c8b4501e62d3e84381d720c92d167f081d7206928a65149288821f043c0934b1f963e243259bcb3722963cd40f29134966f2cdc0ef81e11f112cde92081e31ee52cbe07a80f900cd2ca68ef9145045649c258fc1db03ae44d2541c0f101f63c6253ec0ef1e6926464c88b3694ab42247e0823720c9294611b902e819b103412e80cd039d28a68a5822b23c926464c881d703ba3cd24cad065045641da4c9cf590fca3c624c8d14b1f1207548d549718a923a62486d1ab21fe07848ce46918d22) (ReplayFast.packedGroup 6 0x1102544c191164d2a1660780551af5295e52b8f0694e7061c6224a57a18e3d5a4dbc185181d21ce0c88863830e2c92430cc05017635c2425cb7d1ada13f46bc478d9e023c441158f028dcb08dc81146d1a2d64abc11b90448a7314e4115822920a51a0e8fe855da01608dc88e4539a2fa08c47f6452f81f63f0a066c4ff16e50026004803b8076097c06642a7978e14ba066c03b04c2068c29c81f1188e017406685710aba1b4412a825d0dca0a9c4398def0ed609ec37d833f167602a46f7903301325104275850109fa20dc4258c591bad0a9e2b88539007607c41308c47054e1b940d1878d0ed61be437d86f314e612d404685c108ea1a0ca2c478d807614e40f886d104c2311c15386e5034615c414e87070e061bdc43193d50f1a21842e094590fe61a0c3cc921690c300ec37286d10a7207c414e805d2c3625423c6c1a304c2311c0f897bf0f1a5162425cdaf1b6221546b445398da200ec130825504ba0a9c37281a30ae226dc3b5828104f62fb419f88731096218429c8bed081a577418180992882078c226883720ca2e342608c59174514e637c8538936f1b4401d826104ba1b94a0f8a8313c51b4601d8261034609f462386d100ba03342b8855d04ee0cfc142825504ba0a9c372840d0132510439f8837176a064c6f646d1ac9a09dc19f827d050a00ec130825504ba0a9c37285710da20c0c206809928821cfc41b90df176921ce26c887308dd085e180821690e71c94623843090c7068c03093d51a2d0a9e2b88767054d0e1624c80ac854f21cc2b88657007619ec37281a3070a098462382a7053a1bdc43142a7807615c4439867b070a0a9ca7481f6854f00ec130867b10e615c432b86bd04ee1b940d18c47070a1c6497482a7261e5ca419f825517da5774a2087431173071c5d6487383e600ea3c6c1cb06811b9614386e500761e3412e941e8f1b0a0c372827f0076097412a8279067e1e34b949441013221cc206478d850637bc01d88b90dca311c0d1878d0ae122e613f803b05061c5c13c833f04aa5ca419794628f1b19ec32b87e7292d1b96130803a860726dc784420b806233720b0c4eb0a0235fa01dc16100761c942b8803b02c21b94105880314ae22e4181878d1322527c4864a578d9e093452b8dce9173335c0b043d980223312105c16110061b9401d85710e661cbc66b827f04ce096c132827508de211c105833f0b1216643dc87b301322b7c54295dd17da22e4102946307b20bac6268d0c950b015c29e853f09664ba423d81a7040a3ff4a3182e7150a2a22584d2ff1b5a37142728dd49377054c2f8446f88de26ec42e978893772de442f8bae8e634784857855923d51b96b26816084171b3c0d086631cb1045608a83aa82c300ec13389bb02c230fc01d827d04fe09d44f18b4504160814541420b8e320cfc4f1826504b615c43678061300e082c58481a10aba1b945f687310a7d2c262b8806113c61b3c04c946307b2433caee853f0e621b945848acd10ae2af2372c6e510c52d1661f816104fa09fc4f18adf84122a0a4ddcc3f1bde09f40b0499396ee05ba297d27f1f0e112c93b418fa64243020b0c03b04ce264c14185710a5e063c4c98c3f13760584771420b8b824be410587fa936f3d641148f348cef3fd481a8f0917b640c2105c7af0e6905860b08b4501e219dc4c8808d0b822b7c105933f23964b94bc589b68417082c4c84adf8c162eb43a494349327063c61f803b0ae226ec4c98717132204245a2933f04f2182c19f825b04ca02641ed8d8f0e92266e8f282292295264e38b829d13c60934637418f8a5e30fc2b8803b0d9e195c33a939f04ce1cd497c8433300e09dc13c89e30e2e264c3f38a83031e35cc26d49938ae200ec32b980704f230fc13b89e3049a1b3c33a82671d322e045e789930a06142c56f88628a5f15c401d8c3f1bde0a0c29793c50a32099c4cd8c6f82c203c45a24c51807e4e1a61fc03b0eb215c25e9c15119592e061ff84012715266e2ae8a82807700ec2b882431335278e4f1978716f221645d84b3b9bbe33bc42a885b1b8d2cd600a950690c32cb459d885b166913666d084d910aa21845d84b4f88da010435e8d1f24324fda4c9ce050a02264a4cdc6d50c3f05aca6f8d2889b32edc42d8bae807700ec13e899a881300fc5e9403b8812330401d827f1335046e45f861e8077102401d899b03fa07e4a5887f50ae2093419f855d0cc606840d48cc9260e004c693811b0de61bd4369854109b24c8c0dc903324fe46a4941927717b61cfc05489e293770934ae146a1a44a26ec5634409807610242b8824d04fe570a204c99b00762d3c0fe827d0ae215741268663034237bca0f934d04c616242cc87b30f6e311c20492e92efa4c1c3508c9d26462fb493f92830e7e11ba5a7c281133715c401d824d0da3198c29c4409a79e102228cc6d10a3100ee01d827f13352bce0088023024d02ce059868494fb07045798e1e93c75e1c5d6499b807609f438ed38f1c190a9e6ce86a10bd60a9a38cc79327d51a8638486d31b3911be5bd8bb310c22eb2218d4752699018632f9636807700ec1418060881b452c81a822923c902668a291df045240ba030c03b1dc600ec141840d0076018404c91b3168a10c4237873f22964794114867784ee0cfa237d3dd291510c64c8808d0c164cfc23391cb0417)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4444082111b2e213c304887d071e365469d8055085635dc4e68bcf12da5a346c4421190fa084229cd48725a10a7629c86828423084414e83911689084643e839104222fb414e44d1950a366217fc185180e3034a958c028423213c0ad8391053a208c412881910fa0e3c1c982190c0218241a581f903de0bfc4778bcf0d1a138c0b18ba70dbe389469081851a2e26dc0c28a2317de303460187a50b6a50c434480a90d1e3c4482a8ff920121e24152821126f10bfe1a581f9195e134417f86e9136e17546648dc12daa15a44d98185180e5a3460642ff995e26dc2ae82ff1dde0994b6a946d199206140548c0702423f522aecbc1030a0484606878f21e5134630481630ef64d7426886e9198e15745c0cd791702300a2aeca5f1b8232e465589b72daa099438885390ab9331ea4c8a5f1b8226dcb6a8185180204f46064cb98dbe088c25d8623198d134630084d10baa0bfc13289b71dde5b54a368cc88bab1754a4c44d193b602a47888e2d01ea17c47e284d101d5175652f8dc1136e06146008c050baa3032657c2e113cd318e5de961718c50bfe7ca80fb207d0a761c8815b109e0a7417f8ce9104a206443e838f0726596410c8151072a32444f3815102ce5f7c3bd8257195d279e5bf8b6116fa0e8c4f393f8992308643008ba719723242674c29d104a0e4c6818218997f098c6748cbe85ff0a741c8815b109e209443e83930432340c17f8b7f1b32028460742ff904a0e4c10c8d0305fd347e6bc80a118050bfe1c9821910fa20941ca839102b6213c304825714ae1c6c65c82ff1a3e5db413f8d21ae8e2df268fca57027e42b4b8482311f990bfe2fe8393043221f41c8815b05fe297c5be8b1707462ebc5b887a5025604fc2204d178dd2300a681c25704c6295c674c0fb01ea3efa66ec18517793326a678c02997f3c1c0788f16853b0e3c14e82ad25a20544412881907260864b2c8a1b0dbe0274657c15102ce1c6c0d08043290d32b669b85811a150ea61d4960d1a250b865bb8b7e853b0e3c3008823104a20641c98219053a1a3465c81630e361b7c5d3429d8726086443e882510460e440ad8881109e0de4170829d249e494c3748cad05fe35e43c7829a995b494c7ba8baf01f6407a5d7cb7d0f1e0e8a170cd99175e303a14ecbc1053a4c548fb83a7181a30043c7869304fe498a14ec3a916ee0a744eb829f02420614606968d0f1e0b825bbcb77162d2f0660383a71a6d0ea61d48bc0993b1424349806f113e4fd264dc5b1099130a6980871a982b56348984bc1ac262f8a039cc29182a1a4c49d807304fe2f0264ccc2f1b8650fa64bc18717f9322e5f980a11a9932261d094ac9513061c5444925830e308a491c18718851d4e6458c4482b7056c1e88881109e21f4436838f072608643a989251912248ca0492ce92470e3c1bc8c931ac2248c1f18395072e2e946974923a62a36d4b458ddd1246516c40a827f1935324eb4593152fc625ec48f83e3072a2e949ba497ba64a502468193750f5251344bd8d50991306445db8b6d0b0250245ae49259be231e46ae47538656213c440887d071e1f3c644931510da061c5fe8c4518360e6cb4d82ff124a30fc4d586e909f631ec3a94c8990fa21ca61fc18718491f3e0c38c4085ff0e4c1c788250a56042c25e8cfb04c64c1c655415b8f9e1efc1e88881109e18044118825103221b41c78393043230fc0a8965902b60cd46419315178a5a2c6448c930a9216dc76c8cb9174e39bc36f86210c521c6c21e80d1068a0bfc74b4c938dd20cd43df83d10c0250246494c958b6a5662649c151068a5f7cb848ecb0262049c2f8804319231b7c38d4c898f7e0f446778b8d1a824d046a44c83866a056c0a88393071e1efc1e88601032232443748c830f1e32241d14c918f7e0f446778b8d16c9322665c8ba70dbe2d1438d4c83968a49a20add65902a20e4c1c787bf07a2180419a8c83262a2f146448ed919721a345d38e6f02461b7c31480270e3603440ad82fd068932266449409262a0cd4a38817319221604b7b8de69923354c6298d449913373463c8d4a99070e3c0c88bb516d631e62c08c6fa81205ca61fc88107260e3c4368819104a208c3df83d1109e180463c931501420cb46418c6f1912152465c8e6f0c463a8c61f4c89865a3224645cc3916663072644c7a5171a2fc40a08bf69907213c1e880a1065a4c5443687bf17ba26945fd85b51002514463dc27f0ed931e61c7886d109e182419a8c6f00aa0644639cb27171a2c52637c3350f7e0f446778b8d030e2fca62cc18703222c8a4edc5030dd2276a5c6c39b2a651f3e43687ce93a71e9c09692e08f9f22044278379104620941c7839304322f3c4e9832d14be061c0c88c4d2fc62ed45b783a3171a1e3c34987cf072a0e5c5d28b5e989b297c5a98c1d134a30e429586930f1e5d24a448167097a30c402295d909de4aca5a9c187164d274e1c9838f06f2297c19a819113a65f8c1d1946916c62dac3c786930f9e50245a949d38322061c19a8a5f0b6a1efc1e889d30a5612f467d9307187f1c6c5f6c27f0695274e5918b1516320e6c40084c8924f5a144e9892729c12f463c797e6979f206441186010b6e4ecc3468613095a058c5d34bc7974603c45e84baf830a02845bf4ba38bee3c925c0c055299d2dde1d38b60968b50241a24adf8242) (q (ReplayFast.packedGroup 6 0x2c3d2885105fe298419184fd073a34dc6c481852876547c603858b1afa4b44846848308520e5405b84c7129250249eb8b431a150e760058063071e064409e885105fe0e4c530832309fa01bc3d285fd0b6a10141998c950f1e04844ac8441262e4c12191c0cb0b6a359c69883330f1e04842fb8f691a0e0614a048c0085ff1e942fe8a85053635dc3c781212836358c220812d02563424a048c02827b06441c780ed00c6002c19183932b7e0bfc6c6943b0b7a04f46b742ff8f4a0bfcb7b9409195904f606580a902790c8e031800b0c1233bc69987a5170250ec0a8858b0b6e05f414d839527f227344b68a85279504f603784051e2a52448214063801655cc1c8806282770614620406380164fa4031813d001618545b885b316fa0e743418b750bf610a422f832307462ebc090951516f613bc34981290e1601ac229813b08821e9cb728b5488bf18545b88b7f0f4a54545bd888310a256ca09ec00b27d204f21ecc85f17a104f603183d908be218c42f813d0f79117e1ec806310c6018c22f83230746150c1ec839d0016185409e818716322c7438785fb085215b4b728b1288bf018c1ec845f0a532d4c42a886288bf0e4c10c838f10e60cd44e7421184c64232031c00b00c606441ec839d0646117c7cc850900de06142d98c0d180a175460386930f1e0484108406b926e24e4a0e86a300d513166b788511ad9117e30a96dc87b3002ca1d858b02a205f41d4c26302f501ae03584c4873b002c764406380c604f40c896ce864b0e741d440638016185430b943b0a5214442db85bf064a018c0b9812d032236546b58d811b1215a43d385fb13c90c96005943b0b7e16dc30b85290c2a06446ca8d971ad636242b487a50bfa04843c78441025a31ba191c00b2b7d084656e889f0afe1f4a0adc3330e2221442e5413d80165452098d4bf096d017e02f931280d717242af400b82b6002c09e8323166a4c5403588850726032c1c7886d10fa20940ad884f0c1252440988d1f09a247dc37483250142362c6b68405042213ec6c1851f25490c96427868f18022ccc60341318262056a191c13d071e21b443e888100d622144278d951b2e34ec050858118de302a09ec06b110a21b443e8823001622040ad884f0c12117c69096cf09a2061417f868f0baa16dc9d988ef0d1a1e942338119193a3002005c06b110a056c09e931525e65d3c29585f9001616242df803d25da54dc412838f07264d7409380cb0116008c5758315256e07c4192413d910201ac442815b109e0c8c412887d10da0e3c5e78a5f1b825b3c09e81850d0632ba09ec68f181e2c5c602813d18010c8e52f89b680d721f40c3875f262a0f640ad806b109e0c8c411882510da0e4c4d28c45183a08642da8693138e309c3a986e92e7a24ec61849c790da03b4ba78c4c86471d7c442815b02a2209440c838f1395002e0b383230bda002c662475f90da1d7a3dec18716451d7e3af83d915111d7e43e845f82b626dcb4c80571046206422f942a87b322043de875f262a271c0ad83d9071e209443e839304321f3c5ae973d0a3e52440c38c1b184a370c27d86e925492d760c38b4597fa306c617883518490f663af974f104a0e3c1c9821906562baa191c1670bda0f6419147bd90fa0e4c3af8151138e22140ad882510320e3ca048131259e0d14648475f938e21f440c88231066056c3008b45194a21cc22fc03d0c0226dc2de969914be184c233845f2766049c3bd80230a9e55b43af862b0c6650243de4b45938e21f4a15887294472fc45f98c5317ed271e0ad8a23138e2cd608488ee938f22144e38a23071e0e4c10c8825109e0cb43d28aeb171a028498a87bf17e22fdc6298c8a95d74c540ad852b291233ec0b38c2926ba0814af34a23938e20cc427838f072608641968191139f061c639405b80b6017c79449c7871e20cc3df8151110a056c4e388251032272e1c9940902620d14bd48c9082630544bef81670262608a4e3c15b109e26dca0d8a5f1046209440c8393190608624dbc151136e006c4e349b782a2271c59a800b003201643ae45cb8b6a1e94595878f0b951c8629584bc8d1f21f46064621807a54da265cc99184908460a589ca82b721f426583910422056c44085688997132c98a83910422056c440884f0c0218244118825103221f443683930196288c39085492e7a1a3473792b702c618844e78a85261a1ba43474721a62a1c8428f968b1a3e175437480a12e1e4c746c5981d233d1c8695b86010c12273c54286e92e1e26dc0b1877b0be21b64347c68f0e221c842684a85866635e2511c39110fa20942658211062a14ac97984bd291216242c5810b256e059c52c825f061d273e1998d82936f0514705494b86363422265c3910422132c43e9409256d132e26583910422056c427860910fa26dc69044cb90fa132a41fc31b1a25175e2fe8aea8997132c199821089970e3c1c8815b110236545be8a5f1ada1424108884f06f234f4412886d1b8236646c187110852288c1ca883f139e252c26584c50172175c60690b928123442511cb7d256e2e944dbc1850ba91e265b6858116b91a3e0a28fb28d1331d40508bbc8d070ccc5be45d5866630322b4c3331b29084643682108abb06146064211871e056c1c88881042215746cb884f18f234ea2aec2110722056c4408c0b02b6) (ReplayFast.packedGroup 6 0x58c474149e5845e41824e9c9d31f7608e483549d3846a08cc7e249cf84b6096462349cba30e4b0c11b905a938f10649c1407d81b601f24ddc3fd276a015a060c20101822e1c6278bac935f5ecc9f582ae92f73d04ab349499eca0afc7994925924a35624a3d45f2b591d4e2f98b2a840308043a9494183a201b4bc7493f82ae0dd23a9c7531b5a13f46e2493baff2334244fd48b0312227a49cc4ab084a0b323e1c5c10f8524be3d785c12efd2496aa78d5a92471bdc97393d52f1924860c28bfa913f064c591455f8b52157a431c01719d921861f592488f9b4be458d42cf859e1f320bcc05715ce05e462342db8f3e0b6a066c50b019920d627a8d8090274bec282869714e11f0e3d794448ab7156c42b885d1ac11ef628d93aa8f1340b43e4905a88a71394229475f90a22e32218cc8916ed101e435843083eb03bc203406583ea019218fc449063d110e2728442831f063c584475381da2e623a6c54f13751c8e015982a8d1f165c654468d801649322fdc00b02dd17e640287228beb002cbd54411ace610422bac37b0ae9172e93994288b930b949fd45c783ba497a2d9c6071d1516961188a6a855718e4155457b849a171a2b6c4a1125d00b60ee802c8ad30dec53440e381d2015c0714221902608822adcd5f10a6357201dc84f007514a643588270df21bcc7d344f990ae303a265c4f916e1131e561885d159112a60c38c20890706540c48c0e88ab403c11b912087b3064c5aa439da20246e411b8ff686fb16ec3f9413d8312288209cc5070a02358a031ce0d00170e4400595bf00c501ce1a292b70e35018e039839304320e3c09c800b00c604f47cc952706fa0f642418a61073a2df46c58d6d1b2a55e409084fb0dd23d4c6c1439d825629842ff80bb06660e7425495790c2e5d9c09484e3072a1c2c22a8d7d1ace34dc9c689492dca4f5c4e98d0a88ab0ccc2da812b0bfe04843c78c9512b24c5c22a84050d264edc22044558bee34c47b4845489530ccc5b883a3175e13ec34985f702425a542bd9466873b0ccc5bd8d89073a35acabc878f088236043e18af089072c5c6058c0d180e4c54abc878f180230143498af087b3549c5b98c031af20a6c54293150bfe04ac090878f1ac611043d390ca86fb549c1ec81850152302c6068c070a061ba42da81210f1e12a465d8483287904f60398393043204e403195270c121ff4ba0941b1f3204f45b88b7316ea2c5c1d18d21175e2df4095837d15e104f61ec80a9030a0f646028c01181a301c55b84eb0b6604f21ecc185180501ce00595bf00e504f63c792fc80e706442638f99030e002c09c813d06f2018c1c9821907b2549c26583a3186e30d4abc85b510be1ba403944cb8016018c09c95270726086409e837907b20cac09086172ece04a427183950e1614a4abc8c5f0dd2132c4908947134e0f8c3a6885f18362aac6174529964a2c64591885f1665132e2fb89410d46325426543d9aa4e0a6c49293e92ece0e540c3832b184a0f64608413d8272018ca93800b0ffa5d041d1813d1f32200c0c38543164a2c7458c878f192a17ec214855b12aa234c385973f16250df63e1837c898f002c53044a7830a2dc222fc1911631114e20285a5085226ba221c4050bee114a1cec1211b110c8e7748ef9094238d209cc00b27d204e217fc5a900de2f1a0d9c1d71ea904f60c38b1a8273018c00581b302720e3c1c8813d262a4ff4a1d95792b7e162c17f8cef1bd20c8c6da42ff85fe362c42c8de485ff0e7498a812105fe216426284431b050bfe98a8d95030e5f7c17f439d9af221646e5413d8016018c09e81b3072204e45cb8b7d1b6e506c5c593c91b6e048429489830c2e50ec4aa851d0b1650742fa8ba0864704846f884431bb904e6005837900c606cc191931527fa50ecabc95bf0b16185c271838f07260e4410c813919de37a46ee8db51be20484a134139a62a0e7409c8d8b1b5637946e988351aa904e698a839d0242117c374813913062a544aa84831b06061c4bd8b4482734c546b68139030e324c5a2445f9b2a5f7c3e74453885224fa1cecd791b9630fc1958c92864704f40d98bb7071e0e443c48b7d030e502459241b3872204f4031800b06460e3c1c9821903660e7498a93fd2af256fc2298cef08be36346cb8d6f1b0a0484221445f90be248a229c7a510aa21446058d891aee35ac6c0812b0f1e0df21cec00b00c604f4191838f072608640d995bf073a2c9c0c38b7e873b0e8c2fe87a510aa2c5c5d7868314c204ac090844116e106ce0d9931527fa55e4adf80a1073a33bc3a98c42873b0e744308c0702b6302a1cec7a506562e3451141b38c125d1cadf85b506660e8c5a981210f1e1e94bed81b28647002ca1d81510b1605ec06b800b2876162c0a8817b016e05f41ca85bd00c616dc2d08617027a0de41d1838f064633bc5bf8b6f065a17dc090878f0aea50245af432387460c8c42a885116e62dc45bd8c950a3a25546f18b7486470c8c34189e686470e8c0d9952b074506ce0d98b6485ff2d14620413d8722002cadf8191027a002c5308d6d00de03b4031884b1af2362c2d484050726032c09080a913062e8c4ac8d831286129c3748d051b2904f600595bf0b6a0644031800b027a35ec6c68333192a04844ac931714c235bc03784fd080a4c145ea413d83220e4c09e838f00c6))) (q (ReplayFast.packedGroup 6 0x21488681ab0521021655081a50342068c3188629056e0afc887911321f20bb453a83390676290455286bb0d2a4462036c1a5034e0dbc13b82190342004400c828304fa27b452081ab010a01b479a429184fa29020cbc277043206940d081a71ffa065c13b821906fe06940d3836f0342008c00883551dda45141f982c5004a3bcc869419784ee08641bf81a50342008c00881a72392444415c82c523a642bc1f98e3d1de600ea0bcc80906b9051e00595168163181440185490a4a1e64bd08d0f26920e4c216408792a2032a02bc8b526720a22012c03b24e90086119911880370e2c065401380420a0c009801b0c1214ca010c01300360094b204013803600944de801300ae596c9ee8a9115a2160453d813725b2333a00dc025137a004c00d965b010e2c1454f83bd157d006e012801b14620a4455f401b804a006c00980210ea2051cbdc4025937a006c0108057032a009454f894d0ea2021c5518a971a36287a012c01b066a16d40ca801300ae10040c88187004a596cb2c87ff010e282c58293bf050e0e6c56b84c915f9021e01083fd0b6e15f4b2440258042015c518973d13c1006e010851b07fa006c58085b72c92051c565857d1371006e28d801b032a2b2a00dc51b00365934586401b8a3626f4553802515164d3c00d40258026160200dc2911471004e0bc851b004a26f4553801304ee1ae410c4013804a146c317863d0c72189c31a8179244a2c1c02b801308020ffc00d8acb01620cac290892915da25f43dc8a15010e0d1465f4179909e05e2012c84f004a05e6adf8020828f56d401040258a3618d431c863d0c5e189c91280250d422bf4429964d1615009602b84010c72152c31e83ff0c4e009405888030a421c7c4be81790a65009602b872724a209dc009862707224dac35f40218042065c0128147030a27e20a3c1870043065c4de8021028e14b428d8a39144a28b450f842f1479065e1c889bd04fa146c31c86270f3e5524009862704ee06d431c83f31c89009614189bb004214b4574819680435e8c00d8025137a0084009963b01960544b2c852d00ae180c20086390a96189c0b581672d6e523c40e92cd0566572cbb582c71395051e2d183f70a5a596c0a389bb032f192c19b41479006015c301854b080217c4b2d85a307ee004c00d8197028e5c52325c64b01422742325c51b031228e219bc51b16020cdc51845a38a365d5c2fa43f78a360fda296c5a3109e015ca8f864b0162596c2d1864b0162015c296819715cd02c628d80b08c970a142d1c84f0a36015c2d1864b15c626f4a7c8aa301961ad435086b987220dfc01d46b59d92015a325c62f0c7a18e43138635244a015c427864b1d92146c572885f1565192e02b800b0c6a189c13b86170a221c242d5d5e11611168e427851b00ae18d431c863d0c5e189c24c85a3244a002c56086b92af2192c2d582770e1215c2325c62f0c7a18e43138635244a015c42795790a36217c4fe45ab8026006c043851b07fa2b2c55d8aaf13f21a4c2028cde8b4712642d1884f00ae2bf457b8ac115b21014313862f0a361ae4583884f00ae0ff4009801b2af22844043806f1f361ad413e8191158d168e427851b0c6a18e431e862f0c4e182491286a1160e09dc429870926562c2a28dc0570c6a18e431e862f0c4e192c5888b190a36489457e885b11862c2a28dc3fd2396204c2d1851b11fe26ec325829b15ee2b542d589748a3723fc02b83fd08020ffc28d949b02063a3a409c5a316222a622d1c5a3162226f454f8b19165623fc4dd864b002618d401280210c4e006c4098b0504fe09e44e7826507365d2c06587091955204e46180568b4715444d58b2b0e1623fc4dd864b0be6168c5698ae3102609fc52445a38b4615444d5864b12ea2b640909318935723fc4dd805700261004589497596561c2c47f95bb09fe25d44d596cd166709e40654b19acca2d3458c8aba965723fc9288107188d2c66b32862f0c7a18e458886270c6a192c563922511fe26ec5598abf00ae004c200855102424c645578b138b82526c08195a096232ba447f464b91fe0ffc325805691ff3e64b328b1111fe27e2588d6650322336a35fc76b0d7d14ceb33853313c12c26005816a918b0e4c06546bf939e094a0cbc6bf13c2065c51846bf8d7e231257ac3df00752b9e4fc8af5157d1a8631a86390c7a18bc31386a08ba734dc69884051a650a560ba93d284a7094c63080cb819608662e9829504322b9c0c98b5095cf5e5c57345d38ba62b9e5738219032a60a2575c07d02152b9e14a9815043129de30297268a4b200c4348524852b0a54065c0cb032a08623ebc7a527b50cfe1df8a771f510a5619f829505064d3c3eb8b10852b537c14a47d78326086214ac2190fae2b9c3eb8833067e0a545e547d78fae08641c88aeb167e06349c78bcc95d720cc10c829503122f32573cb3d031a4f745e5433f8312086610c833e95bb563407182ac956f002c9c7433f867e2f640c3980f01950cfe19f8b4b0ba7174c14a433f867e03b4be4433f867e4d3cc12433f994e537c65a833f0b0233d4bcb9824956b2f14bc84aab80165f62235c45b08d6167a34dc1db0d352a165668ab50e222b0a1bac37505e64e4a538cfb103aa4702535c7bb0c5a0c44187835f051106e668e91b726de06e2534c1dd1fb1288e70b963893cf) (q (ReplayFast.packedGroup 6 0xd02200c37f2a750fde1f583e704ee0fdc10c43ffa23a08cc80543f787ee0ff61fe822727510ff68a9822d1fe10f661ec91531fe208e48c043d987b21bb494943d9846a0f621fbc3eb07ce09dc10c900f224208cc98d43d98466415a1ded16d0466411a1c9c393077a483c1649268877b0e4c16a82bb24650e8687a82bb24690e76225824e872743cc85f82bd21990a56337829486bb116c4b842ef8bc6059a173c2e721250bb6137911e85cf42841188fc684df45fc1188fee838f09bc0e382e709d613d46e242e7917209beb54826f09e613dc5c9426fad522e3c2858db8838f37540e385011b7509a6a1d826f12f5065e005882a81af004c3e18998816347749358231205901b600980110722054407480dd0c0e5024ac68c1525a20eac2c585910b3a02c403685f9032e035c9a488270045035e009958d28120eac0cb860701ba03a406b81510022305496885910b3a02c4036817f0b36162c1c980cb07220b9c0b3800b008609a49ce871a85cf17ac414839301960e4417782e705da4c8c0b3803d28410bbe0098011001614f429f84ad091a059c4cc803d0d4e5f02173c2e705db530c25e42e789aa059c0218cab2b9627ac14e83db106e505c1508d12832f004c30380dd01d2035c0a894090022305496885910b3a02c403687bf0726032c1c8800b10f620940cb83410fda07440b38043007a011465595cb2b26097c178853f2ee20a74991888b00ce0e74b0782ed0ce623a40b9896b0da21ce496f869e832f065c134c167008632acae583d705ce0f64686419782ce010c38d406d8726032c1c892b7068a09a40cb882500d9065e2f58847032d09a61c980cb0722209c03641978bd60e4c06583910016502c4148def2692477424b870102ce40b496681798452450a058d2d10b3a16442c5839301960e440a886071436523c4038805103a2064011806d82ce010c0394023802600445ad401f8dbe09a4a028a1a8033004c8e587990b7600442ce8137282204543cd87f3068217e435494d1297100460cb806d0742008c55c80191442007c53c8179151e0a840088ac9034e2bcc18d8121216e0d040bf8a79151e2b342c0885705022b0a011c06d0742065c0bc8a8f003e29e40088ac90f3250a40588acd0b02008c427885706f20dfc5618831027b1bf406540b180da0e840088ac90b761e6400f88710161008e096831b02320a8430481a50342069c3d483a50b020bbc01d885712160e4c56189011226032cae582df06b208a4305876b2029007e1d0806d00222b243d881a3034e00645108137078e0c4a00cc189032d00461d0819700da04f41d0806d032e0ef41d08019002201b40cb801f03125c545108179151e0ccc3df81a50342069cbd180cb25de29e41a282a11d4a448c8e3822b241e209449c401f874201b40bc8a8f032e1e141fb813d002601b41d08333032e16b43df863b0c6e008c008801f0c520d7456687a5100253c444a89b3264a20ec1ca81cd2fae0d2c1408a8487ef1e1403683a10666065c2d687bf034a069c53c834514b60a848e389b3242a2424411952506a2481a1dec7bf10a6131ca2a8acc874306540cb438ba91a032a19dd7a3019502c643494290a4a058c058433990061eb216dc1dd1e5d05e61c7817884f348d41639180832f0b6c0cb827906762a0419c835d8f72068c0d383cb026e0c4a19dc2db067601b413c880306ba2a740cb83f70656069c17282a10716032c1c98345240d0e2e16d806d04f2200c1ae8a9d05420b9419d8197065606840d3838b149a0d0c537438b95fe1e9c54e839706560a0457d885f2d36247c4848b42867709e40cb82db030e05fc51742db84f221b416d85f485233bc4065419780da065c4fa8abd04f206140368023002228840a3886d1de5065e0368abd032e2adc510419780da2af413c80110d1a065c5588989109e0a420cbc00b032e05aa13cc06d07160cec55b800b02f209e21ccc76b04a509e65108a8f04f206144fa4279801618dc0d080110c521a3413c828704fe2ac406587091586290c1bf81ab0dd245321c5c33b07160e6455b8187001606840d383bd146621640bc8a1d074228dc43e97c527b21e6457943bd91024ff40c889dc874321541bd8926873301b419d8ab71476061c566438b8676002c03681a5034e0e541b7838b159a2aa42b48399151a2e9451d438b834a069c19d800b072a0dbc036838b151e0e941d38a79281228821c5c1a5034e002c1ca836f07420e7c1cd8a1d281229d219dc06d157a2c0c19d806d157a0cac58183bd07ee0e2c1fe891b07c50ff655e8b0310b22bec0c88287140d0e2e036838b15790fde1bc837b02f22a721dec7ff10022a741aec38f06b90e2e5408191030e281c76a8a2e86770e841cf839b145e2a041e08a9c8673061c517433794565744853429180aa2b220cbc00b05b64f7a036c39100da06840d383eb07d212ac16d827704320fa41f58197034a06840d382911ff90b6e31d86291f32293a148c1a503420adc15f910f045a3f7a0cbc1a1034e00ec8a9921f05720fa4430406d850a01b2042c2bf1fb501b61a781a5034e0dbc13b82190342065c5548aa100da0214116822705220adc16d8a9d10ae3fc41f98fde85b718ec0d08023002218a40d38885111256d477982da852309dc10c81a50342069c7fe408584ee08640d281a1034e) (ReplayFast.packedGroup 6 0x5c0406545478a8e032a13bc27701951a461128690947f0894a6b461f844a187a51ecf8d019528ee11293b094734db4065438d871a032a064c0c9019528deac380ca946708947d149c3844a270a518c2251c0528be1129780945b089487e457b8af6032a515d7bb0195289611290dc944308947b54a1f844a3a8a50ec2251e1d28661129722942b089450c4a11844a316a505c2252ed927f6112936082cb08940b249f9844a2d024f6c225300d27ae112944a93c308945c849d1844a4dfa4e7c225280926f61129682937708949c449b9844a55ba4d5c2252ca1204640880ca933f0894b624965844a5af24b0c2252c75248611295ce92370894ae1409b844a026a47fc2252aa9234611292cc912f08949a146df844a1b7a403c22526751f4e11293328d731ae406546f78dee032a126c24d01951f3e112936a8497092c0654367844a0d9a122c245019508fe11f80ca8487090c065421d843a032a120c24101951db6112937c836b08940da428d851a032a13dc27b0195088e11282228e0b1c1406547038e06032a145c28b019509d613a80ca8e0f1c1c065464b900a206c4cf442da94616dc00594290f32472c90984c3032e20c402288070966538c47f842c8aaf04dcb7845559236032a261c00b286e1e74b244451827600940a58451109e4fa455b8c4118162154621445188a2061c6cb445188a22dec42a8f991765114642793e915564c54adf9579109e185c271800b161205bcaf081190dc6114442a8dcb1b6637947a98dd888a335dc6b58d811ea636220a5c0251f32052a067c0cf1d39052e09d802502962dec0058187271e2c8a0a5c0250276052c6ca8ab70f9d052e005938f01424c540058c0b066a302ca6f827f17f60d2c3b686c106f6490209dc0251112192c005938f029604ec5d9414b804a002c32594df271e052c4908b6a82971144012814b0986002c32595b52ace49649c785a1176a0e8c59185430f4a17f40128055025610ac5ca89cd0a224f8c4b0445188a20092261c88514c2192c2288b88829700940a58451830a26aa0a5c9ab2ace49642d08583110a2984ada88890c9609dc3008bb517660e8c5c487a50256150c22894b7172a2dac2fb880102960e9c26189551929130e2ff8885119e4c942ed81771082120405b870b04d111462a1812b0f4a17fc271851129be2e7c5b58429280620040a583a712c2225c4d9893711a227340bb8841098625942aa87d30f96110409f855708a11f4ebf287d28aab15545a349abaace138c92c85a1110a2984ada88890c962adc5918c43188230d460c87a506661e3c090806f04fa1db4c0f43ad8076492218ec03b23d908661c882771012055cbd2942d272624fcab783ac804b0c7413b8219072226ac6ab837f13724f741a78c3b1bda0e9c01283f304fa24a477649b9863a0e444d5831d04ee08646ab837f07d600224d5d5290639267e38188fe863b363ca3e831d06752666b3c80ca863b0c744cf899893270e7cac5431d863a267c9c78c3a863b264c0b98d570542363c18b8379133e30ec0a8812d063a37b43d492e3121624040c88bad02ce046416f827f19b10c766c781731326355c1cb8225062e267c61d817f079a37ac1a2831d084a5ecc9998faa9327267c61d8d8f078655ec4c9499f830e363a4ccd4091875264e0c88bac931b5dd4065497d91161fe24bdcd6b030e30624bac971044a05bcb5b968292e308944c9476590fe1d924a8c2770c3d2536b91923a928f1b0430a96c49277319c3ae4929872218d2217c42f221a447c15e910e924f08a427a4925a02208a4891492380764a4a009c01314ed0cfe009833e923f004c55a45478026151a48dc013128d2426009893a91ff004c49140e18026038246dc013278514a60098528880f004c203475d80261d72461c0131a3122e60099208911f004c4c640c9802603222e5c0130b95222e00993d490eb004c661480b8026202a438c01328ad218600994d0819f004c06748538026521a407c013101d211e00993e682bf004c0af4077802601da409c0132be1204600996da8dcf004c37347c38026267a357c0130d5d044600981108f37004cbc840d1802603423a8c01327d91cae009872a8e53004c394471f8026517a384c01313311bf600993ce839b004c0e646ed80264c0a368c01310211afe00992e88d73004c973463f802618fa013c013004d1ad613b821907e2115643a976b04561152350c16f2712223a346c3fd23da403c11991208c9722245558a3f2b6a002c13b95708c7b08e489e910503b23cfa31dc2350c763df40e98f508c77077c0ea91a08c7318e411a8f1103be409a31ccf011fb207647ef455b8ab6249231bc63722ea089c8fc4637846a08bc88c463584ee535a318c1db1fb118be0f081d71fe518a631481e1257d18a687f81db2269189e43f97ce877b236c1de823504723f9a198c59b0b16520a18cc319066234422d6c23504723f7a2d1c25b04a515f61978c5c8ad3537c49c454b9d1a35a46bf84ef1b1d14e6199832b18e914ceb7990cf16f114b62908e611d9e0b1c75545218a42429473e452185720b4c75c451b8ca20c7a27ac4f520560b1c80844f585720b4c80c44d5802614e2264d1870452416a263d05122f608a48fd44ad938a539a246c5850b2a1fda217c42f23b60ae48e7442f85a60b1c8e343ef87de)))) (q (q (ReplayFast.packedGroup 6 0x444c11a91ee8c7318e431d863c931b26ec0b7497d8c5618cc5a2467d8cfa070a059c7af01652506008897c8faf21543eb46d181da25021bac80906e91ad60fc86348b97214464d45c78062171a272c6b504a50efe2728f5286e723144c642f98de6172a122ca4904890aa617c952084430efcbb186d106e60884154863e834f069c3be863e967f1bb42f846918e4a1a4251cc277147115d618b85748b971e642e54b1b9636215444093fd110e2cfa5a2c87116831c7c4164b1b832222049fe93c9030e2204b3e888727fa2adc58d952b16492cfe55b8872967b00443bd875c8823069431586330daa104259ac76904a5017e245805e9657581c4c24b23888e11347ad82271e71218e6698863221e08d48ec4863844e08bc89e4727a61e218c74e407180e236f228ec51d0e4e0964b704b1998d613f46364b13aa9618fa588c6cb012e086a586c31b02e52c2e75a82bb1ca52c1e85a82bb23a12c1680d82bb1fad2c0e496820a928b1b7c2f84553983e361a294c1ff1465148649382bd0aa60c546668521196e251429486df1946095c12a8803156a457418583248a53249c15e8553062a10bc294826e928b0e3c65b46d9899e1b62493ccb70722249c5828b03160e2c2c18a8ccd007a25142e085bb26ba09fc045494596062c1c08185531616249c58689451e8d2c36195831506360cbc5f18bbd041227024a2c287062a2514be94b0b961614e61978538961709fc583ccb7124e002c7068b05996e0c54666816325de2ad42be95cb05022512581c553028a3cc2580c65b169d249e4628cb68aa732dc462838985720b4c2908cb7062a2b8c4938237239e48cc36a8257104a207c9138ea5143e096c12a8389283e48dc185919905d6154a57fcaff05a60ae475d4aff9cfe0af472f4529928a296c255800b104a3a9400885290df62cec4628ae301520a1c26c4ae389ea2b8a4a2c4ab104a3a9440f800b0a5a33340088aff0cae058c5808def0c0a251470393490c7d2c0632b8011091a17e49a4888b0d5e18fc3fb867b2e3a15f257fc4ab104a3a9400587f51bde5b7c95b4afd9da20b1c7314afba24612ac46281ab202224948e3825904b641ec908825501e6024c26091910263014c67840af81fe02ba02fc13100b2017a57bc72b079d2bce7358eb305723b12576cdfd1d3d2ba67588ec3057239a2573c03d0f852b9609b811495c73f7415e8fee86e3111c01b864706e12b6625f917b0e6e3d14015844d06e245a42b0950d25b90dc624e837095af1bf4bcf45578c0e155a299c2c71e09143e299850e95ab209c412833695a7448485a82dd24092b464e28ad09517160c5454ad19d7a3a041638efc959b3ccc79082dd1f012b2e27d8d68959327142964ac79d7e3a0c1638efe86c70d8cab44ac180921bb255fc6072cad0d7e1af83ce95732ae484e917105aa44e255ccab921da0b4c8644ab985a20b7492e48dfa0920b1c80a450b85f60d0219bc3372266142c91c4835864a0f3c950915f058e48a22a5d3f30a8114ce299915d0592449a299c2dd058a489a287d0bb21360b1c87144f789ee45c489482c9213913de27b922d058a43b2285c2dd2185056630389c5075600740ac95af2d1113de16382dd2179106e00885b90836103c46f94950246038c3ae44cb990e140426540cd89ee033429944f789ee2de4281802489ef140427f8b7a819b142c27b850f019a35da27bc4f7106a2dea285c0251aea143c27b450580162f0c0c38c7089ef14146bf84f716f1141628584f316e913a600585050a962ae42748aba8a97503c2798d708a0b0094a078d7689db002c2a581870a0a009460c84ed185914160058505157613bc60b45058a0a13cc6094abb801630ac0c38d7e9573002c61081871ae92abe0058b21030e2de2510c36114412a8e0058aa3030e2aba551caa3032a30ec3748c20956b096412b82ac9567442484882c921f5037678e8f30803f0e3c15680dd003e01b2558c00b07223832557caa50dd22a9e0c48024954b06246ba4aa398061ba46054a9d832a30ca54cca99223208dc8034a99845608c47f445c9a3ae4984118902481375b7c54e8827118a0e3c4018605030e0f44005809b154e2a642e49591068a3b4c50f80b095332a646df45c9953a026c1c78aa30f2a061c1e8800b068a17240ca8be681372a741c78827118a200c04d8aa5155d026e1e6809a955f0f440394aa582a223fc0b34a9d900600444148aa507a2002c70696df100620a4462838f07762a7413f891a953b0f441a2818700162a747524aa98efe52f2553c317065a2faa552c1510b67200c1e694a91186507c38085b29547061c0058aa1832a2fe254fd1d1058e481254ed2d31533065442f8c3a952f23fc22a4a91a38a442c163919a951b282c48d846914e92a2e41387f2950b11a425d409b82a2181c36f85f10b22163c04d818095032f5c4f087f48837049420d4a7b8bf2008a53cc809071e24fa1e1c0fb1fcd05760ae83c32a5d25d64ba827694ef282c0b34a75a94e12ea537c6850c7d296e3b387690fe9171e323844b0b8d293e80d8fd70592416a526d1f5208608a48b446b98f561ebc38f86b9105d21f61c0837f1a75192e1398a1d048510b643e842c8197192c065494daebe032a112c2251299251e1128946949308947d6401f844a007a350c2250d41290e1128ede9483) (q (ReplayFast.packedGroup 6 0x362c6f08b1b1bd10c3e3298e271c5a126c71442cb85960e1a0b4c38702d20b2e4dd824c8563184c70641698a92153cb89816905960c3c33e854907fa4d8c2a6854f0b1e16441258b491a4a0ac40e08311046207ac7138e0f13a2156471842cb861e15241fe93630a9e0b2c361942d1f490c3e33e830f1d963ad418d824b16160af447f8ef486370c3c75a85e91dae0c6c0e0816d0cfa3b2c11f88ff057a18c218dced71d6a19f4765854907fa4d8c77385e5097617a42f3820f0b4a0d4c1bb827707ba174a187c5e7061e07ac12a81c107ee0c6c12a81c103d605a41fbc24b14162f5c1188484861f0b2c187431baec220ba187c5e907ee17942a483fd26c612ec23b867d0b1e164418789e106360484724431b86361c64090854907fa4d8c7278e511bea12842258d148e330484707467d919207e412585e914ed16962d28ed70462387a318ce3104723bd21fec8c907fa18be23488c48b4b08bc1168e2c8ab700dc25085a514fd12167078e31059238621fec5e907fa2d9c0b543fd87fa010c2c6858308f607f4bdb43fd8b1a160c1fe847b13c211de125816887fb17a41fbcb6702d90ebeb8e84770b362ea215bc0850dea09dc15b860912a25fa41d7827d14910ebe1fb827700425934132813b0e7e0ffa15bd64d075e208404286f504ee0adc38c96d904460c742ad863a856f021437a82772db2088c31d94011ffa0adc1fac485045a2d421dcc2271c210ece437911304661f321d7c05d2a9102161c8862f010909a6a88942d02da17a450e42198ce619f2042c39100ba09dc0b7808511fe5522042c05d04ee0a140b593df0cbe524c04288892b7e5642042c28304ee017418e828502d64f7c32f89ed07fe4e3c04280210e7e227a042c277050a01740b593df0cbe27b4134863b2ea20c740b78219116a3ff4042860b2bba36744e1826307ea081c318408584ee017418e83ff0432009439f8743004257742a08471010a0ebc1bf8b68875f08cc07d8f2e84d30ff402e82772ea205bc141828507720ebc1d9826504c626e415a82691ffa18ec1a9953a87fb017413b83fd02de0fd4998886f05060a1413e89b913864e3c1a7816b05124f7c7fe865f0c620d544f680212a760ffc39f8609027521be04c822d0f99218e4318229045a4262431d0af0466424a3e6c0992006089c7f147c795c613d47ef47bb9d023a0c2f84765948e1d948c387cb22f11d963e487c722f51a168918e5f124d0ffea2083ff045a1a1218ec3fd168a4484119831c8d0b089c7f6463b80ba00222adc37f0ab518d679e82271ebd18c63f38c8e8c531eecbbc86848c4f0f3c19284250afa3eaa279c021166e13cc0f0822716a113ce279822d090a079478044f396a207947974485968e40721f9d159207e08cc93843f18e8e1d045a643eb889a112482043b5a48608c480e41a3a7ba54ea07cc16f2d6e23fc41740bd89c6071c98780c080bb3124442827d050657cc31a83b500ba09f4141828507d60fcc1f88277017a21fc437889f0c6e121431391bb0d8218c431484f301f205d40d184ff164118de12c825289e7138c987862901f205d42794631a36a45640e9924e8c5341fc83581d320e513ce58e84f31641189e242873d0dd2189c31481a3229e08e47f641a384b6099c31d8637034619d43608c6501f205d43e687348c5308ac11a81d3235e096c8c5462790c6189c12d82352489189e431825b227d12163a3876504b625d443140bd84fa0a1413b848513ca1214313828300ba09f41f583f307e209dc97c887f10424f1497a80bd0802332a05ec28304fa09dc63395f504e6286405e9564890b0a0c02e83f307e209dc4868401a9be10021dac63104ee0fc413e8485076a265402e828307e6008431488851dc52656242827d07e209dc32b845d1329279643f899e88bb11740da49958c620a1413e848507d60fcc1f8887f104229e43e88e448c6312141f8862f94aa09da313c27d0c4d18a6314862f046608b45a881db21f118be5a3862f0c61121631a84848f8b490c0ed91ac8c6b09f41f88634890b21fc2424765932a44f40eb91a0890b22143b2825904b6017413e8283050a0fac1f983f104ee1f1424282ad2be51f16141828507d61f12242c3bd081a265497584850c7126560ed81e1220a1ce4883497583b60784882463b8c762ca20d1d079132a08d40d147c5855a227a02ec3f112ea017412a876587e2094a0d1c9e520f104d69448f8b03ca490a02ec3f1026a01740d181cf82de05ac01e86ec826b097c1f581350cf60ab40e7413587d609f412f81350eca073e1f881cf04be2a0c12a827d05060fac1f982770f8a0ed61da816e8f8b026459b8b0f02ea144a1dac663008606d20e7c8850f8904d61da8181026a073a3e2c2830f8a09541f5827714f210023e2c25f07d60ab22d6c5ad200e08e48fc45ad845e08b4826440d8b5a5122010c40d004208b43e24b51a21e3ffc11991d2969f197c4fc4b4da0a64a3c119917c945314ec99183bc91833ef47dd82271f811f161138fe88c6f18dc51447898f12413c81287c720a11e263c487c511812d2e00593df161116b62d69027046644f25a3cfff044e3f7a5a2c3fd201d29267cc8a490d81295636a861e8c7318e46654a49a62a16f492c92f68043008480349d393a6295231ec4e70eda003c9dc463b8c7608bc11391588c77) (ReplayFast.packedGroup 6 0x4247f3415d84de1f2433781db0d3657dc4c2815d1f7506b633781db04a6190c1f384e51fc61d143e582eb16561a6a0d1c22b04a619bc0ed86c903463eec1338263053a3f8c17581bd11d22474476882308a9068e0ed822b0c86014c4118ff10e8a3b720a7c2530456053c3e587c908aa208c137414f829e08ac0f88fd90cde074436486430d3657dc4c28fbb26ee4d6c0ae94b5037a001417282e904363214ae5415d80b2004413787c705aa3f1c01e8113004e02449ad9377037a086c172834d0849053e11581f11fb219bc0e882530016384451186430e6e1d1c3a287391fce115414e810904ce3eec99788e912d62064411826f0f920b5434f8fc7087e328c267853e823b1c6c2e480a7023a295c5b3814f1ffe08bc80e414f846208e48e9411d814e047438d814f02ba08c48c4825f0dc241d20aecff31ffe07ac4e88a0b0eda139c8158fcd0c4a003c16486cd04be404449582611f7e0acc9ad9029069a2c420a7c0a726f6047638d811d046208e48ea862f23a5047638d90211ffe18bc11783b4814f1c6c8ec9027033a08b49218b670c5e295c92a844b0c8e053c9348bd711fe07440f590cd2342013c15288e1014e24b408e820a829f08b4921862f24aa191c3c2814f14161db427390cd0726189400786cd056618f4495834d05ca4ddc9ad98012342097c130907f1622499a0a7c44b03a207ac8d0866f029a1a7c3c7820b300624aa0a6c44b130e262c49688ab2f3202a4210412f825e053472382d71cb9053616082bf1c8504be7578e65058a392a035c06b1c1904ae0d88e0c80d74e3c028c38f00d601440958391032a2d52095c12b00321602095c051032a0e445b040e3ad421f5a035d409072201440358195162d01ae0c48051801600641c78b6907222abca04858116b10066419812f109e01ac09584d913c6006442d8a05140e038c5ac839f029a00ec55788c5071e54fc18b8b69029e01441d1414f85f21e64414888f04c61d42028c8010f5216a409685cd00a105360a6837b16d105361c0838c81c704ac00c883300d6278c42780e3071e0e341c0803a81c701ac095801910b62da41bd803b155e05449778aae803301ac0958b7913ea20cc4f184d9109e053445c82f90f3250a48e58829008a06242f78b170032048c071817a829b01ac4fa88330256278c26c884f074604840a6814f02ba1cb43fa8b2d0d561a94197871f034620a20aec14f00d60e8c0958b790be616bc4278785104e0574bd288c516c206b4a048b54835b0484536415d80d604ac706414f80d604ac38e414d80d60e8c090812b16f217cc2d789f51066278c26c884f029a1e143c987970312157c58b895d120e053c01d897d04f60dfc5b083c102a23cec30f9392829f0c541bc88c5071e55741718b61054206ac5aa833d16590536427806b025620cc26c89e30746048418a815d03460de45bc85f30b5e27cc09793d1105223145b087ff0bde062458b805125de2d52028c1210a8617f43d483a5054204b47b48b43272e1e443c5890b121e4f5c0a6814f1202244c23f8935139a0b7c1ac94cb108206b436580510ce250520d1cb7913ea1b8c37c86fb0de6207c5b9888b18aa2dc42658a9511463834240942302a21434359415d909e00ec418813d06fe4f445b0412b9f321824419815d025611420aec06b10b221445be412b963601ac55b8b1702562df43d2941b16e217f41998be907462ebc56f406b84ee213c0358889072200ec0ae97a506fe068a0aec06b0722222401d8277010a1bec1bf94df16d6215c5b4406b909e20cc14285190c12559c228885102ba14445d08711109e14645308b8b2ace1824228815d0a222e84214943b09c656d41d185a107222c242fd93df02321e14035827d102a5fea0aec391010a16aa097c15d031204ba0aec15d13ee0654097415da7ba277a097ca09025e3e64509412f941204bc4fb830d142e21542fe82cb13d21e9c190800b0a8a0fec09685b50bae258c4f7891113260a7c0c3815d13bd0c3616587bf1412002c4ec85f510da2a1c32f880f13de282409789f710da27a40058345135e0dec3b042cb825e27dc0c3940913bd04be50483f90a8a0fec09789e911124d3c50989df050a17fc50788852ace0edc53084e30b6a285c4fd812b0f4a1a4caba412f94120fe42a283fb1112284c1428a0f2b6a0e8c2d3812f142e4f1c43c89df14c2185c2ff88d313f6138c49b830c825f28244448a132b6a0e8c2d38285141e1e9c2a283fb0bfa214416589df025e01544af8a011366297c38989fa859722245098285141e2144ada83a30b4e15141fd8cff0bae27ba0b4c169072223220b4c1690bd22c220b4c54907fa4d8c33e816905960c442f284bb05360c3c2ee858d0b1e16442c185410a6e0364270831b0cea3a4a18dc5e90b22160c2c6858f0bba0ff42a49363059605a42f284bb05360c3c33e83110a82036429b84e106360c8c3fc882302d50c8e33e82cb02d215242f283fd26c612ec14d83110b1a0c3c29b85830b1e16442ee854101b2138418d873311190c6e1fe854926c60c3c2f284bb0a6e06842f3854d0b1e160c3fd83231bde124c39443118a92179425d829b061e179c2c785830ec61dcc3b888450ff60c4418d8377183e232c2a943778bce002c416431b9df2128477443118b06163c3fd85491c3a38d47158c1f0f96))) (q (ReplayFast.packedGroup 6 0x4413f827d00e20bc456e829d04c61d7406f817f082a064c0128d7f157a1c442b98d92882b0edc4fa857282ff06440ca8025173a281c3888573176104b68a891eb23623e3c650903a80d705fc5be812d16f20edc401806b10d606242e78b16825b2d541db89f500160a040968c9f16f5101e36786fc82ff0edc4c4817f1c190fde417882b10e222321dbc3b7085218241fb8b17080e1052214c3f71c19106e07096fb004d02e620d8b7d00d6182455b80b888372df40358407156e2c5a20acf991a41101e1db8b7f2cfa297c5bd8b711f322df43d285b1080e1a4c4b686830fa9101e30083b716fe2734441842b16ea2d8424597450b0659721eaca870d9e1c22096c12d023217ea096c5f50f0a21b43d38327025a2984adf8b7107461a4c2e2844080d71efc5bc846f00d62dfc1ea8b550f4e1d4c1d183fb024a27d463e43fba85638321eac06b07a90fde028938e87ab04ac5bf43c584462cca140c86d150d01c6140827b00e2056451f43c1878a5c5a1cfc28104f601c40ac89d114165892170c4312c4e0b82187c2f305ea09ca165c1ab070d08be40489ce80e30c3c1da825700e224f443b8589045e1862038c30f110e0c3c1438ab72cfa1824142807101722c6c5a940b9876e3482038c30f076a147412c8257050e2adcb3e815904f60a141408071163625bc05480b909fa13ac6ee8c311b5202ec427861081730f7416586111be602340378f091e160f5478a4071861e0ed428e825504b2095c12d8287156e59f40ac827b050a0a0403883dd0c220e7c04694230ed6274c05c80a907e60f021eec7730ed20ef2165c9d30ed63f0a038c30f076a147412c8287156e59f40ac827b050a0a040388611109e1da44e980b909d6301405d8d82817335c405c8c0280e3138c04682cb07ba01c42788d7087bb358c2758d64876b0c3c1438ab72cfa056413d82850502094c59a87670ed65eb430880212bba0ed41ee82cb10961a64b6e43dd82b209ec59a8281050a0c3c129876b2f5a0f74a2783b50c22577455b967d163625bc27e83f5830e30721eec349256e09ba1dac30f02b209ec59a82870502184404682530ed657743b380212f5a59f414283dd076a09bc279833516710ed658d8287156e0a1414083b5289e2d4a1eec2cb10961a645b8430f82b209ec14283dd061e094c3b595dd166a0c7401d860b06fe53ea187c159061e1b5430f827a87e73c4411a8f0087bb09ec0ac830f0ed20f743b58759050e0a041f98381007640f48a99295250e422c07981ab09822cc21eec259063a00ec1ee826307650fceba884dc861f05641438285061d0f761ea803a878340f47f0902f1fea40cc81c876b0ee220dc97581d718ed0ede00c8b7e845f1dac0ac822f04f50ed630c85bf06910e96a97825727250e360f181d71ea10c8e1f98323047208d47f1432394a24512187c25305d32ad470642cb96322cb2156d7a5044909be1fa946282b305641428281061e50242be416197c606346864159861e0a1414382cb04de0144005828102b21dc40b0834106965f5c3588323073d05860ac876707690566187816105d20ab41d283b7071a0a14165826f00160bc43ba838f104e1bec40f86f302b2296c7528afb2552182c70443b7a8120c3a174c30f050a054414082e90ed60ed6187838d04f62ad438d42ad861e0e341428287059609bc028827b05020e941569138874b0a140a8828105d105861408285061e1dcc0b08769071a09ec0a882e922721b9492d439f811a508c0334161850a0a1c165826f00a2064c3b9830f071a0a1414382cb04de0144005827b050231c40d5839f259205846ba841b1b0e21ec411834b1b221e3c8a0439f850a0a1c165826f00a2002c19184cb196235d209cc1392c890e36142827b061e054414089e112360e3412c82e902390e3648d89e1071a095caca8a14871b0544906834102390e1e8bd910b03ba3d121bbc5bb06b31fcc34e87f4864731fc2839772855b06ac1564321895a287a18dca4f04624b0c91a82c921e90c5e8e890b505924812188d0171fa901460288b7e861f002c14382851c1909be165828704f60a141408725100609bc2ec9743061e0c4418c96ad0b12166418b89e1112e28cc23d94231e0d0c5e14282cb04f6200c2ec87252e860c4418c81ab061e0a041378fde86230a14165828705020c42187c27b050a0a041658287061e06ac188c2ad16590c3e187827b10061c940088281080e21ac20a825704c62594835823120c10c3e392827b050a200cba185d9050209bc1658011050e101c435841504ae259438d80f12d550c360288b2685d739a4189832483471b8c0d142db835a068e0d18a9904620b6c87c42cb832a0b2a174d2ef06810b2e142800b050e383414394550322002c0288bb085834614901822920b10ab60058191032631c2137c72510065d0c2ec834284db076c0f28f2c845f094c12b809f0d2106f696281e303ae3d2a0d6d10522ea077479f41a39fd23f640ee878c82bb445c1188fe6829f1b24115811d04da094c0a78fd904c20a7439c866d02ba0f441f384e51fc61f2c41b8715133a25a4432415d84da08ac08e814f1fb2098414e825302ba097c12e800b055a38320aec22b01da04240818fe71f7613046e88097134222fc062817504ba3f8a0a7c14f0d9208ac32181ad0346057439b874725ee) (q (ReplayFast.packedGroup 6 0x14b6631818717922eea1b0c36117ba14b48ba916b0e7a45da296c52d0e8e1d048be452da2da1ce48b74361a2aa455c8ad90670982315c55d8189185909163ee8819048221ec19e805d04aa095c269825925ee20943f78049021251e4296831306c209144e2859f1d4237ec634452d90d20cf43f180490b22165c17b8333071e2be429681ab01bb037455981dd22f2427c164912a8a5b1414287942d032a318a269c59b0b1a164c189832186c21b7c1904343911a5d0c1a144cd8df6021224bc5492dd90f5e30286072c320f3c57942e7864a0f3c5764049918a2784412882307ae0b9c02484a519990f5e02495cb10460bb415e84a50e350b9e02484a505ce1f84296853b0667058c40c838f12890b9e252876f02c60e44aa3882310320e3c564894480930e441c78049118a200c30289c5092e231441189e1104a0bb402483d70016129438d82d305aa0b9c21281b106664b4a176c2ed09a608a411b91fe897b1dbc10392f6860f0b4c183449794422484ba144598cb64e921ebc86900910c1e16a82e68093002c3b7888d0fb61fb44628819071e27140248a210dbe5afc2cb8320809312f402480d384fe018a024c38f00921894a00404980161dbc462829113c20e3c40c888d0fda1f6c3f584bd104a208c0088627060e0f5c069804900fe1bb40b343d7938a278435e862b0c5a19e44848a2306110126005876f111a208c41288c510320e3c4f08291060e1fb425e8627138a1fac511871b01a600440b385ed0dda531cb4f80491546119422c922309d60c2427483d722b10c1e4e288230022044c14481630c5a18cc51186bd194613342ae95370ef6011418387bd0a4e125a2aed66b024a119457544cd931e188225ec4cd0fda1f6c3f587e102a2181c3b788c510320e3c4e28ae52a96167cbef89c513c2181c97b8a650d6e10941d584bd002e10f2266c00b0ede223206ec0dd1e3a3dbc16e8f1e897b002c2f8856b099a030455c4307897a3a3c2c984332ad5045618381148aa73fec7e482d51fe5151601b864d09424d6229dcaff15fa3ab2297c3cf064a44da252c05d0fda129228ec76f0fda5ce20dbc043036e0df40934519a5a602845e181950d11132e16982bd0d090c6e1729800862f0c6c18b415d9d0a132c11b815c89d708ac11491ff05ba42ca0a6c44b0cde053434f44e5a3fe139485988d10c4a282c51791f903f2029c15e91cd071e0a22272c46923e60b5416491d9239a14a47b081f913fa18f48fc82e505ea1b348c6892b0cde07749bb960a8457134c16e8fd504563f2a269d00d04564152267ced507dd132e7f3904704564012264c025154e065460544c5832a064c03544958c022c7a249c155092a2e9a242c25311fe09d4bb042e385c609fc008872b068a11feb72812a88ef197c410880b0dfa52f2171c0110e560d2a107c803041d0806008881d10460e44100872b041f5b5c1a24201841e01c446288ff0722208c413800b040237bc22a827f05d108061078071118a23fc41188270fd21f9c19e88c50722058c1c7800b040a09fc100801f1c19080613f800b04ae0f3c13180df08aa423402289e30b3611ecbb882012f8e019c597852e841f01c446288ff0722208c413881d00160de418a87850232083c22a88f503560b8c482895b090a37bc23f87990fce099414e8477004a55142e844858f5a5b5c1a1447f918a23fc413820f1956002c1c880710022208c22a88f5035611041c788b51bde2f7419287990fb21f9c3bd8477053a09841898ae705b511de39d873f22e9083e03883910882231447f838f116a058c4118827103a002c1bc83150f0a046410786df04b6095c12a980908ee06ac17187bb120637bc47c87d90fce08ec1758ca31ce63a843a28bdc85d71644175447782c6002c47a87bb061a328c77c82371c690c366348e2280a301440c3830c888350241a044318f860c4a215c27f1c1910a65528c02882b03b489e81ab0e36409c12d825704b20954933924f20fe468404980532c060efe47388bf2c210a4603892f6819720c4065882a82db24bc2e087f50fee1ab43d5886081730ffc39f802080331cdc6f7816d01720a446cc8d791556006455b855c852302e439b8def02da21644b78aab077d02e639b8def02da0a4405c43bf832236da148c859156e29ca05cc7371bde05b44278d992b7e29846c584c5052202e4abc93a31b050a4642795bf1b161014a1d858b0932002c53093ff0c2e1cdc076818500de14ec6068147136e423408c84d32a861cfc7cf416d8e6e213c3df885110be37bc0b6869314c235ba0b6c4150e6e1efc6f7800b109e0efc51b8707052218540b6860d10610efe20a87370f7e37bc005885f10a2213c6778429017226649b483be885321443df8cef10be10ac6c687371bde213c5308429098a1e145c2442b8e6e1efc5f48dee882b1cdc3df8def10be214420a8cef0dd22adc60796c7077f1cdc3df8def0016217c428884f262a55e4adf816f098a36146c68119077d10563df885f0e6e37bc42884148853217c39b87bf1bde213c0058a612b2e131408c806f2a85105655b8aab2d910ece8f5822920750bc6ac8879f292626fa161cbd3064a02661d98098857f0afc79a8f4305863cc215fc2bf1ede0b647b342bf857e0b1c7c740df84fe09f406f8e0c831b34e40c68bee82ff132490240df84ea) (ReplayFast.packedGroup 6 0x3c020aec58d0a9a29ba0a7c44503c209b206fd05d01de3f4a068c0ff02023c4a053c00b1879001e00388c480db13fc5654049860e0bb2016c4df09d9001e1c888251046001c036838f005a09fc1f7834b10f621a412081a2805b01b413f80a7071e01b4016800707222094024800b01a2047412d8a15050e44ec89f8739099103460538391071e01b400388251046012400585390afa21ec43487b1138216142c596bf15461324ba48a8d1532148439c9401053a18b43198734814f0e44412804902a22ad4053811d01a24bbc2be40d184fe01b2053c06d04fe0e44220409d83f2282a036c39100da20640408163008605a4008800b1c1a181c0bd85f1013a098c26a406d8722002c03683fa8103002c1fd406d8722002c174800700da08c41c8829103a200b441288230092002c88c82ed0c8602040f7820521f23cbc07d84cf014e4452040c823104a001c036823100920e44148800b085e0e3c21280df007a0712036c38f005a384c7088333000e01247f4839105222094005808100da029e02280de81030e440168fdb00923fa41488007104a208c3e3814f038a1092036cfe5052207bc1028fd926f63c02016c391014e002c1fd8823104a0e4400380a7103200b411b838f0102208c036815c805b08dc0d4800b005a0bb411582d302c6044c1c7859b0e35029e4128823014e0344016c1a9005903464118007014e08dc03680d102bb0ccc71982c71c3503464118007046e029c1c881a9071e13d412d81ab1032002ca15825700e209fc287834310d214b2053c38f0722209440c80a7138a06aca008633143e095c06840a7871e001c11b81ab0352209441182ed04560b4c0b1815c80db38641638e30800f01b400381ab048a2094411838f014e0bb427582c705a6058cae5815d8e36109417b82f302fa32ac13f838f072214b4434834a814f0e3c0368007035609141c888251032208c0539401144227143198a1f1dee0b4c76682f301a309fc186406d800e09141c888251032208c1c7806d014e020612b8080814f20944118eb707260ccc77a82c71d69020636f800b280218cc1b38a1b1c1901b600582ed09d60b1c16981632b961c6c0898581084900b6ae582c705d9001e41282451cea39dc40c8823071e001c19986df143e12b41c94007800e0e3c41282451fd60e44005802d01e241ac131806d1c1900b64128245009245d4411917f0c8a03440038391052200b488281d11fd6446c04a916500161bac267815d1e7e1dcc675808101bd00b6024917503de07c405381451e7d001e412824501a20124411800722ca0e3c7f5917f072642840b38a750ade0b542ac866b06c644f414d836705e60bd424e911b19560574084802c800f09141c7882501a24594076804922ea3fac73a8e770722002c427833302c6446c13f83b5012a1bac0ae81091e7e112c127910504ba32ac00f851910d2001c29681e50829034606883cb0b3e20941228e771cea11ac199838f009245d41c8882300160ed44468007082a14842be8a591381001e41282450722208c003834081a30f2c2cf8825048a39dc73a846b0666011402491750722002c427886910d6034428cd2d309921a5428c43cb904a091473b8e7508d60ccc022800b01bd034600880d1079601ca2cfc825048a39dc73a846b066601141c8800b01be0a42235c38f104a0914411917f0722002c1c990a102ce500416a815302a219ac1b1877f227a5f341b382f505ee32ac88d8e0d104a208c8bf90a105aa44f473a8e7707220124016820508d601044d8402d81da44148ba81ad005a0a54083906a87c708f43a583e28b370eac2c0d7cd05ee22a2272c20505210e4e1c984e524660b1487944e585ba0b1c85f4393a2fe4284164912c848b0e4c13f8244899f112c0a684210f1e2c0c45343938722002c706942b008600442678a2507261dec4294393a85605441c9817a899f05440bd858b0727098c968417b80862cf40bd858b14490d86018844b0623013c46c9800848b0e3c3b686410c4a28cc5058469072220944118049142a50041888361099e0e4c27280950522091418f80ed089657b4127882507220a440b38151001604fc85f90eb2152041c12e905f21c215ce0ba83550a0b2a845f744cfa556439c164922a805b3cfc8b69105005a4282003c05d25ee133c07682e500160bb4264800704ca09841338cab0a5a06ac345906b2236441404b84d382ea014c16dc8fd0385001e32280ed05ca012402e829d0cda1d040ae8109020e0c3cae58779058e41ac88d80970d96001c1aa8cab04ba0b6c882850503124f4a0d1c05d00924bdc26784d300162a8c2648a8d0e8e1ce40ae829d0212041c0d144d3848a2a8c5468a98848b47e495d824522ea08a48264245941622440b390ef0c4a4c9c16492308347017497b80ed0092002c385826504c213240d184d3048a282c2348a43253e423c95392bb21de05d42ac855d953a301a0d1caa3151a32ac29681ab0345091602e8049109e1d3c4d388f709a6282c448824502ce189485491c3264e0b248cb44d3995614b40d581ac848b0de40d48a0b112211a411e81670c4a4c9c12283619f6a3c9c1648f6c848b0e740ee852d25310906412881910d221ec19e87dd00920174120825525ee095c12c825b09a6091426f838f15f255ec1b081ab0a7714140c481951779))))) (q (q (q (ReplayFast.packedGroup 6 0x57e4af741b783b6005c0038fd700ce3fc416e905b118a05364138454802f005c10283ed0695005e1f681db03fe0804003820506821ec40a696c11fe232cc2048017036d05363d88f1b007a0bdca9b85bb029907fe0038e3683ef00440058e0d2e2224ea0edc1db118905fe033800702fd076e0038b6700ce11540ff81db0022002c0fb82050722209c12490970fea3a94114803d02261d9496a815115ba21d49d741ff83b6231410481f787220a420edc8c503b607fc5b380670022001c4f3822908aa040c08482091d02195c3b38827005a07dc13986cf147619d49cf92f91cb107de3b3865708c2265c8b081f70f6211cc10b87f683b707fc04a80ed16ce019c003800b00e223141148455098e040c084839120de45cc41381db05821d046e884c1134222fc553800483b7001c081906f021203b4130910b0cde014c12381d103b600b48a1915f02ea02fc45e889903860b941a04247800e03b414a826522bd07fe0ff8b6700ce001c9008391048e209c124c067000e448454f920515a6044c16991dd3046527c154837c848f019c00381ff24022d9c1c881090206448475487670412209c0168a9f240a2b4c1698b0123ba091c1878340848f1d9c32b88c50022001c36789ed0cea4ed472c41ff96ce019c371800708aa2cca0e4c00725820b548784183800e4ab416a90e88303001c7eb82d52059037e0ff8c5080cf019c46240bd800e425c179833681230f1cbe840678722019c124838f103e1b7c50c80bd2da2024413f84948123019c1c78a19001a091c0ac881f04ae001c12d88490dbe09641628249001602446f787bb1dc206ac29640918b2e02442ca80bd00ce0e3c0ac8a19003a003440f8bbf04aa209c12b800717721fcc09383412b9246f44e340bd80ce09240b3409180ce0e3c50c800d048e207c12b81c905cd019e1f3839104b2096c003800b00ce20a42f088030dba273c518815904aa095c04880bd01be06046f789cb1522527c13c8ab5060e20d47a2915f230a41bc18682e5009e19cc16d418182b2001c41488051496045409981830b1616740114133801610ac1a040df84ae09541858ab50a4214ba05ec00700ce20a40ac8a311006096412d86df001611a450a83cb03f6278418b827f03f2367405e8def25720f0c15e922e80cf096412d86df0022001c005881d0266201c5eb83cb11fe07ec0f5866704fe07e40ac82571b3a02f440582c50616019c028832501be492c15d92208267060440e825904b61b7c003825504ae507c16282eb05ce0c2c190859502650b9e12a8257000e096ca0f86df04b20b141758a2107ae328c17342eb938a2a6c1928ae8858b181c0a883cc8303207412c825b0dbe001c100825504ae507c0c08abf04020564003825b04ae507c00586df058a0c94175842b06950bae19e80c4858b056440e800700163a847ae90e51bde10ac06241818b22163c4e2831303020c941758e4d058a3ac21f3c0072f490f36501818287971b7c54243c3a4ca495c9359081205a1b847c143b5824e608c022897686b3001c1ac43338b12535213ed51d02dd04ce3be81332f65087e444827d078609dc02e95bf043e593400586010c12185c53088c9079656443cf83331036133417895290c5a0ed450e813b0a221cd405c43cb80ba2d2a1e1c277043e002c468816e817302e4346433380ba56fc10f80110f3e18b419942ad80160ab2199c00b1681087e10f87010109087e005805d0ae1072600e8255043e072218bc1fd0f010316413829b17ae0d040624115867a0a6a016c38f07ce2314132826304ba001c199811528221fd418b908d19820f3c3d8829b0fee00b403085c114d61af21dac6250c5a1af208ac8c5066600441f380070016098c1328257071e045447a8def304e026c0d58803079a4d3495b882912ca16643d987b722725a4c35f84e8822b001c00583b5022a42341b2909705121f4428c84c686cb001c2738965001e0d921dac00705d23a92199c3e7069623141f3834105fa0bcc1e3826304ca0d0414d891b0bf21ec4003800b0666058c95a810b1e360d0c9a48367072716ec24443678022001c5dc8b130fe50d0e56388f5099206ac73887431cf50cce48d800b09ee2b5429d84c903561d0c8519183059244ba016c0070fee00b455c429da8e61794a4d429b800e5b7c1c782e50f7e502414d831717ae0274a12429ba5ee002c199871703560d0c264873b06c60a7414d8caa853b099412b829c868703b400584c906c60d0c88d8feb012a32ac12e826304ca4414835917d0ce6014c0e188e511ce25a445f80bf0186061c388848310cd0d8e1ed835d03125c0a1aec4f918110d0e12b825b04b245648be8efb20d50cce97b80ed000e0ccc12a825704b6096429d81ab1fe2442c8af918520de024c33984d285b705d416d4333800e115218bca8104950c367f880fb1e8906e627681b8860f001c11b96c084f3001c13c40c7818e3c8a176c325079e143a068c0d100ce03ec46f83c285d3001c48d8a0b062d0a6e12d915a818f3cdc16e8f96818b5ecc1734005818a001406342878f2a1e7431f426d8cba1172122c46908f10906993816a8457062460241e58aba06246c3414d935a05320d1c1d5237d05eeb158722805b161c2e0802c82d33d6c1188f0c829b1884af3835d27650406323814c81a3034407f81010a66) (q (ReplayFast.packedGroup 6 0x29e04e801b0102029c31085f90ef60e4404d803d00221bd441387010df61afc4458011040a04240168341039610c2053c08102c6026c00d8f1b00ce004400388a10832472c3cc809d0dea207c17c84b3111623341be8755040e45845ab802d04e50276462801b040a027204dc3910102006c01e820503ed020600d83ed014e006c1f6809b0102006c10288c5104e027600d83ed0682056408a40818722027404040a789ca231204ec8c50036026c00d82050212018cbbd838f285602c429d81ab017a03340538121013903360058121013a361a05ec063002e002c84e909b0c160f6ca3740b180e200b2053d77b00360814a1580a70212005c0c48bbd024206ac305909c814f002c0f2409d830e005c0058c3310b630e204dc01102ce01dc1a5407380c6006c179835e80d33ebc0d1917880c70e44031801b000e083a031c007067101860a7844500c24b6c799406183c628d2024cf7d1eee1284783401b918a006c1cf806100ce006c38d8391000e018c0249477002e002c5328dee8093006c1c8838f00ce1c6c586806900e6572c21297b3009101ce00b83e1107e215c05340698036019c1c88cd700e50186005839100ce006c706871b00c209fc031c57d053614e2030c39f00370e440088061193e1bec4138a5b0ed61d9c00d801700160a6426c8b3b0152001c3c48a670a02002c0c88d9080c3005c003800b00c601846f7806927821ee495b4069871e005c00580611bde18140318827003609fcc13809d04c611bc1c484cb1fde03c48364061871e001c40f87ad104e2b2400d80070fea1aa4031848d0a42018440f800b04fe01a40a88a6526921094157949303b615ac55c873506560332034c0d30035018e00d827f00c6005c0058069003609fc4f18def000e209c3fa86a903e608241c78ac9091a018440f801102a229949a485f10d5e524c257848b096217e424c8735084a2b3455c80fd1fbe40842a988af205101a640f80070f5a209c00b80670022001c005809b00d211bcc1380b1199a10bc492838f02c616cc0c682a102c102c61c7809d800e56ac55482ae80d309fc00dc01700160e4403888f5065e002c1c8801700e223d40d58291000e3984731882700360e3c030881f013a01a4a4986d3194612b46664069800e018440f8e63104e50443fa8e61002214540b691610d7a19e40588109020e2724259806902c62b02058d139005a55ec276409d800e1fd4008939f02da28ea00dc39100e2002c00b88f50356209c14880071bde026c00d8261278a44ec3b28a451b2a04243a49138803701c400580170722207c6f788f5104e0a44003941f108a097401687b70212323c52240178722019c003801b002e02c404e905b152e231204ec00700ce02c404e80b1017a037c46240bd918a02f400b81b7141502f605880170036001c96180bd11fe092a05ec0070162019c04e40b1802e006c46289bb104e05fa04ec4551189005e4628017013a019c003814d0036005c0bf809d80ce22440fc86670139005e00d80b1118a040400b838f00ce001c4138807160a02f41188b06802f005c00390f702863ee2080c8c500ce001c0a69096817b001c1d040b1918a019c003801b24da209c058401b803623140bc8007209602f4080817d05aa43d4118818082fb2784033811c8203001c82589e108d21e141c78017123606040e881eb02023e0c8d190d124ae5ad493282c90416485449587d326ee0c6a080c785002e001c16a818303923cac85587c9020105e6462801b002e001c0bc82d3057a05f40a28f4483b71dac4e489b882fb0e3c00b800704a2282c5168f71246a06dc80d40bd871e019c00391dd05aa0b4c15e90b5224228b48e8409d86ca0ba200dc01b017a027446240bd918a006c3c2806708d215bc05e81f905d102f61c7801b00161f4c1b282f3067a04dc70692d30f1e02842ae401b8f0a001c46281db04fe0d040be801b017a2e9429d81ab027e429a0bec17d0f0a076c13f83410f622314003838f15a2005c033816308aa279c40f934903fe0a2417982f505ee18b45d2853b03560b2c7f891211e8a1d9c0b2809508b22724526851b22e507fe0038067118a279c0b1838f0f0a2b4422a948f03b603b40be801700223a9c1638ff103fe1be417c86fb0ece1dac3bd95a5098e556c3228ad883ff019c46280071d4e17e44f38163071e2b4422a9349103e09fc1a087b1002e110429d81ff05961fc40b283670ad62724466833109da556a0ffc067000e44841c7800b04ba097c8af857320dd076e462817d001638340a88291067a059c462838f002e019c003800b084a3a9c163830d098a54fa0bec17d118904de9688137068905f6005834b02fa059c0a8842a82fb019c003834b040e131c0f781d1068a0b941c78455103e002c0b181db02260bdcbe6817d0855076e0b1800700ce279c22a838f0f0a2b4400b8ea715220b1c7f88f45061a00ac1b0831122d210fc68041b781f606da0bcc067000e02c481691dd137605e20dbc62f00ce001c125823123ea27848fd979b126622b422581d103d610848c740df802e019c0038f6304623eda00dc017000e3d1479582dd1f71005e5b381db002e001c81680671fe20b4c16882b920b63f5c80d81131f4a209c22a801a802f005c0ed8007040a0fb40db803f196614a406f83570c4a293c1a583590036) (ReplayFast.packedGroup 6 0x10fc0028093019e46b4b01813111c212fc46b88b115b601c41c28a28819f001c06d409d800e4a2481b8253013a3e2c069800701de453492182d1049e436cb3a80a7887e0d6a04ec0072486453423382d12cea0d6c86d4043800e0694844903701261c2c002928101e613040218f8b013a4a24aef837124f60104053924303c2033c8d681f101871c9c59840a780820014102872700e22e7a04ec00700863e2c8449037250203cc2608035012609548d68053019e074c0619243117622c404e927b093a02b204ec46d20c6147404e4043800e4224940903701e6024c0039281008607540694043800e422406780d2800b001c00280d11f1500160038109250200140218253014e422481b809301da03748d680cf04b64a3a06ec0070086036e12a8252800b001c00292890086094c8a680d983ae034e12a91ac818b112424e95a92f61001600390370086453401a8253014e422404980ed04b6095c947927101a23e2c084928102ea130400288bb116202b424c849d0189034600380a72112010c1298255235a014c12b927104b64a3c8a69037012603b4066c1d5077e583a021c007019a436c0218b3304fe139a067c05319e503360039390818b297493d40b38cb2069a058c00706b605ba053c259000e40dc0818f8b01da094c599827f04be225c8d6927b073a09b494440a3a6ca32f419986fe813b001ca51892281374a242e3846924f502460039573032e1ff45a782808103001c0ab882b2f4a46541d284af0efa528ca23879e80e7061c6164069802218fa033cf99092d018e0c780cf0181014600383d8805b4b4c014c007271d008e0c48c00802b001c3cd8123002a121a00fc007105d006e0038af4802f001c418400b82de001e1c8801b049627843178b67002e019c003800b00e2007c0fc827f004637bc4f183171a4e209cbb88ceb023a38345328b0d13b60cac4a54023803e09fc00d8011000e002c011866311863832011c01b0496200c00387ad2dbe007c0fc89e100ce4adc08e401f80e2006c12589e1002e019c003800b12362f5c47a801f0fea04746f78329304e0c6200fc01b0496246c0388017000e002c1a096df022a37ba00dc07302ae0144034801f00c6006c00b800700160fb446280290046292a014c159012201440398157003e018c00d83ed104e0bb446285e905de01a4040801700ce002c6f7977b067a1ec429d84c9005206ac1b1802d01620bf417d80dd0fe2195c3e0409180e6055c0a98051003e018c00d801700ce002c08b97cd07da23140ac8def2ef600a404d802c80e7007c0b340699562014600f942a805b42c484d82291fa100a600b80cd02421742011c07104fe03146f7401f8722058c0ac8091003e209c01188c50102018c00d801700ce0044003800b1bde0e3c014802d00e60f3c17d826304ca17e419e8e2501661afc148837706b223d405880ed0ac216142e081ab0aca4d2429b863f097e1904264873f00d23cf47f4910320d244ac88c9163009e025433980c30ef21b2c1fc811a805b001c00f882700c6005c0058def00524c2c1c780910046006c016809d0d9e099c02887350c5a1ebc144831302650146031801f118a207c1c788270046020403386030ad6028c2f889b90db20a2408580d100a102760318017001637bc011801b00ce09cc04e833d026502760318017001637bc01188c501020a441ac88f5020e036c2e081b8805b00a4031801700160e3c01188c5003607bc47a8261035613241b1915b0e7e455a014c063002e002c6f7838f0122008c00f88c50102006c1038c8d0fbe1fc41a088f5035600b4014825d22c2097c180829d02161a0404d8e6a805b195c40f88c50022001c3678a3b04ca19d42b58e588053019c712801f118a002c00b801b040e23d40d5834105ca32340768063071e02440118081005237e472d8e7b1c26395c264802b0ce602540278363038639ac47088e700e6098c9b988bf1cbe38ec58880c3017e0a8c3888187159e226a014c01f118a002c00b801b040e23d40d5834105ca323407680631bde1f7c343838f103e209c01186e30232020418a801106f24d242f88165093215ac46689c9091e59ac016935d013a13b435383310d7e0c4c155829f00520b7c48188eb11f207a40f3823b047a013c04a80ad116622640e1861b0ce60c7c8b3409d80c6005c005915501370d8c2644091803e209c01188c50102018c00d801700ce004400585830b22163c2c6854f0a9215342ee81c1013637bc1c78091138a049c70684c9040e312c02280d906c60d0429d82e5035639a473e8e5d1c7237dc7368e790a161de402683f90ca21b2c10c8e54813717742c6858f0b22160c37c86f30ed61d643b3815d03de0a4406c810a8123001c2c78a8a8047024400d809b07ca058c303801f000e209c04e93af0bf2029c1d485910b3a4d2401140a78b160ea204ec3c70135024600d809101370e44303801f02c64b442c893490b3a162cac68ba50036001c09b838f0756209c53d401f918a026c00d83ed02b204541a0827f00360fb404d81150682081c0058163000e3834100801f2616084204dc01b07da018c00b800b02b237ba040c01b0722527c04e8827014e0e44462838f0102058c04d801b1e36001c005820502120d043d880bd17721fcca0489ed0ece05944dc934905120d0a05ec03d0725))) (q (ReplayFast.packedGroup 6 0x3ff415f83ff2c7a001c12986e30702144c09682c721fe02d41f14091800e0c941e780988103001c0ab837504fe0d02033c00700120dcc5558089271e2644007c38106fe001c9988505031234e2004c00706e6003c346800706e6022404b800f00124c2401b809110564654033808110fa18242288f99156e2f7404c826304ca144ca558bdf2652215406640818c020204b2e4091800e20ac01d809110f9025e00383730112003c004882b006e025c04d803b0122034a04dc007001e027204bc007001e026a004c00701120dcc0078037018e025c00380c71012003c044803706e60024069c00707020dfc69c8d3f10ae1a32063c007001e022401b8373018e094a066c185156e302a063c007100a202437d881b1c8a1394063887d0011031e00388051012391430486151f3211441a2940917ba25ec03782bf05120bcc063400f800e05bc00380cd001e034c02280d881a70dcc06180cf102e208437d80cd011200dc09380d30ac6125446681510561003e003800f024609f206dc00701b35d4425b40d3a396592444640d1800e5772067c00704a503360038253000e1dcc0668601102e0dcc06189c90966183c41093b30e02022414885230a223e6401b801109322adca6f816f02aa4d74a5082c301d6284406784bd004203443169327057e034c07d83b7030e1c3a069c007118219dc07a8381076d034637a86bf087a1cd43da87830612192a067c0071c8a56dc0e240cd8112001c38e40c3800e070453e822d077102be00388092cba24fc2c682708157001c04ec68d06e5026e044803706e6025e7cc80190d190246003815727261df4120408d8bde014a044c283000e087c1b9938f080218ea029c00702d500de0038037069e0ec4b8f940707d20ada01bc007006e014c1b94059800e0022029ccd7256e0d14137403d900600f2021c007007621741bf8d38807f028419585d4807b21b40488128806f11fc1b9827f19ae001c1a5853904dd00d632481d7275900ae0ab934915ad001602990c48007001c1404001800e00d4140802b006a000458d8005006d00060158003000a000414283b68003001c01580010e4a4a3a015c00700024a3c1328007006a0a0400380350c12000c2289271007a0014015821f076d00ae00383d1003200aa01ecf99006900ae0159292806f2adc5444035800e248c02e800712460004947803500560994938402b800e000c000928f04ce098412d9089235a479c0ba8053012e00ac05f88bd117622649b98215042618741cb81c2806b000c00283b7025601aa015c00700024a3c00282672112096c8f3809704c246b4029829103a2000c9e980bf0cde22f49448899097a00aa019c035286500ae0dd92428007001c00190890002099c9474003800e03c481b40018006000401e800503d600aa001c007235a00040028003005702341484003800e000401e803300563e2c001928103fa4b5c04d4033800e00ac7c580031db500ae000803d0e16001402181fb05210006003803d00563e2c01f8001000a07ecb88402b800e00ac8d68007007a08fc04491e68057097c000c007206e000c9408001007a1c2c0029089012613040798131235a00ac7c5804d12f20272015c1a1007e07b40614003800e00f40028003047e00ac7c581fb01a20a42015c0cf000e00f4001823f000a00dc1484003800e479c00380031f1600cc003805900063e2c3658005011a0a4481b802b012a4d9c055408d925200f2044c0070002339c04a903680b3001c01e80031f1600de0fc8145248500ce07d90368007001c01e81fb206e00140688291007e06840b7800321120164088816a8007001c04a803d0fca03c4479935300050006003803d000a07440199089011203441489037047e024c8f387e511e64d4c000928101e2000e0558003006e1264ae0927a80031f9447993530126130407980ab000225e2044c007007a0224046809d847e479a046c007007a00cc84480891f1605ec81b4089800e07440028291013a117432e81348067001c01e80331f16022432e825f235a07640469242813b001c35a408d868e002a044c00700663e2c94481dd011900ce12f8007206e00f404e81d1000a0344148823f23ce0254940803f00b20224b0288f326a600cc3e2928908da49ec01b849d015d00ce0038b5721b600cc07f80aa813b001c81b800703a200f400280d1052208fc8f3809504be001c01e81d1000a0344148823f23ce016401f808908ce49ec2389289087e1f14b02835716ae23c494886ef21b500f601e80070c6d023612f91ac8087001c02e80d112464a4c10482970c1259349448cd5027500f60039089229a40dc1298043007a3e2c003804d01de024c12b825524e203348d6403d807a00142388209011900f60038253229a4a2406c8007013a49ec944903704a600f47c5844b2f6222949bb960301a500f6003825304aa00f2068c007000a01741018922807b001c04e927b07f245349449037006a024c12981990e1600148d680532c06238446b88932866043406784e5248659d4168921b21b64d1c7d2803d06d60db41b486290442057c3ce935c819f001c068409d800e4a24002809d019e3e2c23382050119033e003914d000a078c06788a5114e4ddc46b960315b646b40f7829101a3017410f8922819f001c8a681e3206e03bc026803500ea) (q (ReplayFast.packedGroup 6 0x32c6d18d6515563e643fe8d9b1b4e369468d8ab71825032e00781951ac903060bd84a101fd010e0078cdc8047003c0118d6880571fb40e440158b72005200dc00f109e00ac00d8def0412200c0c68043001201b647f800a8087003c427802b1bde006c40181d302d61bd401686fd269a09ac9e0402d83420694004402b8036213c515884f00360b944ab8cc1048209ac13c80088037006c015802d10ba003c036402d801e00b442780c110060634120865f008633043c989f90022087c16e892e8183003c015818900520d74264402b801e010c0158def0b822af442780c101961e5c3cc8793043e266404386a7086a054c1da40c185c600ae015884f001e200c0c682410cbe2af436786fd04ca4f02015c00f018236444278025157a135c01540c1801e213c401818d0482197c3028833004a2af4021803b0f7e255c66082470f260a8c43386cf13f2312c497843513aa245c1c1834d025e035c17e833b05b5010e007822b005a003c021885d00db00a42644043801e009400d822b1b222af40608803109e09040c68a530cbe01b46c3854903e215dc015c00f109e0904401818d0cbe18140158043019101b60078241100606343c286e31ad21a4c2d88d7500da18142a885f7080a2bc45cd97d525463b946bf8959262e250c22784a3084e12042f8873305d108ae007801b0182213c66082470e1608ac6ba8d871ad2090417686e3088635fa115c00f00360bbc115802908510bbe007801b0052008a115c00f0182091c00d822b0312014c0a88c068457003c060884f04821b8c176801b19821c2c221802904550bb666088030482063432f879300221ca2060c0c105ca09d2175c22d09c10ba629b85ed0a961382060c2e516660302173c00f068103060608541001e278c368871685cb00ec1c082e3a9be003c171803a825f153c1fe89c5076a04ba171c87d06fe34fc42b8d38839307243f386a70e3e063216fc00f1c190b764278803031a003c17142db9006213c12086f70022063432f86fd2782537c007801115ee4b4a153c6231f41001e00382a68173001c05c42d5800e0e6213ec00704f90b360038a3e8597001c24242c9800e3392162c0070a250b0e00383fe8583001c1d641bd800e06f2097c007025d0afe0038990857b001c15f42bb800e218a15bc00707b90ac6003948484df001c137412d800e04b2157c00705850aae00383f68197001c06542a9800e0eca134c00704d10a8e00383d48543001c178429f800e0c7214ec00707810a6e00386768043001c0104299800e274a14bc00706450a56003840c850b001c1f84283800e0c0a140c0070c7103e600380f884f3001c4c64277800e1a82139c00713790896003822484e3001c35c426d800e1cc2129c0070b45015e003805684a3001cb6c424b800e0ef2124c0070ad1091e00385248483001c543423b800e247a118c007148108b600397508443001c2a3421f800e155210cc0071995085e0038938842b001cb8b403b800e00ea04cc0070131084e003899a8423001c30f420f800e2a0a104c0071479080e00392f08403001ca2e41ff800e28e20fbc00725d507c6003921283df001c25541ed800e1d820f4c00719c5079e00388c883cb001cbfe41e1800e211a0edc007175507660038e2e83af001c7fe41d3800e46520e7c0070f35072e00395a28393001ca8141c5800e3fd20e1c00721fd07060038e668377001c71041b9800e387a0dbc0071d0d06ae00390348347001c8d54197800e40ea0c7c00723610636003882a8307001c8d24181800e40c20bfc007210505f6003923c82f7001c7c24179800e47820b7c00724f105b600391a682d7001c4164167800e40e20b1c007235d0586003912482bf001c84c415d800e39920acc007229d053e0039110829b001c7f0413b800e451a09bc007228904d60038f348267001c7e74131800e4352095c0072025049e0038e94823b001c6ff411b800e3b0208bc0071c0104560038e3e8227001c7c44111800e4902082c00722a10406003903281ff001c78440f3800e4362075c00720e1037e003919281bb001c8ce40d9800e3d2a069c0071c8103360039086818f001c83240bd800e3f0205ac00706dd02ae0039076813f001c8c5409d800e479204dc0072001025e00391ea8113001c8e94085800e3c62040c0072039019e0038f7280bb001c7c8400fa9be001c13b805d12e2001c02e857104ee02140448007013e2862004c00700ce0024044837315564e3c007803a80cf002413f80070156002412988211556022401b8373166a223406186f500221c04445808100ce1fb4255826f0fd6205c2be809b0c5a025c72293270b2e0cfa04dc00701120dcc00480ab155600dc59a888d0186094c37a80110e02222c04080670fda208416684ab02261af44e38127020a05aa04bc007095618b433c8e45061224fa040c007002205ac0b781cf0bc601dc05e89ac80cf001c055800904a6205c4108aab011200dc59a888d0022019c04081ef0682072c17a94c90d7d0206003806700120dcc1298089015600dc40b8821271e13cc040825d127d020600384ab12720c1404c827f0a59019e0038009155602241b9938f00ce0204137820d065658f2040c0070012094c5558089015600dc1b98b35111a20849c78499062a0204048833d0a5a0264179826504c6) (ReplayFast.packedGroup 6 0xde03880368123059c11b8158806f00dc022800a807f335c4268c65066500de0098037007e024465e93852d5e199400f93a1100600a406781f704aa06f412b827f06360a5a048c52701c500fe9b18423083e00243118210806f004c01b8251016211a41014037802600042079315002208ec17b40138cc201c40698549037200dc04889c31356524c38f86d308d2046c9a4823b02ae124c0e594e3167e0d5c98a882126a2004c43482af061a204a009c84f046a08e401f801317c209ba05cc693004102460dc8277001101ee068844d004101be3f1820c806f01c4148802d0372034c2a4866100de11a40048283023627b44dc949305861b4c9a4965d02a24c9c0eb803701220c2408a82630616081c05c8821025a0b1c07d814c806f01bc0dc807b00e2335c01681b90cc211a401b8283058a27b44e1949301ee1b4c6ce886d01721194996407b9006335cbb4831717c211a4137406f8372034c0378cd710060a7408a826704c65da4424884d104216243d993bd056a2f8423481ee80df01c4148802d0372034c2a48661002211a4004832f0506524c9a4806f02ae054401180910626105c04c86ed04c601ea0dcc0d300e21984ae484b1081e06e4016832504d226ec011854904d259741ad8a1d146201bc15e41b98cc201c4ae484b3036f096408540d38cc2034c9b18423083a003402280090daa0b820aec51d00b1049e04f82290389034e06984b306bd047607d802c823706ec0938229038103de07b80ef0201045e033808101ba093c0884115841e00b2069c35f06c2034c0aa815714320022069c07106ba205c23484b10a1a0d7424c843f0012069412c80d3119a16342a6811d02ba06e408a847d0d7e06dc0fa40d3887e164c08b81bb060e034c0e0847d0fda07d40ef811a836f19ec0db4361882619843e7435f8ac2002a1aec94f00b10c0623d802285ef0bdc374832885ef0bdc180435993861af21abd57700b10d3e36a8210869708bc00f409d813a112c0bc43498302171c0d5434781ee03f405e4345819a112c0bf434383120afa192c5e300a50c0e0c98191060500f607683290c1200f2180c4a905f10bde3048195064900f601e8450836f07540db40438322010a003c479000e008a170d42d044501ae0c281ac805b537c01482df06860bdc170860900e22adc035830113ba00b45068d1b13fd0d0e66b82e0867f238c4a68013039d01ae035833a85c30b84191c02905bd0b86191818706460cfc014834306463e6417b83350c1201c4228801905c2518458a4343864600a41bd8b1486835a64011433f80522a2219ec5bd004501ae55b8071079201ac62c82f7066a000c37185f50f0a2adc436807110be061c0948a610c2e1c3c38584e3285d0bde19e82f7156e2c9217bc18705ed0cf601495228677000c2fa865f10da5b8c203941e867316f423a4337830a08aa0b4c5ad088e11340b48f9c801f003c2724139801e04e2198c00f19910cbe0078494807f003c01f432d801e21f2048c00f01210cae0078504855f003c1574329801e1322155c00f05550c96007842885c3003c1704323801e0eda00cc00f003101ae007806a8643003c29c431f801e120a18ec00f06490c6e007852c8633003c2ea4317801e4ada18ac00f09a10c4e0078bdc8623003c6a7430f801e210a0f4c00f03d10c36007870c8613003c5084307801e551a05dc00f01750c160078ac28607003c6384301801e27d2148c00f05210bf60078c0285f7003c6bb42f9801e35d217bc00f16f90bd60078d8285e7003c6c042f1801e34d2177c00f18090bb60078d3685d3003c6c342e5801e362a171c00f17790b760078d3c85b7003c67e42d5801e34ca15fc00f1a710a8e0078a8e84d7003c1a54239801e223211ac00f25a508ae0078c0c8413003c60441f1801e302a0f6c00f17c507260078c06835b003c5f7418d801e303a0b8c00f0691056e0078d90825f003c6c940e59102185a071c22d0971035e0fb82bf01ae08d41c640d7857e07dc0d6823914d23c02065c2d501a1028623c8023804607c406b94df17e1008e007834d01c602840658023045604bc4c4834507760dec0f640e38046063406581f1156e2f92050c02301420fd406bc22b156e04ba065c0a1019607c40148c1c81975b94115812e8143003c01180d701da20cc115812f0ffa114442c8f9929be038c5498d4701422fc4b45823b0196056c6a140e3801e08ac09780d7004603b441987fd08a221647cc80e30f4a0284b4289cd12da039463d96e681cb038c115812f01ae03b441987fd08a2008c19d832d0ebd038e115812f1f3207c40e440d7845604bc7cc80d702e22e2a06bd4df0046039406b85b5004605c407183a281af08ac0978833004616dca2980d70322114206bd4df0046035c072c19116c5035e0b88011045604bc2db945311de3e640118b8b03960cb43af8209129a073c06b80e50eb908ae0ca80228413008c22f81f1830e008a0b8c1910047003c01180291801008e0f88171004507c67cc800f03e2358c55b8c011ada02ec4278aad030a185c5b885351ad6082412085f5007a1bdc23b4209801e07c46b18ab7180235b400c80ba83e3003c55b8c011556129a0e9c86d041107260148c1a831b0654097c12f0052305a097c00f030e35a206bcab70a7d032e0078d65019606445c140cb801e)))) (q (q (ReplayFast.packedGroup 6 0x100a015c3eb088e3c32009c1870655001e00382770515001e0298a8d0af5001606d829301c5000601b8031000a001c01a80c701de00b408580350062013c0a7819d000a00dc00380c701de00b4049804d002604ec1fc800100e200ac010839d0c8e112c0e1802304c209742938531058602644dc80590d9619b40ba8821017e041445e88bb266a25fc9b980390ef22c440af8161069a0a22015c0370062013c015814504dd00ae0008657000a00dc0038031006a031c077802d04fe01c401d89ab133e00ac1ac404f869e000201ac001069e00d201dc5270a56057201ac0050452001c0008071006200dc16280c3023603bc016803503a2078c0ef81d504260224093826122c219ec4cb96f50d1e01942e087ed0f6201643408618806b00c40008071006a126401d826f05a60aa432f882100b256fc7cc82a0807700040388035093226e44e18031000a00dc00382c501de00b4114801302f21954577804d0076008c03a8357114e2084496809708160b1c13681d729be0a2201dc43f013a195cbf84035800a00dc0038031058a03bc0168229002605e432a8aef018a034402680ab000201c40a2808919f2229c03a843f013a147432b820700b214ac1ac4007800a00dc009803104b2097c1338263058602640038107005a0a4405480350452049c0bc8bdb0426081c13782d305520b4415c82bb010a075a01ac1d1014a3894577813b029e070c1fc86cb009e19ccb0788e126e6224c10d810d069a0d540b0803512ce1ddc15940358ca23e9408240078062000412c82670586097c0028071006e004c577800701a203f4016827f01b20ac401a813b0386112401d82190fda00244cf403b809e030201ac229024e05e424e88ae800b001405e825f000a02f412c809b00260604018814d0caa06641fc8037038a075401d81ab089619bc13381672c1e0a6c36593e511c223a439f892d12ce25ac10580350f465bda01dc037006205340e281d5009e001405e825900260604577826702ce19cc0df88e71156098c01d8291040e020416982d10572065c099812b010b29e445a403b81da041c03a844902010016042802d000a09fc0188013030200040388037007610fc22581ab0cae0a9c1ac805d8422002201dc02d0062053400080710046149c29889b900b220840cb82c700a64c9c0954005a8f600b2000c037002600c45778001019e00ec002824b0892017412c83470199017600080cf013e03f42ef933512a6112424d921d04b60242002c0130062000401d80cf006e2bbc00280ad01da041c14c804d012608dc250825700ba04da056c0cf005a03bc04fc2590531001604f80130062000401d8071006e2bbc0568059016e10fc00280ed020e033614c804d029a033c000825504b6071404881d501832364b074005829a033c000829103a207cc12d8259038a024414c804f000a067cb0740b78062033c0698031029a027c03880ad00b2147414a82d3032e02c63f08ac4815b027c03880ad0a6209fc7cc86c0815b00c406980ce813f004c01880010076033c01b81f70896008c07b8013006207dc01b80010076112c067807100b20954060403b830208dc09d4031802602c4018876b0ece001a018c0b1002600ec01880cd000d00ee0d480b10dc6027c11e88fb12b600dc05681c50336004c0c083f90cc60a440e881fd03f206ac040829b054a112c3378647093223844749493125a25ac362820b02861a7c4b385f70f0e157a018c4e3035202c4371809f047a23dc4d38037015a07140278013030200c40768107017a03340d583490896077401180750a62229401d93772c061d3a04fc0b1006e02b405b809f019b07f448d409f8026001c04f811d020e0d1204fc0cd052207e414881d1005a02a405280f302da03ac0d180dd0c8e099c12c82632f32058c04f8183125624c433686cb26b6262c10d869f069a0d543e480df100e063a079c0ff0222050c4dd80f281ff00b40548bdb02fa050c08a40cd81da041c0bf80cd073a03aa05bc037016202b400980b701de00b44f08007022604b401185312b26149c02c8239138626e44108131022e03fc0d1818f0f92423411a41318cc606840fc88db02e103fe077824f01fd04b60098037025a02c2089c037002627840588113004604b609680ff81fe0514088412d889604fc08ac9bb0261044e01b80ef005a004c4f08007016214c402c88211e9e03fe0fc891a81b3213c01d97ad128d0306060818102da05bc06c80ed049d030606080ed020e03fc53f8933115a044c06680eb03ba1082089c093051d03fe0d5937b03890306148825b04b203040b380bd0356071439c804d0009030612c802d018203bc9bd80ea81ef14c406940d9805a03bc12c817e818300b40778259019902c6005808d11fe007a056c1eb059902ae0498095015500de01b828304f20b22042c0b7041d00de1a7803701fe000411b80f9026901760ba88c7015900de07f8001046e04d402e803b006e07f432e81b5001a0ab201bc05d0076004c00080c1000e044c3a2803705221c8429885352d2e021201bc00100ba1d1407f8237026a095406c801302f619340e881f900ce1f2c34d898526ee00da042d3e91b9500de12c95fd0109004e00980b1006e034e0168259041d02c623480ce800b1b1c0e8800519ee20cc25f82390a7e1efc35b94650355) (q (ReplayFast.packedGroup 6 0x1f64a4806680f700041104079800207fa03bc001071501d6000823080e7000437b406f80021c1a036c0010279019621f842280c710fc360402388ca008a02fc46700450176207802280b3115c01140518d4e008a027c4630045011e2dc8022805710dc01140258002087a00ec01d005600940c48450804b0094182832910da26242fa80032b7e564423b402b81da00aa020c4392f0900960c3801d803a00940ca81f0803b007400081d31846011c61a85f70081011e00e8833134a56fa020c01d29be2fec0f880412dca05ca020c5f50f0a04842ba401d98860104427801b27d20072020c1f1032206540a5403f80020324120403d870e29c40f181b280731e9476385b10d2626a44b682cf27e900de0119315005900c600086f080431adc011401f804614c401640178002074a002c00503f24dc200ac1ad0b6a200444a4005997a4d942dc866903420004126801504f607843cc8247085a09c400287f8802b011c334938700020934146800b2732080400b801f10062c2411c400f802e5adc00f4009801200044cc808727320802004cd2d08b6119c0208001096a1bdc24f8a5d0022002441093990f320a1ca51801b001e005418b8020802b528c00d85b90a92155c00a808306420086160914305ae434200ad4a305bd003e41094a300021bdc00882870f3216e42a4826b17c2020c2ab82de8013002400785b9277a004400a400f802200040078811065e1bfc4a687c2801f081417340098492000438185b90dee003c004808306424c5400d802122860b0416c926c804300440009315027a0cfc11c40098022000440885b90a920cbc004400f8f322502004c9ad039d001e35d8f4d047100160f482390d4e1c7a000c005000e003c0688009004200a408494df00020dfc1958013068500860048322803b310442a81f080130014003800f0196002400e94df1f3200b455b80cf13861b8c010802b0062008cb9a80b8806316f453096992536213c0c28191031a0bbc17e81ad1002023ca0c9690805700b462c818503e100860168873066d007655b8007000a003c0658f99262a09fc5248023007a00c4010400f801602341394007845a02341a7801d001e001c002816b003e00ac0ec82b704961d34027825b04aa095c12c8053097606940aa8157044600dc0208467083614fa01bc037047221342cc90852efa27c401340378fc201ba015c06d003d007613f800f869e007c0b5829100e2096412b82550052084407c802b052e0a640ba810900020f4c171828101ae1f9c6324007956e001c14880711f324c5412894df1492095c12c8a19044a03e414b82992bb607da003c27f04b2095c016800f00a6002c1a7820111fe0a6407880f5000d003e0e881fb001e0072015c005069e092a00ec1a506762adc02994df00160d3c10088b5006e0a5a006c191030a0c5411581ad2a1e07b2003c3f3000100160028007001a59f4300803f004600b428484e3003a122c02f8001005602bc196402b84b6096426e401d807e008c002802d0a12001c006967d09e20bcc55b8072801b00fc0118005005a142428380710049001e01f8023000a00b427e8507000e04e40c580291841001e01f8023000a00b427e8509005a00e40c882fa800b001c1a7800d000a01c400389ab007e008c2718029003a195c330805102060084015800b045a4ad401e808b09f613bc34b80d519010146000805100b211248b1822723e1016631a800080a32c8c000402b89c6008403d802b00ee014a015c447000200ac1198f38803b001400389ed001a01c41618029007e09fc1ac80210e8200f2006c27f1236001e002803f0046001c0679365003a27f400689eb0cce03e400b401d83fa07ec006c1690001001e00384e304a208bc00f866713d606da003c253000e01c401f8251001a07dc1428029007900360388050800f0694002807101da00fc2718017003e080c42785eb1006003400e825b04fe5be403192ff288e052c3608064800b00fc271800526be001c1a594893041001e003800880a308bc058816a800b1bd4271800500b900fe01f84e3000a00242088210807f016401684e300ea00fc4f08244807f014c02c802d00ea4c5400d807109c617a42f185ef02ae01e401f89b9143a042c005829f008a5004410847904be12941d78216807f055c0aa85ef262a006c014807100a2033c129825704aa0f1413f8297007e0c6c0f480d680f3054c02c802d00ea01c4271810b04b2033c4d5807c80eb01c403f807904a2014ca6f81530dda25840d089ab019d016607684e300e20164a6281c680b303b4271808500b2138c03a808080b301d402c80711356022413180e914f2026416f833b06250216271807501da016403880850112099ca6982c309221d040b28020811326ac4e189b908664c3c26d89f914761ccc2f586610cbe047c19c85c105550216271808181da0164067407584b2096c98740598866180c148805903f607f4051858b1f25019614281f680b30a440fd81fd08f1013e3b9853d04b2096c4c0404d919e4c9441e883b0e1615fc2bc817715c2176a01dc517004500e601681910072506ca2985b7156e00b46828185004600b40e482ff05dd00e6072803b110e2adcb3e80388077000c3ab812880730cc458d896e806f0e5418e89d70635006e038801a806b10ec9e640318d26) (ReplayFast.packedGroup 6 0x56f44b986a30052014c0058079031204643c2954d039100067cc8029000200b40c98026800b02240028f99032606140148208800b20cc003808900220944000808d045a002c03a86e7001216dc47795bf000a005400f8025094a002c009800111de001400787950f0a56fc3048125011a01d4029815300520064128805f043a095c0e6800c802b0044005812500a6054c0708089106600440038029045a023403a825100161b9c00488ef007610ec00c820f09c21c2c01083368013000c419801900660024748807b003a039c0204007811200441288007239600a4009800b02321b9c00a819300550056419801911de592402d87850f4206141158319002a0164025803b05dd000e0448017156e000c01c40178046000e0148195030e00fc0018f990085000e0c38195007e00bc19a8191006e004c0188017000617d467081290dc61e14271870b00a1005e02480171002015201cc1930079008e0c28044801f4eccb24800f008d005e1cd80170091008601c8020801f003c0118020803f0084007801e80bf003c03b400d801e003200ec01d0041006600c802080bb20e40104059993a008202bc00f062901562e58020802f003c00b4051a85e0082027c1410041012e38880208093003c6134045801e0bf2021c00f184900fe0078c20807b003c17c403589fe0082019c503004100c6349802080130024010402f90be0082015c2090037003c00d82f900aa056a013c185041100960158300802b0d3400a40238e6e021a00fc737009500361a6800c803b1cdc0324017869a0c42009d4df0025002639b8238800f003c0044005800a005c02f8023003a007c55b8f9904ea09ac190800701f6010c81281e31fbd0076016801d04ea0c0a00ec00b00e20074016801700b2097c1308255004a0bac0424025800a12cc067401d83a2005c011805f000a018400d803d0ee637ec0228059009e007408781e7134609aa00ec045005a005c02f805d010a048c4a6801105ce009c3e18034802f002c02280170cc200ba00bc053014e0802003c067000e3e0416c8f32800f00040038f7b002e090c126806d0cbe20840398f571e6600747c18f070e7e3dfc03e81a70cfe3d24030803311aa099cbf98f16802f00047be8017047e3c1c7ab80950d9215147bb8005801e001200bc0cf1efa001c7bd80171f061d14010c0710039005e799800700ce005c3b9808105ae003c9cc8f20802f001c7bd801d0e72096c7bf40078002022432c801700363e0c3b787e110423df40108f330c9e00fc7bc80251eee001c46e889d00a201bc0248f7f0d8e00c2028c00100363e0c3b78f7d0042033a01fc00100363e0c3b78f7d0042007411c80670e7a3dfc187806f1eea00fc7ab40258046003c0434021803a08fc0fe88b71e0e3d5c0318f7f0ab61cf47bb80231ef1001e799806705ae3c8400d8f830ede00040d781d100fa001c02b40178cb200040108017004a090c12680731eae3c1c03f80951efe014448a935b2c090146799800100ce0e0c1a6807d05ae22d47904025810600740b58a270dae201433a8068802f005c04180010fc220847be802500c61d6c0118f7f01163dda012c0210002019c0e881fd1e6601f416b800f1e4222d49cc834d1eee24641c140218106000401080250fc209d4031402580ce0f7c7c1402181060004010886d131209d40ed4021802e008c041801d0cb200840478f8300321e4c02880110049023e00b80231eee0004410875b1efa3dfc045c6c70ada3c1a010cf77003a00040e881fd00423ccc00c8a631f0620840244017810600740448f790a12005a041c76f0ee2185a040cf791ef63ddc22380a080ff019c799867500fe02cc16c8f8080ff3d5c0338f6506a6004c13280b480df19d436d8f3300ce0b6403e80b31f010196042800f80de0794005800f0ace0192007c06f001d01de4108077019e0014b43407790420b2a032c04504f900be259802e807f0e541a882150025005e19e86128027004c0418195011d004e7cc803f0052325c014803f0026024c00b801d007e21dc0c8807e802f00fc0c3809300ca17d43c2886d007e217c00b802917e60644adf8037136a2fda032c08b007d005e0498065002e020a032c195007f024c16e803f00ca01dc0d6808f0106015400b82d480ef024c0d8803e80cb0194176884f003651dc0d687b9002e4d3416a870b2876185c19e845305e201ae0c2808080cb213cadf801a807f0004047807705ba024c041803f067a539404182dd00ca2adc035403f803a0b6c19387a7007e019464e81850232051c0d6403f803a1a4c151884f0bea005c01f878505aa1ccc39782f101222bc4176407780ee024e04b80830126023a04bc09305ba025c00e801901322adc0d6409980020614032c609005206b4005822d00aa019416a4097956e22040d6818500fd024e04b801b0032007455b8b1b012501fe03f8616812f06540418097032200a40008c97001608b40328119006e00a458d801d066a1e940c393f517e625b42e1888317ee2fd404088ee812f00a4049c18717fd024643684c300f5023e01481890359022e01480128113000401640838052004c15f4065810623bc30984b9096e0cf4382804500c90076014801c809703b4025408781da3baa042c0ed0a7900b6599802c810714ac01640818a3e00b203fc5350059))) (q (ReplayFast.packedGroup 2 0xa40298013001600240a488010232150c2fb805d001a08ac17a83a70682260c4aa806b009900360018833000200640028007005200242fb854300a60524009880100ba02ec3d282ef009e0d02004c00305ca02ec0e44007800620cc0008019000a001c0ad952b05d1001e00188330002006401a8005101a) (q (ReplayFast.packedGroup 1 0xc7a001c003156e000c3048001000a5d9c1328128800b006402b4003800a000c00d400580520824001c1930111000600188330bfa00140008019000e) (ReplayFast.packedGroup 0 0x2240c8800119ae000a000c0031f32000409780010052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39905 : (runProg 6 (evenMask 217) (s39905,get4 s39905 0) p39905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3121 45),(R Z6962 u70 70),(R u1 Z3 1)⟩,⟨Z1030,Z4019,Z7629,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5268,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5996,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z183,(R u126 Z3304 126),Z7136,Z183⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4494,Z7783,(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1890,Z5390,Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z6346,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3564,Z7405,(R u16 Z371 16)⟩,⟨Z1394,Z4700,Z1394,Z1394⟩,⟨Z2064,Z5659,Z2064,Z2064⟩,⟨(R u126 Z2777 126),(R Z6716 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z775 u80 80),Z3773,Z7485,(R Z775 u80 80)⟩,⟨(R u26 Z1530 26),Z4868,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2225 43),Z5770,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),Z6846,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3195 126),(R Z6994 u70 70),(R u65 Z30 65)⟩,⟨(R u87 Z1083 87),Z4214,Z7706,(R u87 Z1083 87)⟩,⟨Z1780,Z5287,Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z6068 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3337,Z7198,(R u65 Z239 65)⟩,⟨(R u26 Z1255 26),Z4538,Z7817,(R u26 Z1255 26)⟩,⟨Z1962,Z5446,Z1962,Z1962⟩,⟨Z2653,Z6436,Z2653,Z2653⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z3615,Z7422,(R u26 (R u12 Z475 12) 26)⟩,⟨Z1420,Z4779,Z1420,Z1420⟩,⟨Z2085,Z5689,Z2085,Z2085⟩,⟨Z2818,Z6754,Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3824,Z7527,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,Z4886,Z1582,Z1582⟩,⟨Z2242,Z5792,Z2242,Z2242⟩,⟨Z2999,Z6868,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3237,(R Z7017 u70 70),(R u65 Z65 65)⟩,⟨(R u88 Z1123 88),Z4270,Z7736,(R u88 Z1123 88)⟩,⟨Z1840,Z5307,Z1840,Z1840⟩,⟨Z2522,Z6136,Z2522,Z2522⟩⟩,⟨⟨Z322,Z3390,Z7246,Z322⟩,⟨(R u26 Z1313 26),Z4573,Z7848,(R u26 Z1313 26)⟩,⟨Z2006,Z5467,Z2006,Z2006⟩,⟨Z2679,Z6536,Z2679,Z2679⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z3672,Z7451,(R u16 (R u12 Z577 12) 16)⟩,⟨(R (R Z1460 u76 76) u90 90),Z4803,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2101,Z5717,Z2101,Z2101⟩,⟨Z2846,Z6790,Z2846,Z2846⟩⟩,⟨⟨Z960,Z3866,Z7560,Z960⟩,⟨Z1610,Z5202,Z1610,Z1610⟩,⟨(R u107 Z2276 107),Z5825,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3053,(R Z6892 u70 70),Z3053,Z3053⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3283,Z7069,(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4332,Z7759,(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1873,Z5360,Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z6310,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3500,Z7268,(R u87 Z342 87)⟩,⟨(R u26 Z1330 26),Z4632,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2048,Z5487,Z2048,Z2048⟩,⟨Z2731,Z6628,Z2731,Z2731⟩⟩,⟨⟨(R u109 Z664 109),Z3718,Z7468,(R u109 Z664 109)⟩,⟨Z1497,Z4849,Z1497,Z1497⟩,⟨Z2179,Z5751,Z2179,Z2179⟩,⟨(R u88 Z2875 88),Z6814,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z1004,Z3984,Z7598,Z1004⟩,⟨(R u16 Z1644 16),Z5247,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u109 Z2320 109),Z5854,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,(R Z6937 u70 70),Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u109 Z3141 109) 126),(R Z6967 u70 70),(R u1 Z18 1)⟩,⟨(R u88 Z1034 88),Z4031,Z7689,(R u88 Z1034 88)⟩,⟨Z1754,Z5272,Z1754,Z1754⟩,⟨Z2435,Z6012,Z2435,Z2435⟩⟩,⟨⟨Z190,Z3309,Z7141,Z190⟩,⟨(R u88 Z1238 88),Z4502,Z7787,(R u88 Z1238 88)⟩,⟨(R u45 Z1904 45),Z5396,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2633,Z6368,Z2633,Z2633⟩⟩,⟨⟨(R u88 Z398 88),Z3572,Z7409,(R u88 Z398 88)⟩,⟨Z1399,Z4718,Z1399,Z1399⟩,⟨Z2068,Z5664,Z2068,Z2068⟩,⟨Z2783,(R Z6722 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z3795,Z7491,(R u16 (R u12 Z784 12) 16)⟩,⟨(R u126 Z1549 126),Z4872,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2229 107),Z5775,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u26 Z2950 26),Z6851,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3205 u110 110) 126),(R Z6998 u70 70),Z35⟩,⟨Z1101,Z4224,Z7711,Z1101⟩,⟨(R u43 Z1789 43),Z5292,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R Z6078 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3353,Z7211,Z263⟩,⟨Z1293,Z4550,Z7826,Z1293⟩,⟨Z1967,Z5450,Z1967,Z1967⟩,⟨Z2663,Z6448,Z2663,Z2663⟩⟩,⟨⟨Z512,Z3620,Z7438,Z512⟩,⟨(R u26 Z1424 26),Z4784,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2089,Z5701,Z2089,Z2089⟩,⟨Z2827,Z6762,Z2827,Z2827⟩⟩,⟨⟨Z883,Z3828,Z7533,Z883⟩,⟨Z1591,Z4891,Z1591,Z1591⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5801,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u43 Z3018 43),Z6872,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3261,(R Z7025 u70 70),(R Z87 u70 70)⟩,⟨Z1130,Z4284,Z7740,Z1130⟩,⟨Z1850,Z5316,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6194,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3436,Z7251,(R Z326 u23 23)⟩,⟨(R u26 Z1317 26),Z4578,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2020,Z5472,Z2020,Z2020⟩,⟨(R u49 Z2688 49),Z6549,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z618,Z3683,Z7455,Z618⟩,⟨(R Z1464 u76 76),Z4807,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5725,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2857,Z6796,Z2857,Z2857⟩⟩,⟨⟨(R u87 Z979 87),Z3881,Z7579,(R u87 Z979 87)⟩,⟨(R u87 Z1616 87),Z5207,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2299 45),Z5831,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,(R Z6903 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z139,(R u126 Z3291 126),Z7077,Z139⟩,⟨(R u87 Z1188 87),Z4351,Z7764,(R u87 Z1188 87)⟩,⟨Z1877,Z5372,Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6318,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3506,Z7277,(R u87 Z346 87)⟩,⟨Z1362,Z4652,Z1362,Z1362⟩,⟨Z2052,Z5494,Z2052,Z2052⟩,⟨Z2750,Z6650,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z3724,Z7473,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1503,Z4854,Z1503,Z1503⟩,⟨(R Z2202 u110 110),Z5756,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u88 Z2881 88),Z6833,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z1015 u24 24),Z4003,Z7602,(R Z1015 u24 24)⟩,⟨(R u88 Z1656 88),Z5254,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 Z2324 109),Z5861,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,(R Z6941 u70 70),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3150 109),(R Z6982 u70 70),(R u65 Z22 65)⟩,⟨Z1051,Z4036,Z7694,Z1051⟩,⟨Z1769,Z5277,Z1769,Z1769⟩,⟨(R Z2482 u110 110),(R Z6042 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z194,Z3318,Z7188,Z194⟩,⟨(R u88 Z1242 88),Z4516,Z7792,(R u88 Z1242 88)⟩,⟨(R u109 Z1930 109),Z5408,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2642,Z6410,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z437 65),Z3579,Z7414,(R u65 Z437 65)⟩,⟨Z1411,Z4769,Z1411,Z1411⟩,⟨Z2077,Z5669,Z2077,Z2077⟩,⟨Z2795,(R Z6727 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z3810,Z7512,(R u16 (R u12 Z794 12) 16)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z4877,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2234 107),Z5780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2966 26),Z6855,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R Z3210 u110 110) 126),(R Z7002 u70 70),(R u1 Z39 1)⟩,⟨Z1105,Z4236,Z7723,Z1105⟩,⟨Z1807,Z5297,Z1807,Z1807⟩,⟨(R u113 Z2514 113),(R Z6094 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3373,Z7219,(R Z271 u14 14)⟩,⟨(R Z1304 u90 90),Z4558,Z7834,(R Z1304 u90 90)⟩,⟨Z1975,Z5455,Z1975,Z1975⟩,⟨Z2671,Z6502,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z551 107),Z3639,Z7442,(R u107 Z551 107)⟩,⟨(R u26 Z1428 26),Z4792,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2093,Z5708,Z2093,Z2093⟩,⟨(R u87 Z2832 87),Z6782,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z930 u90 90),Z3854,Z7537,(R Z930 u90 90)⟩,⟨Z1602,Z4897,Z1602,Z1602⟩,⟨(R u43 Z2250 43),Z5810,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3035 107),Z6877,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3269,(R Z7030 u70 70),(R u1 Z92 1)⟩,⟨Z1139,Z4300,Z7745,Z1139⟩,⟨Z1859,Z5320,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6214,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3463,Z7256,Z331⟩,⟨(R u26 Z1321 26),Z4588,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2026,Z5476,Z2026,Z2026⟩,⟨(R u113 Z2712 113),Z6564,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3690,Z7459,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,Z4812,Z1468,Z1468⟩,⟨Z2155,Z5735,Z2155,Z2155⟩,⟨(R Z2865 u24 24),Z6802,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z989,Z3885,Z7587,Z989⟩,⟨Z1625,Z5213,Z1625,Z1625⟩,⟨(R u45 Z2307 45),Z5838,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3075,(R Z6909 u70 70),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z160,Z3295,Z7086,Z160⟩,⟨(R u87 Z1194 87),Z4358,Z7772,(R u87 Z1194 87)⟩,⟨Z1882,Z5377,Z1882,Z1882⟩,⟨(R u49 Z2587 49),Z6328,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3521,Z7286,(R u16 Z355 16)⟩,⟨Z1385,Z4672,Z1385,Z1385⟩,⟨Z2056,Z5499,Z2056,Z2056⟩,⟨(R Z2759 u62 62),Z6670,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z724,Z3758,Z7477,Z724⟩,⟨Z1514,Z4859,Z1514,Z1514⟩,⟨(R u43 Z2211 43),Z5761,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u88 Z2885 88),Z6838,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u88 Z1021 88),Z4008,Z7613,(R u88 Z1021 88)⟩,⟨(R u88 Z1666 88),Z5259,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5870,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3098,(R Z6945 u70 70),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3188 126),(R Z6990 u70 70),(R u65 Z26 65)⟩,⟨Z1067,Z4048,Z7700,Z1067⟩,⟨Z1774,Z5281,Z1774,Z1774⟩,⟨(R Z2486 u80 80),(R Z6058 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z231 65),Z3322,Z7193,(R u65 Z231 65)⟩,⟨(R u88 Z1246 88),Z4528,Z7799,(R u88 Z1246 88)⟩,⟨Z1943,Z5414,Z1943,Z1943⟩,⟨Z2648,Z6422,Z2648,Z2648⟩⟩,⟨⟨Z459,Z3601,Z7418,Z459⟩,⟨(R u26 Z1415 26),Z4775,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2081,Z5677,Z2081,Z2081⟩,⟨(R Z2811 u23 23),Z6739,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3820,Z7520,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,Z4882,Z1575,Z1575⟩,⟨(R u107 Z2238 107),Z5787,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2984 126),Z6863,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3232,(R Z7006 u70 70),(R u1 Z44 1)⟩,⟨Z1115,Z4244,Z7732,Z1115⟩,⟨(R u107 Z1827 107),Z5302,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6110,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3382,Z7239,Z309⟩,⟨(R u26 Z1309 26),Z4566,Z7842,(R u26 Z1309 26)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5463,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2675,Z6526,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z558 107),Z3653,Z7447,(R u107 Z558 107)⟩,⟨Z1444,Z4796,Z1444,Z1444⟩,⟨Z2097,Z5712,Z2097,Z2097⟩,⟨Z2841,Z6786,Z2841,Z2841⟩⟩,⟨⟨(R Z934 u90 90),Z3861,Z7553,(R Z934 u90 90)⟩,⟨(R u87 Z1606 87),Z5193,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2270 107),Z5818,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3044 107),Z6883,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3273,(R Z7035 u70 70),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4324,Z7754,(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1866,Z5324,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6298,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z335,Z3491,Z7260,Z335⟩,⟨(R u26 Z1325 26),Z4608,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2043,Z5481,Z2043,Z2043⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3712,Z7464,(R u109 Z657 109)⟩,⟨Z1487,Z4844,Z1487,Z1487⟩,⟨Z2175,Z5744,Z2175,Z2175⟩,⟨(R u88 Z2870 88),Z6809,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z997,Z3895,Z7593,Z997⟩,⟨Z1632,Z5217,Z1632,Z1632⟩,⟨(R u45 Z2311 45),Z5847,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3082,(R Z6932 u70 70),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z174,Z3300,Z7103,Z174⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4474,Z7777,(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1886,Z5382,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6338,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3531,Z7398,(R u16 Z362 16)⟩,⟨Z1390,Z4684,Z1390,Z1390⟩,⟨Z2060,Z5505,Z2060,Z2060⟩,⟨(R u126 Z2771 126),Z6698,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z764,Z3763,Z7481,Z764⟩,⟨Z1519,Z4863,Z1519,Z1519⟩,⟨(R u43 Z2217 43),Z5765,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2902 49),Z6842,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 Z1026 88),Z4012,Z7623,(R u88 Z1026 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5263,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5972,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3102,(R Z6955 u70 70),Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 (R u109 Z3134 109) 126),(R Z6963 u70 70),(R u1 Z4 1)⟩,⟨Z1031,Z4020,Z7631,Z1031⟩,⟨Z1731,Z5269,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6002,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z186,(R u126 Z3305 126),Z7138,Z186⟩,⟨(R u88 (R u87 Z1235 87) 88),Z4496,Z7784,(R u88 (R u87 Z1235 87) 88)⟩,⟨(R u45 Z1892 45),Z5392,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6348,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3568,Z7406,(R u88 Z385 88)⟩,⟨Z1395,Z4706,Z1395,Z1395⟩,⟨Z2065,Z5660,Z2065,Z2065⟩,⟨(R u126 Z2778 126),(R Z6718 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z776,Z3774,Z7486,Z776⟩,⟨(R (R Z1543 u14 14) u62 62),Z4869,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2226 107),Z5771,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z6847,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3197 126),(R Z6995 u70 70),(R u65 Z31 65)⟩,⟨Z1093,Z4215,Z7707,Z1093⟩,⟨Z1781,Z5288,Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R Z6070 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3339,Z7199,(R Z244 u70 70)⟩,⟨(R u26 Z1260 26),Z4540,Z7818,(R u26 Z1260 26)⟩,⟨Z1964,Z5447,Z1964,Z1964⟩,⟨Z2654,Z6438,Z2654,Z2654⟩⟩,⟨⟨(R u78 Z492 78),Z3616,Z7434,(R u78 Z492 78)⟩,⟨(R u12 Z1421 12),Z4780,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2086,Z5690,Z2086,Z2086⟩,⟨Z2821,Z6756,Z2821,Z2821⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3825,Z7530,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z4888,Z1584,Z1584⟩,⟨(R u43 Z2243 43),Z5797,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3002 43),Z6869,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3246,(R Z7021 u70 70),(R u65 Z69 65)⟩,⟨(R u88 Z1125 88),Z4274,Z7737,(R u88 Z1125 88)⟩,⟨Z1841,Z5309,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z6174,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3432,Z7247,(R Z323 u23 23)⟩,⟨(R u26 Z1314 26),Z4574,Z7851,(R u26 Z1314 26)⟩,⟨Z2012,Z5468,Z2012,Z2012⟩,⟨Z2680,Z6538,Z2680,Z2680⟩⟩,⟨⟨(R u12 Z579 12),Z3675,Z7452,(R u12 Z579 12)⟩,⟨(R Z1461 u90 90),Z4804,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5719,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2848,Z6791,Z2848,Z2848⟩⟩,⟨⟨(R Z962 u23 23),Z3868,Z7562,(R Z962 u23 23)⟩,⟨(R u87 Z1612 87),Z5203,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2294 u76 76),Z5827,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3057,(R Z6895 u70 70),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3284,Z7071,(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4344,Z7761,(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1874,Z5363,Z1874,Z1874⟩,⟨(R u113 Z2555 113),Z6312,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3501,Z7270,(R u87 Z343 87)⟩,⟨(R u26 Z1333 26),Z4636,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2049,Z5488,Z2049,Z2049⟩,⟨Z2734,Z6630,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z703 78),Z3719,Z7469,(R u78 Z703 78)⟩,⟨Z1498,Z4850,Z1498,Z1498⟩,⟨Z2196,Z5753,Z2196,Z2196⟩,⟨(R u88 Z2876 88),Z6817,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z1005,Z3986,Z7599,Z1005⟩,⟨(R Z1647 u24 24),Z5248,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3091,(R Z6938 u70 70),Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3143 109),(R Z6968 u70 70),(R u65 Z19 65)⟩,⟨Z1035,Z4032,Z7691,Z1035⟩,⟨Z1755,Z5273,Z1755,Z1755⟩,⟨(R u16 Z2455 16),Z6014,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z191 u76 76),Z3310,Z7144,(R Z191 u76 76)⟩,⟨(R u88 Z1239 88),Z4504,Z7788,(R u88 Z1239 88)⟩,⟨(R u109 Z1918 109),Z5398,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2635,Z6378,Z2635,Z2635⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3574,Z7410,(R (R Z401 u70 70) u80 80)⟩,⟨Z1407,Z4720,Z1407,Z1407⟩,⟨Z2069,Z5666,Z2069,Z2069⟩,⟨Z2787,(R Z6723 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z785 16),Z3799,Z7492,(R u16 Z785 16)⟩,⟨(R u78 Z1553 78),Z4873,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2230 107),Z5776,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u26 Z2956 26),Z6852,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3207 u110 110) 126),(R Z6999 u70 70),(R u1 Z36 1)⟩,⟨Z1102,Z4228,Z7714,Z1102⟩,⟨(R u43 Z1792 43),Z5293,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2511 113),(R Z6082 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3357,Z7214,(R Z268 u14 14)⟩,⟨Z1296,Z4552,Z7828,Z1296⟩,⟨Z1969,Z5451,Z1969,Z1969⟩,⟨Z2665,Z6494,Z2665,Z2665⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3632,Z7439,(R u43 (R u12 Z519 12) 43)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z4788,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2090,Z5702,Z2090,Z2090⟩,⟨(R u87 Z2828 87),Z6763,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u26 Z894 26),Z3829,Z7534,(R u26 Z894 26)⟩,⟨(R Z1593 u23 23),Z4893,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u43 Z2247 43),Z5804,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),Z6873,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z88,Z3262,(R Z7026 u70 70),Z88⟩,⟨(R u88 Z1132 88),Z4288,Z7742,(R u88 Z1132 88)⟩,⟨Z1853,Z5317,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6198,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3437,Z7252,Z328⟩,⟨(R u26 Z1318 26),Z4580,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2021,Z5473,Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z6554,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3684,Z7456,(R u45 Z634 45)⟩,⟨(R (R Z1465 u76 76) u90 90),Z4808,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5728,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2861,Z6797,Z2861,Z2861⟩⟩,⟨⟨(R u87 Z980 87),Z3882,Z7583,(R u87 Z980 87)⟩,⟨Z1617,Z5210,Z1617,Z1617⟩,⟨(R u45 Z2300 45),Z5832,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3070,(R Z6904 u70 70),Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z141,(R u126 Z3292 126),Z7078,Z141⟩,⟨(R u87 Z1189 87),Z4352,Z7765,(R u87 Z1189 87)⟩,⟨Z1878,Z5373,Z1878,Z1878⟩,⟨Z2575,Z6320,Z2575,Z2575⟩⟩,⟨⟨Z348,Z3512,Z7279,Z348⟩,⟨Z1365,Z4656,Z1365,Z1365⟩,⟨Z2053,Z5495,Z2053,Z2053⟩,⟨(R Z2755 u62 62),Z6654,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z3733,Z7474,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1509,Z4855,Z1509,Z1509⟩,⟨(R Z2203 u110 110),Z5757,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u88 Z2882 88),Z6834,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z1016 88),Z4004,Z7603,(R u88 Z1016 88)⟩,⟨(R u88 Z1660 88),Z5255,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 Z2325 109),Z5863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3095,(R Z6942 u70 70),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3151 109),(R Z6983 u70 70),(R u65 Z23 65)⟩,⟨(R Z1063 u23 23),Z4039,Z7695,(R Z1063 u23 23)⟩,⟨Z1770,Z5278,Z1770,Z1770⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6044 u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3319,Z7189,(R u1 Z195 1)⟩,⟨(R u88 Z1243 88),Z4518,Z7793,(R u88 Z1243 88)⟩,⟨(R u109 Z1931 109),Z5409,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),Z3591,Z7415,(R u65 Z440 65)⟩,⟨Z1412,Z4772,Z1412,Z1412⟩,⟨Z2078,Z5671,Z2078,Z2078⟩,⟨Z2801,(R Z6729 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z3813,Z7513,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z4878,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2235 107),Z5782,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2973 126),Z6857,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3211,(R Z7003 u70 70),(R u1 Z40 1)⟩,⟨Z1112,Z4238,Z7728,Z1112⟩,⟨(R u107 Z1815 107),Z5298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z6096 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3375,Z7223,(R Z272 u14 14)⟩,⟨(R Z1305 u90 90),Z4560,Z7835,(R Z1305 u90 90)⟩,⟨Z1981,Z5457,Z1981,Z1981⟩,⟨Z2672,Z6504,Z2672,Z2672⟩⟩,⟨⟨(R u107 Z554 107),Z3641,Z7443,(R u107 Z554 107)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z4793,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨Z2094,Z5709,Z2094,Z2094⟩,⟨(R u87 Z2833 87),Z6783,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z931 u90 90),Z3858,Z7538,(R Z931 u90 90)⟩,⟨(R u87 Z1603 87),Z4898,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5811,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3037 107),Z6878,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3270,(R Z7031 u70 70),(R u1 Z100 1)⟩,⟨(R Z1146 u70 70),Z4302,Z7746,(R Z1146 u70 70)⟩,⟨Z1862,Z5321,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6218,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3465,Z7257,(R u87 Z332 87)⟩,⟨(R u26 Z1322 26),Z4592,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2032,Z5477,Z2032,Z2032⟩,⟨(R u113 Z2713 113),Z6566,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3691,Z7460,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,Z4838,Z1471,Z1471⟩,⟨Z2169,Z5739,Z2169,Z2169⟩,⟨(R Z2866 u24 24),Z6803,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z991,Z3886,Z7588,Z991⟩,⟨(R u16 Z1628 16),Z5214,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2308 45),Z5840,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3076,(R Z6911 u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3296,Z7091,(R u12 Z161 12)⟩,⟨(R u87 Z1200 87),Z4360,Z7774,(R u87 Z1200 87)⟩,⟨Z1883,Z5378,Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6332,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z3524,Z7288,Z357⟩,⟨Z1387,Z4674,Z1387,Z1387⟩,⟨Z2057,Z5500,Z2057,Z2057⟩,⟨(R u126 Z2762 126),Z6672,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z729 16),Z3759,Z7478,(R u16 Z729 16)⟩,⟨Z1515,Z4860,Z1515,Z1515⟩,⟨(R u43 Z2212 43),Z5762,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2886 88),Z6839,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u88 Z1022 88),Z4009,Z7614,(R u88 Z1022 88)⟩,⟨(R u88 Z1669 88),Z5260,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u45 Z2330 45),(R Z5954 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3099,(R Z6949 u70 70),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3189 126),(R Z6991 u70 70),(R u65 Z27 65)⟩,⟨(R Z1068 u23 23),Z4192,Z7701,(R Z1068 u23 23)⟩,⟨Z1775,Z5282,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z6060 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3325,Z7194,(R u65 Z232 65)⟩,⟨(R u88 Z1247 88),Z4532,Z7803,(R u88 Z1247 88)⟩,⟨Z1955,Z5416,Z1955,Z1955⟩,⟨Z2650,Z6426,Z2650,Z2650⟩⟩,⟨⟨(R u12 Z463 12),Z3608,Z7419,(R u12 Z463 12)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z4776,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨Z2082,Z5683,Z2082,Z2082⟩,⟨(R Z2812 u23 23),Z6742,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3821,Z7521,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,Z4883,Z1576,Z1576⟩,⟨(R u107 Z2239 107),Z5789,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,Z6864,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3234,(R Z7007 u70 70),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),Z4250,Z7733,(R Z1117 u24 24)⟩,⟨(R u107 Z1828 107),Z5303,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z6112,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z315,Z3384,Z7240,Z315⟩,⟨(R u26 Z1310 26),Z4568,Z7844,(R u26 Z1310 26)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5464,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2676,Z6528,Z2676,Z2676⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z3654,Z7448,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1446,Z4798,Z1446,Z1446⟩,⟨Z2098,Z5713,Z2098,Z2098⟩,⟨Z2842,Z6787,Z2842,Z2842⟩⟩,⟨⟨(R Z957 u23 23),Z3862,Z7557,(R Z957 u23 23)⟩,⟨(R u87 Z1607 87),Z5197,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 Z2271 107),Z5819,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3045 107),(R Z6886 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3274,(R Z7036 u70 70),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4326,Z7755,(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1867,Z5326,Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z6300,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3495,Z7261,(R u87 Z336 87)⟩,⟨(R u26 Z1326 26),Z4612,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2044,Z5482,Z2044,Z2044⟩,⟨(R u113 Z2720 113),Z6598,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3713,Z7465,(R u109 Z659 109)⟩,⟨Z1488,Z4845,Z1488,Z1488⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨Z2871,Z6811,Z2871,Z2871⟩⟩,⟨⟨Z998,Z3934,Z7595,Z998⟩,⟨(R u16 Z1635 16),Z5218,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 Z2312 45),Z5849,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3083,(R Z6933 u70 70),Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z177,(R u126 Z3301 126),Z7118,Z177⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4476,Z7778,(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1887,Z5385,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6340,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3533,Z7400,(R u16 Z364 16)⟩,⟨Z1391,Z4694,Z1391,Z1391⟩,⟨Z2061,Z5507,Z2061,Z2061⟩,⟨(R u126 Z2774 126),Z6708,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z772 u80 80),Z3765,Z7482,(R Z772 u80 80)⟩,⟨(R u26 Z1520 26),Z4864,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2222 43),Z5767,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),Z6843,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 Z1027 88),Z4015,Z7626,(R u88 Z1027 88)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5264,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5976,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3103,(R Z6957 u70 70),Z3103,Z3103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R u109 Z3137 109) 126),(R Z6965 u70 70),(R u1 Z8 1)⟩,⟨(R u88 Z1032 88),Z4029,Z7632,(R u88 Z1032 88)⟩,⟨Z1742,Z5270,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6006,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z188 u76 76),(R u126 Z3306 126),Z7139,(R Z188 u76 76)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4498,Z7785,(R u88 (R u87 Z1236 87) 88)⟩,⟨(R u45 Z1898 45),Z5393,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,Z6350,Z2626,Z2626⟩⟩,⟨⟨Z386,Z3569,Z7407,Z386⟩,⟨Z1397,Z4708,Z1397,Z1397⟩,⟨Z2066,Z5662,Z2066,Z2066⟩,⟨Z2779,(R Z6720 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z3793,Z7487,(R u16 (R u12 Z782 12) 16)⟩,⟨Z1547,Z4870,Z1547,Z1547⟩,⟨(R u107 Z2227 107),Z5773,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3199 126),(R Z6996 u70 70),(R u65 Z32 65)⟩,⟨Z1095,Z4216,Z7709,Z1095⟩,⟨Z1782,Z5289,Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z6072 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z250,Z3351,Z7200,Z250⟩,⟨Z1280,Z4542,Z7819,Z1280⟩,⟨Z1965,Z5448,Z1965,Z1965⟩,⟨Z2659,Z6442,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z503 78),Z3617,Z7435,(R u78 Z503 78)⟩,⟨Z1422,Z4781,Z1422,Z1422⟩,⟨Z2087,Z5694,Z2087,Z2087⟩,⟨(R u87 Z2822 87),Z6758,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3826,Z7531,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z4889,Z1585,Z1585⟩,⟨(R u43 Z2244 43),Z5798,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),Z6870,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3258,(R Z7022 u70 70),(R u65 Z70 65)⟩,⟨Z1126,Z4276,Z7738,Z1126⟩,⟨Z1847,Z5311,Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3433,Z7248,(R Z324 u23 23)⟩,⟨(R u26 Z1315 26),Z4575,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2017,Z5469,Z2017,Z2017⟩,⟨Z2681,Z6540,Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3680,Z7453,(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R Z1462 u76 76) u90 90),Z4805,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5721,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2851,Z6792,Z2851,Z2851⟩⟩,⟨⟨(R u87 Z967 87),Z3875,Z7566,(R u87 Z967 87)⟩,⟨(R u87 Z1613 87),Z5204,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2297 45),Z5828,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3063,(R Z6897 u70 70),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3286 u62 62),Z7073,(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4349,Z7762,(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1875,Z5368,Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z6314,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z344,Z3503,Z7271,Z344⟩,⟨Z1360,Z4640,Z1360,Z1360⟩,⟨Z2050,Z5491,Z2050,Z2050⟩,⟨Z2737,Z6634,Z2737,Z2737⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z3721,Z7470,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1499,Z4851,Z1499,Z1499⟩,⟨Z2197,Z5754,Z2197,Z2197⟩,⟨Z2877,Z6829,Z2877,Z2877⟩⟩,⟨⟨Z1009,Z3989,Z7600,Z1009⟩,⟨Z1652,Z5249,Z1652,Z1652⟩,⟨(R u109 Z2322 109),Z5857,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,(R Z6939 u70 70),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3145 109),(R Z6969 u70 70),(R u65 Z20 65)⟩,⟨Z1039,Z4034,Z7692,Z1039⟩,⟨Z1756,Z5274,Z1756,Z1756⟩,⟨Z2456,Z6026,Z2456,Z2456⟩⟩,⟨⟨(R Z192 u76 76),Z3315,Z7158,(R Z192 u76 76)⟩,⟨(R u88 Z1240 88),Z4510,Z7790,(R u88 Z1240 88)⟩,⟨(R u109 Z1924 109),Z5400,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2636,Z6384,Z2636,Z2636⟩⟩,⟨⟨Z406,Z3575,Z7412,Z406⟩,⟨Z1408,Z4728,Z1408,Z1408⟩,⟨Z2072,Z5667,Z2072,Z2072⟩,⟨Z2790,(R Z6724 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u16 Z786 16),Z3800,Z7497,(R u16 Z786 16)⟩,⟨(R u126 Z1554 126),Z4875,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u107 Z2232 107),Z5778,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,Z6853,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3208 u110 110) 126),(R Z7000 u70 70),(R u1 Z37 1)⟩,⟨Z1103,Z4232,Z7721,Z1103⟩,⟨(R u43 Z1793 43),Z5294,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),(R Z6086 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3359,Z7217,(R Z269 u14 14)⟩,⟨(R Z1301 u90 90),Z4554,Z7832,(R Z1301 u90 90)⟩,⟨Z1970,Z5453,Z1970,Z1970⟩,⟨Z2668,Z6496,Z2668,Z2668⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3633,Z7440,(R u43 (R u12 Z522 12) 43)⟩,⟨(R u26 Z1426 26),Z4789,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2091,Z5704,Z2091,Z2091⟩,⟨Z2830,Z6779,Z2830,Z2830⟩⟩,⟨⟨(R u26 Z900 26),Z3830,Z7535,(R u26 Z900 26)⟩,⟨Z1599,Z4894,Z1599,Z1599⟩,⟨(R u43 Z2248 43),Z5807,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3031 107),Z6875,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3263,(R Z7027 u70 70),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),Z4294,Z7743,(R u88 Z1134 88)⟩,⟨Z1856,Z5318,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3439,Z7253,(R u87 Z329 87)⟩,⟨(R u26 Z1319 26),Z4586,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2023,Z5474,Z2023,Z2023⟩,⟨Z2705,Z6556,Z2705,Z2705⟩⟩,⟨⟨(R u45 Z637 45),Z3686,Z7457,(R u45 Z637 45)⟩,⟨Z1466,Z4809,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5729,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2863 u24 24),Z6800,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z982,Z3883,Z7584,Z982⟩,⟨(R u87 Z1618 87),Z5211,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2301 45),Z5834,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3073,(R Z6907 u70 70),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R u126 Z3293 126),Z7080,(R u12 Z158 12)⟩,⟨(R u87 Z1190 87),Z4354,Z7768,(R u87 Z1190 87)⟩,⟨Z1879,Z5374,Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6322,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z3517,Z7281,Z353⟩,⟨Z1371,Z4660,Z1371,Z1371⟩,⟨Z2054,Z5496,Z2054,Z2054⟩,⟨(R Z2756 u62 62),Z6658,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z3735,Z7475,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1510,Z4856,Z1510,Z1510⟩,⟨(R Z2204 u110 110),Z5758,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2883,Z6835,Z2883,Z2883⟩⟩,⟨⟨Z1018,Z4006,Z7604,Z1018⟩,⟨(R u88 Z1662 88),Z5257,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u109 Z2326 109),Z5865,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3096,(R Z6943 u70 70),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3185 126),(R Z6986 u70 70),(R u65 Z24 65)⟩,⟨(R Z1064 u23 23),Z4040,Z7696,(R Z1064 u23 23)⟩,⟨Z1771,Z5279,Z1771,Z1771⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6050 u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z200 1),Z3320,Z7191,(R u1 Z200 1)⟩,⟨(R u88 Z1244 88),Z4520,Z7795,(R u88 Z1244 88)⟩,⟨(R u109 Z1936 109),Z5411,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2646,Z6416,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z446 65),Z3598,Z7416,(R u65 Z446 65)⟩,⟨Z1413,Z4773,Z1413,Z1413⟩,⟨Z2079,Z5672,Z2079,Z2079⟩,⟨(R Z2809 u23 23),(R Z6730 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z3816,Z7517,(R u16 (R u12 Z796 12) 16)⟩,⟨Z1572,Z4879,Z1572,Z1572⟩,⟨(R u107 Z2236 107),Z5783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z2978 126),Z6859,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3216,(R Z7004 u70 70),(R u1 Z41 1)⟩,⟨Z1113,Z4240,Z7729,Z1113⟩,⟨(R u107 Z1818 107),Z5299,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z6098 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3378,Z7226,(R Z273 u14 14)⟩,⟨Z1306,Z4562,Z7839,Z1306⟩,⟨(R Z1990 u110 110),Z5459,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2673,Z6518,Z2673,Z2673⟩⟩,⟨⟨(R u107 Z556 107),Z3649,Z7444,(R u107 Z556 107)⟩,⟨(R u12 Z1432 12),Z4794,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2095,Z5710,Z2095,Z2095⟩,⟨Z2834,Z6784,Z2834,Z2834⟩⟩,⟨⟨Z932,Z3859,Z7542,Z932⟩,⟨Z1604,Z4900,Z1604,Z1604⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5815,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3041 107),Z6879,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3271,(R Z7032 u70 70),(R u1 Z101 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4304,Z7750,(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1863,Z5322,Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6294,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z333,Z3488,Z7258,Z333⟩,⟨(R u26 Z1323 26),Z4600,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2038,Z5478,Z2038,Z2038⟩,⟨(R u113 Z2714 113),Z6568,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3707,Z7462,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1477,Z4839,Z1477,Z1477⟩,⟨Z2172,Z5740,Z2172,Z2172⟩,⟨Z2867,Z6805,Z2867,Z2867⟩⟩,⟨⟨Z992,Z3888,Z7590,Z992⟩,⟨Z1629,Z5215,Z1629,Z1629⟩,⟨(R u45 Z2309 45),Z5843,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3077,(R Z6913 u70 70),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z164,Z3297,Z7097,Z164⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4470,Z7775,(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1884,Z5379,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6334,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3525,Z7289,(R u16 Z358 16)⟩,⟨Z1388,Z4676,Z1388,Z1388⟩,⟨Z2058,Z5502,Z2058,Z2058⟩,⟨(R u126 Z2768 126),Z6694,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u16 Z732 16),Z3761,Z7479,(R u16 Z732 16)⟩,⟨Z1516,Z4861,Z1516,Z1516⟩,⟨(R u43 Z2213 43),Z5763,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2887,Z6840,Z2887,Z2887⟩⟩,⟨⟨Z1024,Z4010,Z7617,Z1024⟩,⟨(R Z1674 u80 80),Z5261,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u45 Z2331 45),Z5962,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3100,(R Z6950 u70 70),Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3191 126),(R Z6992 u70 70),(R u65 Z28 65)⟩,⟨(R u87 Z1072 87),Z4210,Z7703,(R u87 Z1072 87)⟩,⟨Z1778,Z5284,Z1778,Z1778⟩,⟨(R u49 Z2495 49),(R Z6062 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3328,Z7196,(R u65 Z233 65)⟩,⟨(R u88 Z1253 88),Z4534,Z7804,(R u88 Z1253 88)⟩,⟨Z1956,Z5444,Z1956,Z1956⟩,⟨Z2651,Z6430,Z2651,Z2651⟩⟩,⟨⟨(R u26 Z469 26),Z3613,Z7420,(R u26 Z469 26)⟩,⟨(R u26 Z1417 26),Z4777,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2083,Z5684,Z2083,Z2083⟩,⟨(R Z2813 u23 23),Z6749,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3822,Z7522,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,Z4884,Z1578,Z1578⟩,⟨(R u107 Z2240 107),Z5790,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2989 126),Z6865,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3235,(R Z7008 u70 70),(R u65 Z63 65)⟩,⟨(R Z1121 u24 24),Z4252,Z7734,(R Z1121 u24 24)⟩,⟨Z1833,Z5304,Z1833,Z1833⟩,⟨(R u113 Z2520 113),Z6118,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z318,Z3385,Z7242,Z318⟩,⟨(R u26 Z1311 26),Z4570,Z7845,(R u26 Z1311 26)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5465,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2677,Z6530,Z2677,Z2677⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3656,Z7449,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1448,Z4801,Z1448,Z1448⟩,⟨Z2099,Z5714,Z2099,Z2099⟩,⟨Z2843,Z6788,Z2843,Z2843⟩⟩,⟨⟨(R Z958 u23 23),Z3863,Z7558,(R Z958 u23 23)⟩,⟨Z1608,Z5198,Z1608,Z1608⟩,⟨(R u107 Z2273 107),Z5823,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3047,(R Z6888 u70 70),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3281,Z7047,(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4328,Z7757,(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1869,Z5353,Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z6306,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3496,Z7263,(R u87 Z340 87)⟩,⟨(R u26 Z1327 26),Z4620,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2046,Z5484,Z2046,Z2046⟩,⟨(R u113 Z2725 113),Z6600,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3715,Z7466,(R u109 Z660 109)⟩,⟨Z1489,Z4846,Z1489,Z1489⟩,⟨Z2177,Z5747,Z2177,Z2177⟩,⟨Z2872,Z6812,Z2872,Z2872⟩⟩,⟨⟨Z999,Z3982,Z7596,Z999⟩,⟨(R u16 Z1637 16),Z5219,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 Z2318 109),Z5851,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3085,(R Z6935 u70 70),Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z179,(R u126 Z3302 126),Z7128,Z179⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4484,Z7781,(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1888,Z5386,Z1888,Z1888⟩,⟨(R u113 Z2613 113),Z6342,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,Z3557,Z7401,Z366⟩,⟨Z1392,Z4696,Z1392,Z1392⟩,⟨Z2062,Z5653,Z2062,Z2062⟩,⟨(R u126 Z2775 126),Z6710,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z773 u80 80),Z3767,Z7483,(R Z773 u80 80)⟩,⟨Z1521,Z4865,Z1521,Z1521⟩,⟨(R u43 Z2223 43),Z5768,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),Z6844,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 Z1028 88),Z4016,Z7627,(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5265,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5978,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3104,(R Z6960 u70 70),Z3104,Z3104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R u109 Z3139 109) 126),(R Z6966 u70 70),(R u1 Z16 1)⟩,⟨(R u88 Z1033 88),Z4030,Z7688,(R u88 Z1033 88)⟩,⟨Z1753,Z5271,Z1753,Z1753⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6008,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3307,Z7140,(R Z189 u76 76)⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4500,Z7786,(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u45 Z1899 45),Z5394,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨(R u88 Z389 88),Z3570,Z7408,(R u88 Z389 88)⟩,⟨Z1398,Z4712,Z1398,Z1398⟩,⟨Z2067,Z5663,Z2067,Z2067⟩,⟨(R u126 Z2780 126),(R Z6721 u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z3794,Z7488,(R u16 (R u12 Z783 12) 16)⟩,⟨(R u78 Z1548 78),Z4871,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2228 107),Z5774,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2949,Z6850,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3202 126),(R Z6997 u70 70),(R u65 Z34 65)⟩,⟨Z1100,Z4220,Z7710,Z1100⟩,⟨Z1784,Z5291,Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R Z6074 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z251,Z3352,Z7201,Z251⟩,⟨Z1292,Z4544,Z7823,Z1292⟩,⟨Z1966,Z5449,Z1966,Z1966⟩,⟨Z2662,Z6446,Z2662,Z2662⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3619,Z7436,(R (R Z509 u76 76) u90 90)⟩,⟨(R u12 Z1423 12),Z4783,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2088,Z5698,Z2088,Z2088⟩,⟨(R u87 Z2823 87),Z6760,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3827,Z7532,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1588,Z4890,Z1588,Z1588⟩,⟨(R u43 Z2245 43),Z5799,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),Z6871,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3260,(R Z7023 u70 70),(R u65 Z71 65)⟩,⟨Z1128,Z4280,Z7739,Z1128⟩,⟨Z1849,Z5315,Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6190,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3434,Z7249,(R Z325 u23 23)⟩,⟨(R u26 Z1316 26),Z4576,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2018,Z5470,Z2018,Z2018⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z589 12),Z3682,Z7454,(R u12 Z589 12)⟩,⟨(R (R Z1463 u76 76) u90 90),Z4806,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5722,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,Z6795,Z2852,Z2852⟩⟩,⟨⟨Z970,Z3880,Z7578,Z970⟩,⟨(R u87 Z1615 87),Z5205,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2298 45),Z5829,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3065,(R Z6902 u70 70),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3287 u62 62),Z7074,(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4350,Z7763,(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1876,Z5370,Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z6316,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3505,Z7274,(R u87 Z345 87)⟩,⟨Z1361,Z4648,Z1361,Z1361⟩,⟨Z2051,Z5493,Z2051,Z2051⟩,⟨Z2746,Z6638,Z2746,Z2746⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z3722,Z7471,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1500,Z4853,Z1500,Z1500⟩,⟨Z2201,Z5755,Z2201,Z2201⟩,⟨(R u88 Z2879 88),Z6830,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z1011 u24 24),Z3991,Z7601,(R Z1011 u24 24)⟩,⟨(R u88 Z1653 88),Z5253,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 Z2323 109),Z5859,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R Z6940 u70 70),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3147 109),(R Z6970 u70 70),(R u65 Z21 65)⟩,⟨Z1042,Z4035,Z7693,Z1042⟩,⟨Z1768,Z5276,Z1768,Z1768⟩,⟨Z2478,(R Z6034 u70 70),Z2478,Z2478⟩⟩,⟨⟨(R Z193 u76 76),Z3317,Z7163,(R Z193 u76 76)⟩,⟨(R u88 Z1241 88),Z4514,Z7791,(R u88 Z1241 88)⟩,⟨(R u109 Z1925 109),Z5405,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2639,Z6406,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3578,Z7413,(R u65 Z434 65)⟩,⟨Z1410,Z4768,Z1410,Z1410⟩,⟨Z2076,Z5668,Z2076,Z2076⟩,⟨Z2792,(R Z6725 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u16 Z787 16),Z3806,Z7500,(R u16 Z787 16)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z4876,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2233 107),Z5779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2962 26),Z6854,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R Z3209 u110 110) 126),(R Z7001 u70 70),(R u1 Z38 1)⟩,⟨Z1104,Z4234,Z7722,Z1104⟩,⟨(R u43 Z1802 43),Z5295,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),(R Z6088 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3372,Z7218,Z270⟩,⟨(R Z1302 u90 90),Z4556,Z7833,(R Z1302 u90 90)⟩,⟨Z1972,Z5454,Z1972,Z1972⟩,⟨Z2669,Z6498,Z2669,Z2669⟩⟩,⟨⟨(R u43 Z531 43),Z3635,Z7441,(R u43 Z531 43)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z4790,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2092,Z5706,Z2092,Z2092⟩,⟨(R u87 Z2831 87),Z6780,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z906,Z3831,Z7536,Z906⟩,⟨(R u87 Z1600 87),Z4895,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5808,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u107 Z3033 107),Z6876,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3264,(R Z7029 u70 70),(R u1 Z91 1)⟩,⟨(R u88 Z1136 88),Z4296,Z7744,(R u88 Z1136 88)⟩,⟨Z1858,Z5319,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6206,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z330,Z3460,Z7255,Z330⟩,⟨(R u26 Z1320 26),Z4587,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2025,Z5475,Z2025,Z2025⟩,⟨(R u113 Z2708 113),Z6562,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z638 45),Z3688,Z7458,(R u45 Z638 45)⟩,⟨Z1467,Z4810,Z1467,Z1467⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5731,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u24 24),Z6801,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z986,Z3884,Z7586,Z986⟩,⟨Z1621,Z5212,Z1621,Z1621⟩,⟨(R u45 Z2306 45),Z5836,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3074,(R Z6908 u70 70),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R u126 Z3294 126),Z7081,(R u12 Z159 12)⟩,⟨(R u87 Z1193 87),Z4356,Z7770,(R u87 Z1193 87)⟩,⟨Z1880,Z5375,Z1880,Z1880⟩,⟨(R u49 Z2579 49),Z6326,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3519,Z7283,Z354⟩,⟨Z1383,Z4664,Z1383,Z1383⟩,⟨Z2055,Z5498,Z2055,Z2055⟩,⟨Z2757,Z6662,Z2757,Z2757⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z3756,Z7476,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1513,Z4858,Z1513,Z1513⟩,⟨(R Z2206 u110 110),Z5760,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u88 Z2884 88),Z6837,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u88 Z1020 88),Z4007,Z7608,(R u88 Z1020 88)⟩,⟨Z1664,Z5258,Z1664,Z1664⟩,⟨(R u109 Z2327 109),Z5867,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3097,(R Z6944 u70 70),Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3186 126),(R Z6988 u70 70),(R u65 Z25 65)⟩,⟨(R Z1065 u23 23),Z4047,Z7697,(R Z1065 u23 23)⟩,⟨Z1772,Z5280,Z1772,Z1772⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6052 u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z206 1),Z3321,Z7192,(R u1 Z206 1)⟩,⟨(R u88 Z1245 88),Z4524,Z7796,(R u88 Z1245 88)⟩,⟨Z1939,Z5412,Z1939,Z1939⟩,⟨Z2647,Z6418,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z449 65),Z3599,Z7417,(R u65 Z449 65)⟩,⟨(R u26 Z1414 26),Z4774,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2080,Z5676,Z2080,Z2080⟩,⟨(R Z2810 u23 23),Z6738,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u16 Z797 16),Z3817,Z7518,(R u16 Z797 16)⟩,⟨Z1573,Z4880,Z1573,Z1573⟩,⟨(R u107 Z2237 107),Z5785,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2983 126),Z6861,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3220,(R Z7005 u70 70),(R u1 Z42 1)⟩,⟨Z1114,Z4242,Z7730,Z1114⟩,⟨(R u107 Z1819 107),Z5300,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z6100 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3380,Z7238,Z300⟩,⟨(R u26 Z1308 26),Z4564,Z7841,(R u26 Z1308 26)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5460,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2674,Z6520,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z557 107),Z3652,Z7445,(R u107 Z557 107)⟩,⟨(R u12 Z1433 12),Z4795,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2096,Z5711,Z2096,Z2096⟩,⟨Z2840,Z6785,Z2840,Z2840⟩⟩,⟨⟨(R Z933 u90 90),Z3860,Z7552,(R Z933 u90 90)⟩,⟨Z1605,Z4902,Z1605,Z1605⟩,⟨(R u107 Z2269 107),Z5817,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),Z6880,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3272,(R Z7033 u70 70),(R u1 Z104 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4322,Z7753,(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1864,Z5323,Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z6296,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3489,Z7259,(R u87 Z334 87)⟩,⟨(R u26 Z1324 26),Z4604,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2041,Z5480,Z2041,Z2041⟩,⟨(R u113 Z2718 113),Z6586,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3708,Z7463,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1483,Z4843,Z1483,Z1483⟩,⟨Z2173,Z5743,Z2173,Z2173⟩,⟨Z2869,Z6808,Z2869,Z2869⟩⟩,⟨⟨Z993,Z3890,Z7592,Z993⟩,⟨(R u16 Z1631 16),Z5216,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2310 45),Z5846,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3078,(R Z6916 u70 70),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z173,Z3298,Z7098,Z173⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4472,Z7776,(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1885,Z5381,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6336,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,Z3528,Z7292,Z360⟩,⟨Z1389,Z4680,Z1389,Z1389⟩,⟨Z2059,Z5503,Z2059,Z2059⟩,⟨(R u126 Z2769 126),Z6696,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z750,Z3762,Z7480,Z750⟩,⟨Z1517,Z4862,Z1517,Z1517⟩,⟨(R u43 Z2214 43),Z5764,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,Z6841,Z2893,Z2893⟩⟩,⟨⟨Z1025,Z4011,Z7619,Z1025⟩,⟨Z1678,Z5262,Z1678,Z1678⟩,⟨(R u45 Z2334 45),Z5970,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3101,(R Z6953 u70 70),Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 Z3193 126),(R Z6993 u70 70),(R u65 Z29 65)⟩,⟨(R u87 Z1082 87),Z4212,Z7704,(R u87 Z1082 87)⟩,⟨Z1779,Z5286,Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z6066 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3335,Z7197,(R u65 Z237 65)⟩,⟨Z1254,Z4536,Z7808,Z1254⟩,⟨Z1959,Z5445,Z1959,Z1959⟩,⟨Z2652,Z6434,Z2652,Z2652⟩⟩,⟨⟨(R u12 Z474 12),Z3614,Z7421,(R u12 Z474 12)⟩,⟨(R u12 Z1419 12),Z4778,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2084,Z5686,Z2084,Z2084⟩,⟨Z2815,Z6753,Z2815,Z2815⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3823,Z7526,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,Z4885,Z1579,Z1579⟩,⟨(R u107 Z2241 107),Z5791,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u90 90),Z6866,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3236,(R Z7012 u70 70),(R u65 Z64 65)⟩,⟨(R u88 Z1122 88),Z4256,Z7735,(R u88 Z1122 88)⟩,⟨Z1837,Z5306,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6134,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3388,Z7244,(R Z321 u23 23)⟩,⟨(R u26 Z1312 26),Z4572,Z7847,(R u26 Z1312 26)⟩,⟨Z1996,Z5466,Z1996,Z1996⟩,⟨Z2678,Z6532,Z2678,Z2678⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3671,Z7450,(R u16 (R u12 Z576 12) 16)⟩,⟨Z1457,Z4802,Z1457,Z1457⟩,⟨Z2100,Z5716,Z2100,Z2100⟩,⟨Z2845,Z6789,Z2845,Z2845⟩⟩,⟨⟨(R Z959 u23 23),Z3864,Z7559,(R Z959 u23 23)⟩,⟨(R u87 Z1609 87),Z5199,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u107 Z2274 107),Z5824,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z6891 u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3282,Z7049,(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4330,Z7758,(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1870,Z5359,Z1870,Z1870⟩,⟨(R u113 Z2553 113),Z6308,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z341,Z3498,Z7264,Z341⟩,⟨(R u26 Z1328 26),Z4630,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2047,Z5485,Z2047,Z2047⟩,⟨(R u113 Z2726 113),Z6616,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3716,Z7467,(R u109 Z663 109)⟩,⟨Z1493,Z4848,Z1493,Z1493⟩,⟨Z2178,Z5749,Z2178,Z2178⟩,⟨(R u88 Z2873 88),Z6813,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z1003,Z3983,Z7597,Z1003⟩,⟨(R u16 Z1641 16),Z5221,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 Z2319 109),Z5853,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,(R Z6936 u70 70),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z180,(R u126 Z3303 126),Z7133,Z180⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4488,Z7782,(R u88 (R u87 Z1233 87) 88)⟩,⟨Z1889,Z5387,Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z6344,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3563,Z7402,(R u16 Z368 16)⟩,⟨Z1393,Z4698,Z1393,Z1393⟩,⟨Z2063,Z5658,Z2063,Z2063⟩,⟨Z2776,Z6712,Z2776,Z2776⟩⟩,⟨⟨(R Z774 u80 80),Z3769,Z7484,(R Z774 u80 80)⟩,⟨(R u26 Z1524 26),Z4867,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2224 43),Z5769,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z6845,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1029,Z4018,Z7628,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5267,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5994,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,(R Z6961 u70 70),Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39905 ok39905)
