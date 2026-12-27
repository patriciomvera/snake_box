import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023611969) (lf 8781713142954398154832) (lf 57349)) (node (lf 88859811120682653817520134) (lf 6346391609265000529936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423171021246464044) (lf 1008908577555300398) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 679963) (lf 6272631656766815633428) (lf 679963) (lf 679963))) (node (node (lf 92919001325703) (lf 3424565) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884532266470469812234) (lf 7600977371862391160848) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 1144027563506122816) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 9445525689442251440164) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3228003) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288703017) (lf 7600977376260437671960) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 122606955495466) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 6789203553321033809962) (lf 8523735087) (lf 8523735087))) (node (node (lf 119307280490633) (lf 1008913529518686238) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091751) (lf 837761893560336424) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 6493992579054663139336) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783975) (lf 8781713125362212110384) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 873778601320824964) (lf 3514795) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26940786663433) (lf 7527028265980833103888) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 113254932676660) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 6567833605142233874452) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399556) (lf 3211583) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538393350181) (lf 7822131139562495524888) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512007) (lf 116007604027400) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1062939679261163556) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940553) (lf 3506545) (lf 14026940553) (lf 14026940553)) (node (lf 32439284441139) (lf 774706000413687838) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 950363986791481392) (lf 1695823) (lf 1695823)) (node (lf 8657952873) (lf 8707718980185845383210) (lf 8657952873) (lf 8657952873))) (node (node (lf 10671579275) (lf 123158389325870) (lf 10671579275) (lf 10671579275)) (node (lf 1515577) (lf 1144006672785080360) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 7674611221371986198536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248886969) (lf 9003074055346641010738) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 1008885487811018768) (lf 97318121824421) (lf 97318121824421)) (node (lf 139650796044446) (lf 900819985864589366) (lf 139650796044446) (lf 139650796044446)) (node (lf 1153045214564909264) (lf 855765297222090772) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11611021445) (lf 3408201) (lf 11611021445) (lf 11611021445)) (node (lf 26941189349415) (lf 7600833261072361553944) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 1004403881905946644) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 8781713118765142343716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 29140480991253) (lf 918821190502875166) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532684431) (lf 950373882530496562) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577299093589848621104) (lf 8781451916583824146480) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2080579601) (lf 109955995164736) (lf 2080579601) (lf 2080579601)) (node (lf 12416639129) (lf 7527109346167288709164) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 936823494652952584) (lf 1777863) (lf 1777863)) (node (lf 2056427) (lf 936853181466918972) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7305658333200028598407) (lf 3195179) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 837748699823554576) (lf 101716705222793) (lf 101716705222793)) (node (lf 8657575997) (lf 8265042167208377647162) (lf 8657575997) (lf 8657575997)) (node (lf 1089999768121016514) (lf 7231889378995314442276) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 87420906365067) (lf 3539285) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585063) (lf 7379517368183718068248) (lf 61027123585063) (lf 61027123585063)) (node (lf 7969930299079227113608) (lf 1062965521542905892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 855775192826740774) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 107212584779800) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930803) (lf 954849988058808350) (lf 34638441930803) (lf 34638441930803)) (node (lf 5436465169) (lf 140746078969916) (lf 5436465169) (lf 5436465169)) (node (lf 1675403389523623988) (lf 1071953475719888944) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911211163) (lf 8265069181109560524844) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 738668408241160206) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634747998) (lf 1071984262045827132) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 155659) (lf 17249067233) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 711647910256951312) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244527) (lf 123151745286190) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 738671706776043540) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92918464454789) (lf 3424567) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266125508746) (lf 8265069165716397735952) (lf 102266125508746) (lf 102266125508746)) (node (lf 117111747289221) (lf 7600977402648716738632) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 7674647265562168016932) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473609) (lf 3260777) (lf 3288473609) (lf 3288473609)) (node (lf 4362477609) (lf 8265096191712208519192) (lf 4362477609) (lf 4362477609)) (node (lf 12249124497688531386436) (lf 1004417077522071594) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773485263) (lf 9445534699940041080874) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972861642219094152) (lf 878304193461829676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 92363272126504) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322190992) (lf 7674584199774221926408) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577896681) (lf 828760191998033970) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 6862963493724590800912) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 918844280247222324) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 8707655917696434176020) (lf 778271) (lf 778271))) (node (node (lf 1269899) (lf 3473729) (lf 1269899) (lf 1269899)) (node (lf 11068532865974057410596) (lf 756688303771942936) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8486430125394151096454) (lf 1004417075240370184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7674701308757696561188) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 102266796662930) (lf 774706001621647390) (lf 102266796662930) (lf 102266796662930)) (node (lf 100948774286038799349235726) (lf 1004417077924724784) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657952817) (lf 8707746001783609655338) (lf 8657952817) (lf 8657952817))) (node (node (lf 1269909) (lf 123158389325876) (lf 1269909) (lf 1269909)) (node (lf 35737953558569) (lf 9371954888128416448552) (lf 35737953558569) (lf 35737953558569)) (node (lf 972894631594852500) (lf 792708305234821128) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153056760913526968) (lf 936849882932019256) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222823) (lf 900799095143563280) (lf 101716705222823) (lf 101716705222823)) (node (lf 35738356260913) (lf 1008906378532094006) (lf 35738356260913) (lf 35738356260913)) (node (lf 942187) (lf 1153002877057728532) (lf 942187) (lf 942187))) (node (node (lf 1417349) (lf 3391821) (lf 1417349) (lf 1417349)) (node (lf 34637904994343) (lf 83566373748760) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147913) (lf 950352990869733412) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 765703200144965670) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876933) (lf 878288798419763216) (lf 10268876933) (lf 10268876933)) (node (lf 33538930286613) (lf 6863008537417445982238) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125265038) (lf 1004407182856798264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 7010591507102250238000) (lf 1990771) (lf 1990771))) (node (node (lf 6509813777) (lf 113262784528448) (lf 6509813777) (lf 6509813777)) (node (lf 34638710399027) (lf 918828887084367916) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 1152996279987961864) (lf 2023635) (lf 2023635)) (node (lf 17114816699) (lf 1153025966801928252) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40133852274697) (lf 3326251) (lf 40133852274697) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 9371783738148436525072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268288241712) (lf 9371954898024021098554) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 8781415881189735350308) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 3359067) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 8264979098121896673304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443753096) (lf 1153044111160246308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726093) (lf 1071947978161750054) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159239) (lf 1144021517937393688) (lf 12282159239) (lf 12282159239)) (node (lf 65424767508519) (lf 7600959365160463040542) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 950373883738456132) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007253) (lf 8707718983484380266544) (lf 2007253) (lf 2007253))) (node (node (lf 88255274414894044026257412) (lf 684626311284719632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855786745484361882) (lf 109955995041838) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 792711603769704462) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 1153051255569743932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 9371657637358869921808) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356211743) (lf 1008918473160097838) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 6494001592850987663380) (lf 2056403) (lf 2056403))) (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (node (lf 128655344099466) (lf 6198817661073102192664) (lf 128655344099466) (lf 128655344099466)) (node (lf 8412670170696942895236) (lf 8265069198701746569292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 7674674287159932289060) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750792) (lf 3178861) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318390276241) (lf 756691602306826270) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886871749) (lf 1098994318964588586) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 855777391849996330) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 972878684850651272) (lf 954870334929666092) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 100617327796375) (lf 8264961092519480180776) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 6494001586253917896712) (lf 1745107) (lf 1745107)) (node (lf 16577798329) (lf 936846584397135922) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 96114251527134608856891438) (lf 1008919572671742004) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1826975) (lf 7010564470111323176980) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3178821) (lf 13624270987) (lf 13624270987)) (node (lf 11611234469) (lf 7822176175558769311768) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 950356287928270862) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 8560172045895129923620) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322962) (lf 86864908632094) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131405666967755) (lf 1062972119417978928) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315726385) (lf 9445669807928862441514) (lf 7315726385) (lf 7315726385))) (node (node (lf 86441664369572064459407374) (lf 1008913531129298998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339638497305) (lf 94562295382060) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 9002803816279254106120) (lf 974937) (lf 974937)) (node (lf 1153055660596461752) (lf 1098979471933276216) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 1008885487811067920) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592313) (lf 900822184887844922) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 747687702123823140) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 1008889885857529880) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 950357388916310052) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 7010555472807673069606) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 878304191582781456) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 9371765731446508404766) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 122609505796156) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 8781478938181588418608) (lf 16577880243) (lf 16577880243))) (node (node (lf 6510092313) (lf 927851487487967304) (lf 6510092313) (lf 6510092313)) (node (lf 67624059232307) (lf 1144008871808335916) (lf 67624059232307) (lf 67624059232307)) (node (lf 1826967) (lf 8781532959386884407304) (lf 1826967) (lf 1826967)) (node (lf 16846332141) (lf 1071964470836232252) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 79791760533807327459983364) (lf 3440943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 954842291477413904) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663171) (lf 1008916274136809536) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 792723698397610020) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 3408225) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 954846689523925016) (lf 3288719405) (lf 3288719405)) (node (lf 5167996939) (lf 122606687060006) (lf 5167996939) (lf 5167996939)) (node (lf 15906676909) (lf 7010555475006696325162) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 878301993499017246) (lf 3825410069) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 7822338308443889827870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223377) (lf 6051171642093026263048) (lf 6510223377) (lf 6510223377)) (node (lf 8523800631) (lf 8560226095687728234544) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026915284316102788) (lf 684626312492679184) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1126002723126591642) (lf 123151745187886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843417) (lf 9445525677347623534606) (lf 1843417) (lf 1843417)) (node (lf 140204578824383) (lf 9445669818923978719294) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 6715371526736136437776) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956063) (lf 1008906378532012084) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 765693304540315668) (lf 2056347) (lf 2056347))) (node (node (lf 7379382255801213173892) (lf 3195197) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 711652308303462424) (lf 59926672416811) (lf 59926672416811)) (node (lf 6912811079) (lf 1004393985495842824) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 855774093315112996) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 3285391) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879678096) (lf 7600815249972386922526) (lf 11879678096) (lf 11879678096)) (node (lf 14027432133) (lf 950360688256548912) (lf 14027432133) (lf 14027432133)) (node (lf 7449976937) (lf 1062942977796046890) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269907) (lf 1144021519279570988) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 918826688061112360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 9445480638052814864392) (lf 1744981) (lf 1744981)) (node (lf 16443580633) (lf 7674701316454277955634) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1220741) (lf 3293461) (lf 1220741) (lf 1220741)) (node (lf 57728186064937) (lf 900799095143514128) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200551833759) (lf 837769590544482358) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441489) (lf 828743699323617300) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11611021451) (lf 3293509) (lf 11611021451) (lf 11611021451)) (node (lf 130304007577765) (lf 6715389545532692463640) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877828) (lf 1004392886789505044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 9002947946860493013028) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 1008893184392413214) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967695) (lf 1153044111965552688) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657903697) (lf 9445795908718429044778) (lf 8657903697) (lf 8657903697))) (node (node (lf 999903581552459926) (lf 954870335869190202) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11511025036863824265240) (lf 819749694476828716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 974871) (lf 7674674271766769500168) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 8560226100085774745656) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 7379517363785671557136) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362575929) (lf 1008908577555349562) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 6494019616045590200356) (lf 1892547) (lf 1892547))) (node (node (lf 43433863667727) (lf 3375445) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743823) (lf 927825091356950552) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013001) (lf 1004407181514620964) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 9445525690541763067942) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 1008913528579162128) (lf 10268893331) (lf 10268893331)) (node (lf 64324987297813) (lf 9371783745845017919518) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 129757338239036) (lf 5436465225) (lf 5436465225)) (node (lf 64329148440629) (lf 882802288551755824) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 94905178124558541550600218) (lf 8265042159511796252716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 9002947931467330224136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17181917420) (lf 1071971067906097212) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 79791760605869320014209028) (lf 3178801) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 58827831894059) (lf 7600959357463881646096) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681079912863791333380) (lf 1008918473160097856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560081973902582349860) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394254614662) (lf 3514795) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622097) (lf 7600959361861928157208) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 1004399485335765034) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 8707655929791062081578) (lf 7449960527) (lf 7449960527))) (node (node (lf 84122774184073) (lf 927848736225869854) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091763) (lf 9371954882630858309662) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858284177) (lf 9445372551661757775880) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023655) (lf 9445669811227397324848) (lf 2023655) (lf 2023655))) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738221977645) (lf 900819985864507438) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777817) (lf 1044913185855340558) (lf 1777817) (lf 1777817)) (node (lf 9408965512754617893054) (lf 8707908145663846449220) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 8657838145) (lf 8781713156148537688168) (lf 90117)) (node (lf 88859811120685952352403462) (lf 711647909451644944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1423172670715232300) (lf 1144016568389681198) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1007691) (lf 6493992585651732906004) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3506485) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532267569981440010) (lf 7822338300747308433424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111478853765) (lf 1008922871206674496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 6789203550022498926628) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473615) (lf 3309923) (lf 3288473615) (lf 3288473615)) (node (lf 35737416605713) (lf 7822338305145354944536) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 950363986388828202) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 801734196187250730) (lf 7449731119) (lf 7449731119))) (node (node (lf 119309428007061) (lf 1144021518340046878) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091735) (lf 92363272077352) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 6789140484234552836104) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 9003074054247129382960) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 7822176171160722800656) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705583) (lf 116553870213172) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 6789194534027151147028) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3277119) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503843527) (lf 936823494854443016) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1071946878650122276) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202705) (lf 3178869) (lf 14027202705) (lf 14027202705)) (node (lf 63225610018867) (lf 774706000816341022) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523106831) (lf 1004407182319927344) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449944145) (lf 9445588743135569625130) (lf 7449944145) (lf 7449944145))) (node (node (lf 12550660251) (lf 13086752820) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558581) (lf 8265042157312772997160) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 8560054936911655288840) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248755897) (lf 9445831941913494585394) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 819734300642934800) (lf 101716168335525) (lf 101716168335525)) (node (lf 139650796011678) (lf 918834384642506806) (lf 139650796011678) (lf 139650796011678)) (node (lf 843877) (lf 936830091722719252) (lf 843877) (lf 843877))) (node (node (lf 1417361) (lf 3424585) (lf 1417361) (lf 1417361)) (node (lf 34637904994347) (lf 7822194189957278826520) (lf 34637904994347) (lf 34637904994347)) (node (lf 110514274869385) (lf 116008409333780) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 9003074047650059616292) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645284720644) (lf 3539327) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64324987412517) (lf 927828389891833886) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 1099000916571226162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380159482921353264) (lf 9002812845468741419056) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 4362330137) (lf 109964249595968) (lf 4362330137) (lf 4362330137)) (node (lf 12416524441) (lf 7600896322462261133356) (lf 12416524441) (lf 12416524441)) (node (lf 2023641) (lf 1044909887320457224) (lf 2023641) (lf 2023641)) (node (lf 2056379) (lf 1062953972912341052) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 7379535378184181071888) (lf 128105521225897) (lf 128105521225897)) (node (lf 4362543153) (lf 9371846811632964010042) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 7674611236765148987428) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431691) (lf 3359063) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 1062972118612672548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 936839987327369254) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 1008893184392560670) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 140751649374268) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007283) (lf 1098975073886765104) (lf 2007283) (lf 2007283))) (node (node (lf 88255274414894044227608610) (lf 1144037463741677664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 138001528610987) (lf 8265096202707324796972) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 747675607495917582) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634616894) (lf 1153049056546455612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067233) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100066833784966) (lf 7379409277394614468624) (lf 100066833784966) (lf 100066833784966)) (node (lf 35738356244511) (lf 139646432968750) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 7010501419716539875348) (lf 2056415) (lf 2056415))) (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344107691) (lf 8265096187314162008080) (lf 128655344107691) (lf 128655344107691)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 9002812838871671652388) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957257) (lf 3309929) (lf 5435957257) (lf 5435957257)) (node (lf 3288670225) (lf 9371954879332323426328) (lf 3288670225) (lf 3288670225)) (node (lf 12249124504285802504266) (lf 1044951123436044330) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203773452495) (lf 828755793951522858) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878684850667668) (lf 94562295316515) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841255) (lf 900812289283096616) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322158224) (lf 8560027915313891016712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577896633) (lf 8707691962986127622194) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061861) (lf 774698305040252944) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216672799) (lf 1008916274136809524) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 9002803822876323872788) (lf 1843423) (lf 1843423))) (node (node (lf 1400971) (lf 3506497) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 6715371531134182948888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 1044957718224109576) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8707718976887310499876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3309941) (lf 3422724115) (lf 3422724115)) (node (lf 133053390700723) (lf 7822194193255813709854) (lf 133053390700723) (lf 133053390700723)) (node (lf 100949364644900102929465358) (lf 1044951123838697520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449747505) (lf 8560226092389193351210) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261716) (lf 139651063988276) (lf 1261716) (lf 1261716)) (node (lf 35737953558553) (lf 837764092583591980) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098997070630109332) (lf 7674638242969750470664) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153056760913395896) (lf 1044936275599523896) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 918813493921480720) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362592317) (lf 1144014369366474806) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 9002947938064399990804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1679493) (lf 3457357) (lf 1679493) (lf 1679493)) (node (lf 26941189316623) (lf 83567179055128) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013061) (lf 1004396186398179364) (lf 119311039013061) (lf 119311039013061)) (node (lf 7181262891) (lf 6567833615037838524454) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295441557) (lf 878296495001272336) (lf 14295441557) (lf 14295441557)) (node (lf 64325524332597) (lf 819741997895434270) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092016033906830) (lf 950373882933149752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 7674674293757002055728) (lf 8255348851) (lf 8255348851))) (node (node (lf 6510092319) (lf 116561319460928) (lf 6510092319) (lf 6510092319)) (node (lf 34638710399019) (lf 927836086473326636) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 7674701293364533772296) (lf 1728663) (lf 1728663)) (node (lf 16846315707) (lf 936856480001851452) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123428) (lf 900799095143661584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 565315) (lf 918844280247222336) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 9445498667844487168036) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 3391835) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 900803493190172696) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 950352991003951142) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1153012772662378534) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 878296495940796446) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 7822320294045380313118) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436448785) (lf 1044951125986181200) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 8781505959779352690736) (lf 16443547861) (lf 16443547861))) (node (node (lf 125905692598437) (lf 684626311687372816) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126004372998078634) (lf 112155286732846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777877) (lf 7010555459613533536270) (lf 1777877) (lf 1777877)) (node (lf 141304358953199) (lf 1153052355081388092) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 126456052375686) (lf 6346436645261274316816) (lf 126456052375686) (lf 126456052375686)) (node (lf 69823350956087) (lf 1008919572671741998) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 6494019607249497178132) (lf 1728667) (lf 1728667))) (node (node (lf 110512261177481) (lf 3391803) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 8265096220299510841420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 3244397) (lf 9731956873) (lf 9731956873)) (node (lf 97318323159184) (lf 6862945487022662680606) (lf 97318323159184) (lf 97318323159184)) (node (lf 13758980293) (lf 1153037514493132842) (lf 13758980293) (lf 13758980293)) (node (lf 139654017663182) (lf 882798990016872490) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1269787) (lf 1008900880973791267) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 7379535391378320605224) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728707) (lf 747672308961034248) (lf 1728707) (lf 1728707)) (node (lf 17248985321) (lf 1062947375842558002) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 9371720687753653223440) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911309471) (lf 1008922871206674484) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 7674647256766074994708) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3195205) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 8264898033328603856920) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 1004399483456716814) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 8707745998485074772004) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286643) (lf 819741997224280094) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858300559) (lf 1071972721602969648) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657936465) (lf 8707908131370195288106) (lf 8657936465) (lf 8657936465))) (node (node (lf 105014032031887) (lf 107214866481210) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953443865) (lf 918828887084269612) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 9445525674049088651272) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 1153022668267028536) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 1143993478645448720) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862583865) (lf 918836583665762362) (lf 70922862583865) (lf 70922862583865)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163))) (node (node (lf 43431850270731) (lf 3457359) (lf 43431850270731) (lf 43431850270731)) (node (lf 34637770743847) (lf 83567179104280) (lf 34637770743847) (lf 34637770743847)) (node (lf 119310502109321) (lf 1004400584444756004) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 7674638259462424887334) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080579607) (lf 107212047908880) (lf 2080579607) (lf 2080579607)) (node (lf 33538661720085) (lf 837756396404949022) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465229) (lf 127557509644348) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 9002839867066505691184) (lf 16846315699) (lf 16846315699))) (node (node (lf 6510092305) (lf 1008916280780783688) (lf 6510092305) (lf 6510092305)) (node (lf 94902964506261946789871642) (lf 7527172396562072010796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 8560226073697495678984) (lf 2023623) (lf 2023623)) (node (lf 17248985325) (lf 1153029265336860732) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 79791760605864921497911300) (lf 3457327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 1008885487811166224) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 1144024264971190336) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 7010555471708161441828) (lf 7852564517) (lf 7852564517))) (node (node (lf 927820697673220230) (lf 3440993) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737416622121) (lf 1008889885857677336) (lf 35737416622121) (lf 35737416622121)) (node (lf 7181295691) (lf 950373881725190182) (lf 7181295691) (lf 7181295691)) (node (lf 15906480301) (lf 7231916403891613597738) (lf 15906480301) (lf 15906480301))) (node (node (lf 31337759285257) (lf 878304192522305566) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 8265060166213724373022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 639585917903945736) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 8707800048277673082928) (lf 7986798647) (lf 7986798647))) (node (node (lf 125355601207428) (lf 7379382255796850196496) (lf 125355601207428) (lf 125355601207428)) (node (lf 35738222026805) (lf 139646432870446) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101272217) (lf 8781451897892126474254) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099734106334) (lf 8707800059272789360708) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 6862945479326081286160) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 1008908577555300404) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021966727823514) (lf 7674611227969055965204) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 7379454313395251101828) (lf 3244349) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 7379409281792660979736) (lf 33538124898341) (lf 33538124898341)) (node (lf 98531217785703672605851654) (lf 950352988990685192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 882795691481989156) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 3375473) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879645328) (lf 7822176178857304195102) (lf 11879645328) (lf 11879645328)) (node (lf 15906513101) (lf 1004403883784994864) (lf 15906513101) (lf 15906513101)) (node (lf 8657952877) (lf 1071950177185005610) (lf 8657952877) (lf 8657952877))) (node (node (lf 1269899) (lf 13086654510) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 927833887450071080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 6494019600652427411464) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443580601) (lf 9002866889763781591090) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1351813) (lf 3375385) (lf 1351813) (lf 1351813)) (node (lf 57727649128457) (lf 918813493921431568) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015844192414) (lf 7379535399074901999670) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709958062288) (lf 7674674278363839266836) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1417355) (lf 3342661) (lf 1417355) (lf 1417355)) (node (lf 15906250925) (lf 6862963498122637312024) (lf 15906250925) (lf 15906250925)) (node (lf 99135754527527676485877768) (lf 950352989795991572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 9445669804630327558180) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661834789) (lf 1144001175226794014) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 116010422599730) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657903665) (lf 6789203556619568693296) (lf 8657903665) (lf 8657903665))) (node (node (lf 999903581552459918) (lf 1008913531397734458) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11511056563710483300376) (lf 7527091331768779194412) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038938879508502) (lf 8560117987306438590472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8255266875) (lf 9002947957855609290808) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 7822239221555506102288) (lf 101716168319113) (lf 101716168319113)) (node (lf 70922862567481) (lf 1144016568389730362) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990891) (lf 6789167521225479897124) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123585067) (lf 954846689523826712) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035209) (lf 950373881590972452) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 9445534697741017825318) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 10671562903) (lf 10671562903)) (node (lf 93089501971846011145191444) (lf 900806791725056030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523123217) (lf 130856044576828) (lf 44535523123217) (lf 44535523123217)) (node (lf 64328208916533) (lf 936845484885508144) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 105015911276715) (lf 7600977387255553949740) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 9445669789237164769288) (lf 1777753) (lf 1777753)) (node (lf 16779215084) (lf 1098992666072973372) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 84122371432583) (lf 3211569) (lf 84122371432583) (lf 84122371432583)) (node (lf 90067113590792198824411146) (lf 7822320286348798918672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 1144026463994478656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 8707655926492527198244) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 7822320290746845429784) (lf 4362477615) (lf 4362477615)) (node (lf 15772278987) (lf 950357389318963242) (lf 15772278987) (lf 15772278987)) (node (lf 7449960495) (lf 8781442906086034505770) (lf 7449960495) (lf 7449960495))) (node (node (lf 101715094462613) (lf 954870333990141982) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 774711499179786280) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573265) (lf 7674512142180183867400) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023607) (lf 8707908134668730171440) (lf 2023607) (lf 2023607))) (node (node (lf 88858040197222780681601030) (lf 8264825971336519286800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11658630518499585720364) (lf 1144014369366392878) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761931) (lf 1062927584633257998) (lf 761931) (lf 761931)) (node (lf 2105473) (lf 9003074065242245660740) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90119) (lf 1729453183866765376) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 6715326490739862650896) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 113254932676654) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 6567779561946705330196) (lf 614427) (lf 614427))) (node (node (lf 110512261111943) (lf 3359031) (lf 110512261111943) (lf 110512261111943)) (node (lf 102815948431499) (lf 8265060158517142978576) (lf 102815948431499) (lf 102815948431499)) (node (lf 125907571875973) (lf 1144030862041055296) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 801730897652367396) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957263) (lf 3342691) (lf 5435957263) (lf 5435957263)) (node (lf 4362477613) (lf 8265060162915189489688) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947140) (lf 950367284923760682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 7674647268860702900266) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119309428007049) (lf 878296496611885096) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505339063) (lf 1008898681950552104) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322191048) (lf 738665109706276872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 9445795912016963928112) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 8264898028930557345808) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216705567) (lf 123151745286196) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 792714902304587796) (lf 778319) (lf 778319))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 59927477755949) (lf 9371657641756916432920) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165191) (lf 950373879711924232) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1098968476816998436) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559497) (lf 3195253) (lf 114910844559497) (lf 114910844559497)) (node (lf 63225878470707) (lf 6715389548831227346974) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 950367285326413872) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449944113) (lf 7674728333653995716650) (lf 7449944113) (lf 7449944113))) (node (node (lf 12550627475) (lf 113262784528436) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813353) (lf 8265060171711282511912) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 8707628889501600137224) (lf 134704470204565) (lf 134704470204565)) (node (lf 15638143161) (lf 855785088431390776) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 837748699420852240) (lf 92919941079177) (lf 92919941079177)) (node (lf 1144019321196298398) (lf 927841584031465526) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 876645) (lf 1062930883168141332) (lf 876645) (lf 876645))) (node (node (lf 1679505) (lf 3457353) (lf 1679505) (lf 1679505)) (node (lf 26941189349391) (lf 8264916047727113371672) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035271) (lf 122605479100436) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 9445795905419894161444) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 3211649) (lf 10268876947) (lf 10268876947)) (node (lf 64324987412501) (lf 954849988058710046) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 1153037515030003762) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380159482652917808) (lf 9445534703238575964208) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 6509813785) (lf 112163272884288) (lf 6509813785) (lf 6509813785)) (node (lf 101717040758936) (lf 8264979109117012951084) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777815) (lf 1062924286098374664) (lf 1777815) (lf 1777815)) (node (lf 17114816755) (lf 1071961172301299772) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40133852209157) (lf 3260715) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289417) (lf 7822257235954015617040) (lf 128104984289417) (lf 128104984289417)) (node (lf 8657575993) (lf 8265060181606887161914) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 8560054952304818077732) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 837753097870065688) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262138234951729288) (lf 1099000915631702052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315497005) (lf 1044926379994873894) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930791) (lf 1144001175226941470) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448841) (lf 140746079068220) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 1153018270220517424) (lf 16443662549) (lf 16443662549))) (node (node (lf 88255274378863047984037892) (lf 5829855753602429288464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102816351084699) (lf 9371954890327439704108) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 6494019603950962294798) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186097745982) (lf 1071986461069115452) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 2105569) (lf 1106053) (lf 1106053)) (node (lf 126456052383911) (lf 7822131135164449013776) (lf 126456052383911) (lf 126456052383911)) (node (lf 69823350956091) (lf 1008916274136809518) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 7674584206371291693076) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370117) (lf 3211577) (lf 110511187370117) (lf 110511187370117)) (node (lf 128654404575370) (lf 9371900831738748370960) (lf 128654404575370) (lf 128654404575370)) (node (lf 7822338331541218279556) (lf 8265069196502723313736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 9445534696641506197540) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 3342697) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477585) (lf 6346436652957855711262) (lf 4362477585) (lf 4362477585)) (node (lf 12249124504285802504260) (lf 1062965521945559082) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1144045712696983758) (lf 8707691958588081111082) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7969822186296669536392) (lf 94562496806956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841239) (lf 1008898681950601256) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229187940496) (lf 8707601867903835865096) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249001705) (lf 9002839868166017318962) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 7527046280379342618640) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216607263) (lf 927853678659469364) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 6789203541226405904404) (lf 1827023) (lf 1827023))) (node (node (lf 1663115) (lf 3522881) (lf 1663115) (lf 1663115)) (node (lf 11879686315) (lf 6862945483724127797272) (lf 11879686315) (lf 11879686315)) (node (lf 57729259987013) (lf 1062965519663857672) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9002866882067200196644) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133053122240658) (lf 8264916051025648255006) (lf 133053122240658) (lf 133053122240658)) (node (lf 100949364644900102929432590) (lf 1044957720908464176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657936489) (lf 8707800044979138199594) (lf 8657936489) (lf 8657936489))) (node (node (lf 1302559) (lf 107214598045750) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 94562295332908) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098995421161226388) (lf 8560081958509419560968) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1108019664322756792) (lf 1062950674377441336) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289447) (lf 927820693310439440) (lf 128104984289447) (lf 128104984289447)) (node (lf 70922862583869) (lf 8265042165009354391606) (lf 70922862583869) (lf 70922862583869)) (node (lf 1892581) (lf 9003074038853966594068) (lf 1892581) (lf 1892581))) (node (node (lf 1679533) (lf 3359055) (lf 1679533) (lf 1679533)) (node (lf 61026184060967) (lf 900803493190025240) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 950356289404665892) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261412394) (lf 6789194543922755797030) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14295408773) (lf 107212047761424) (lf 14295408773) (lf 14295408773)) (node (lf 31339638464533) (lf 7379517371482252951582) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 116011630624828) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 8560118009296671146032) (lf 7852679219) (lf 7852679219))) (node (node (lf 4362280977) (lf 123158389325888) (lf 4362280977) (lf 4362280977)) (node (lf 33539064487979) (lf 954857684640202796) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 7674728314962298044424) (lf 1827015) (lf 1827015)) (node (lf 16846250171) (lf 1044942872669356092) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40134926082057) (lf 3359023) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 918813493921579024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 927851479636181056) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 6567833613938326896676) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955783) (lf 3318163) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189365801) (lf 918817891968090136) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302231115) (lf 950356289538883622) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 8560226090190170095654) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910025) (lf 107212987285534) (lf 1677910025) (lf 1677910025)) (node (lf 65424633258023) (lf 8265042151815214858270) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223433) (lf 1071972723750453328) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7674728336952530599984) (lf 2023543) (lf 2023543))) (node (node (lf 94569275629700) (lf 6715299469142098378768) (lf 94569275629700) (lf 94569275629700)) (node (lf 1126004372998078618) (lf 113254932578350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 8707655914397899292686) (lf 14564368537) (lf 14564368537)) (node (lf 141304358953151) (lf 1153055653616320572) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 756683905322778640) (lf 1384489) (lf 1384489)) (node (lf 35738356146207) (lf 1144037459110920238) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 6567806583544469602324) (lf 2056395) (lf 2056395))) (node (node (lf 110512261243017) (lf 3522875) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131685) (lf 711652307095502872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 9371954909019137376334) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8707691955289546227748) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879456911) (lf 3342701) (lf 11879456911) (lf 11879456911)) (node (lf 11879678120) (lf 756691603112132638) (lf 11879678120) (lf 11879678120)) (node (lf 15906480331) (lf 1153044111562899498) (lf 15906480331) (lf 15906480331)) (node (lf 139654017630414) (lf 936842186350624810) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 3959676955) (lf 1008900880973979692) (lf 3959676955) (lf 3959676955)) (node (lf 135802505322663) (lf 8264979106917989695528) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 7674593206973476683784) (lf 1990867) (lf 1990867)) (node (lf 17248985305) (lf 1098976173398392882) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 11074084997) (lf 3358995) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 79168327237648) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866551) (lf 1144030862041055284) (lf 140200551866551) (lf 140200551866551)) (node (lf 8657838161) (lf 8707664924895688933396) (lf 8657838161) (lf 8657838161))) (node (node (lf 13624500363) (lf 3227973) (lf 13624500363) (lf 13624500363)) (node (lf 15906218155) (lf 774702701878804504) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 1071979316391034894) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8560226089090658467876) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 837756396002197534) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967751) (lf 1098994319367241776) (lf 131405666967751) (lf 131405666967751)) (node (lf 8657936433) (lf 8781713122063677227050) (lf 8657936433) (lf 8657936433))) (node (node (lf 105014031999119) (lf 918841538850160698) (lf 105014031999119) (lf 105014031999119)) (node (lf 94298575369917379513745432) (lf 954857684640104492) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974919) (lf 7674647250169005228040) (lf 974919) (lf 974919)) (node (lf 8523833459) (lf 7674701319752812838968) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 6863008529720864587792) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592305) (lf 927843783054721082) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 8560036937906308562980) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3490127) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 900803493190074392) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 8560081975002093977638) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299813) (lf 7379535385880762466334) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523155985) (lf 127558314950716) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 9445561724836340236336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 927853686511222860) (lf 303139) (lf 303139)) (node (lf 94905178124558541550665770) (lf 7600959372857044434988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 8707800026287440527368) (lf 1630359) (lf 1630359)) (node (lf 140754267570412) (lf 1044949469739221052) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 79791760605869319544422404) (lf 3506479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 1143993478645547024) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 927853678659469376) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 7231916400593078714404) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764490) (lf 3473761) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 26941189333009) (lf 1143997876692058136) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893214411) (lf 1044957720237375526) (lf 13893214411) (lf 13893214411)) (node (lf 1067481769849749676) (lf 7674638261661448142890) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410057) (lf 107212987432990) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 8265069173412979130398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 7674485120582419595272) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023667) (lf 8781587024572645507120) (lf 2023667) (lf 2023667))) (node (node (lf 125355869642884) (lf 7526956208386795044880) (lf 125355869642884) (lf 125355869642884)) (node (lf 35738222026797) (lf 837769590141796398) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777865) (lf 9445534684546878291982) (lf 1777865) (lf 1777865)) (node (lf 9445881521099733975230) (lf 8781587035567761784900) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 756683906530738192) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 109955995140148) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 8707628896098669903892) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793297612932) (lf 3277117) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 7526983234382605828120) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 950356287525617672) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 936838887815741476) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559503) (lf 3457393) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318323159184) (lf 8264898036627138740254) (lf 97318323159184) (lf 97318323159184)) (node (lf 15906480325) (lf 116010288382000) (lf 15906480325) (lf 15906480325)) (node (lf 7449976913) (lf 1098971775351881770) (lf 7449976913) (lf 7449976913))) (node (node (lf 1532059) (lf 4496818222) (lf 1532059) (lf 1532059)) (node (lf 9076626847213796245654) (lf 954855485616947240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 765686707470549000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443449529) (lf 9445588747533616136242) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1613957) (lf 3408153) (lf 1613957) (lf 1613957)) (node (lf 57728185999369) (lf 927820693310390288) (lf 57728185999369) (lf 57728185999369)) (node (lf 139650796044470) (lf 8264979114614571089974) (lf 139650796044470) (lf 139650796044470)) (node (lf 140752589668568) (lf 8707691946493453205524) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1679499) (lf 3293511) (lf 1679499) (lf 1679499)) (node (lf 15906218149) (lf 774702703086764056) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485861384) (lf 950356288330924052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241449) (lf 8707908128071660404772) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 86865713987614) (lf 33538661834773) (lf 33538661834773)) (node (lf 113813078204559) (lf 122607492366386) (lf 113813078204559) (lf 113813078204559)) (node (lf 7047094321) (lf 801737494722134064) (lf 7047094321) (lf 7047094321))) (node (node (lf 999903581552427150) (lf 1144021520219095098) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 101717107875993) (lf 8264961094718503436332) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777875) (lf 9445561702846107680776) (lf 1777875) (lf 1777875)) (node (lf 2089211) (lf 9445669815625443835960) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 8264961079325340647440) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362575921) (lf 7527172404258653405242) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 765702100633337892) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026049810447) (lf 1008889885857579032) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 1004417077119418404) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 828753594928267302) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 107212584632344) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 918821190502973470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223439) (lf 134154579509308) (lf 6510223439) (lf 6510223439)) (node (lf 1675403390463279156) (lf 1044931877553012784) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1351717) (lf 1008919579315667022) (lf 1351717) (lf 1351717)) (node (lf 105015911276699) (lf 8265060173910305767468) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 8707908112678497615880) (lf 6510288981) (lf 6510288981)) (node (lf 17181868268) (lf 1153035862406725692) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532267570048622626) (lf 8265042144118633463824) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 954876376337989696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 8781442902787499622436) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973577) (lf 3162467) (lf 1140973577) (lf 1140973577)) (node (lf 3288719377) (lf 8265042148516679974936) (lf 3288719377) (lf 3288719377)) (node (lf 13893197963) (lf 950360687853895722) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 9002803834970951778346) (lf 8523735143) (lf 8523735143))) (node (node (lf 101715094462601) (lf 1008893184392323102) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 8264916056523206393896) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 6125057697579801018376) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 8781695110963702595632) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120685952419553314) (lf 9371630615761105649680) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11658630518499585720364) (lf 102258876825646) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1007709) (lf 1071934784022216718) (lf 1007709) (lf 1007709)) (node (lf 8658083937) (lf 8707908152260916215888) (lf 8658083937) (lf 8658083937)))))) (node (node (node (node (node (lf 548871) (lf 2105599) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 6862900443329807499280) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 116553870213166) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 6789140490831622602772) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3408183) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 7822347307946563190800) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 1144037459110920256) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 7010564478907416199204) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 3211625) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288702993) (lf 8265069170114444247064) (lf 3288702993) (lf 3288702993)) (node (lf 12249052440094493458500) (lf 950373881993625642) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110621361574202983892762670) (lf 9002812842170206535722) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 828746454143238280) (lf 107213658521640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 1144006672784932904) (lf 101717107859607) (lf 101717107859607)) (node (lf 941365585509941392) (lf 7231862342004387381256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249001717) (lf 9445804919216218685488) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638307647519) (lf 139646432968756) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 7674638249566820237332) (lf 1040479) (lf 1040479))) (node (node (lf 1171595) (lf 3375425) (lf 1171595) (lf 1171595)) (node (lf 59927477723173) (lf 6346436649659320827928) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503777927) (lf 936823495659749384) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 1153011673150750756) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256136) (lf 3228021) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213631667) (lf 6862963501421172195358) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465414) (lf 950373882396278832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657952849) (lf 8560172049193664806954) (lf 8657952849) (lf 8657952849))) (node (node (lf 12550627467) (lf 116561319460916) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813337) (lf 9371873823335123632168) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098997070630109380) (lf 6789194527430081380360) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153056760913527000) (lf 882806686598266936) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 79169132593168) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356260921) (lf 954863182198341686) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 1098959680723976212) (lf 876647) (lf 876647))) (node (node (lf 13758734481) (lf 3375437) (lf 13758734481) (lf 13758734481)) (node (lf 61026184060971) (lf 9371720692151699734552) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614601) (lf 1004393987374891044) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 9445831934216913190948) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408787) (lf 878285499884830736) (lf 14295408787) (lf 14295408787)) (node (lf 33538930286629) (lf 1008893184392462366) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297806) (lf 122607895019576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380158383141290032) (lf 828759092486406192) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 4362330129) (lf 113254932701248) (lf 4362330129) (lf 4362330129)) (node (lf 1531963) (lf 900814488306450476) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 1071931485487333384) (lf 1728711) (lf 1728711)) (node (lf 17114816747) (lf 1098982770468175932) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 22541666230281) (lf 3309867) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160329) (lf 8264979093723850162192) (lf 128105521160329) (lf 128105521160329)) (node (lf 8657575985) (lf 8265069188806141919290) (lf 8657575985) (lf 8657575985)) (node (lf 7852597349) (lf 8707628904894762926116) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431687) (lf 3490135) (lf 113809185431687) (lf 113809185431687)) (node (lf 91277957943850287122169870) (lf 7379535382582227583000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 1153037514090479652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429720636300764741676) (lf 1062940778772791334) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282224791) (lf 1008913529116033048) (lf 12282224791) (lf 12282224791)) (node (lf 31339772698647) (lf 7527172388865490616350) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 140752454680636) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 7674701315354766327856) (lf 2007269) (lf 2007269))) (node (node (lf 88255274414891845003001860) (lf 6346364587667236257808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001260109995) (lf 4295393326) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 765690006005432334) (lf 15101272277) (lf 15101272277)) (node (lf 115457138711701987074490430) (lf 1099008059235991612) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 126455112851590) (lf 8264852992934283558928) (lf 126455112851590) (lf 126455112851590)) (node (lf 35738356211759) (lf 1144024264971190318) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715))) (node (node (lf 92919001391241) (lf 3277113) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944578930204810) (lf 9371954874934276915216) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8412634141899923931268) (lf 9371954905720602493000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 828752495416639524) (lf 7449944167) (lf 7449944167))) (node (node (lf 5436219409) (lf 3539307) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 756691601904173086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027432139) (lf 1071972721200316458) (lf 14027432139) (lf 14027432139)) (node (lf 139654017663206) (lf 9002839863767970807850) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 972878684850667656) (lf 107213926957100) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802505322675) (lf 819747495453573160) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 9445471630853560107016) (lf 696403) (lf 696403)) (node (lf 17249001657) (lf 855781789896507442) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 7822194185559232315408) (lf 57727649128485) (lf 57727649128485)) (node (lf 96111964126363120197550110) (lf 1008918473160097844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2089183) (lf 801722101559345172) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 756688304577249304) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 950352989393338382) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 7674728330355460833316) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 133053390676114) (lf 9371720695450234617886) (lf 133053390676114) (lf 133053390676114)) (node (lf 100949364644899552838074382) (lf 1062965522348212272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315726417) (lf 9002947950159027896362) (lf 7315726417) (lf 7315726417))) (node (node (lf 4228112399) (lf 927848737836482614) (lf 4228112399) (lf 4228112399)) (node (lf 35737953542169) (lf 1008900880973807660) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 8707655911099364409352) (lf 729159) (lf 729159)) (node (lf 1153056760108089528) (lf 1071957873766400056) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 954842291477315600) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738356228145) (lf 9371954895824997842998) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 6494001601647080685604) (lf 1925349) (lf 1925349))) (node (node (lf 918828891648376964) (lf 3408207) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 34637904994319) (lf 954846689523777560) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 1004399484933111844) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 792724797909237798) (lf 16040960235) (lf 16040960235))) (node (node (lf 954846693886673028) (lf 107212047810576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864357) (lf 8264961087021922041886) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 116012436029500) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 8707691961886615994416) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509764625) (lf 139651063988288) (lf 6509764625) (lf 6509764625)) (node (lf 33539064487963) (lf 1008900880973955116) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023647) (lf 8707745983091911983112) (lf 2023647) (lf 2023647)) (node (lf 17249034477) (lf 1062957271447273532) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 79790579942186610048679940) (lf 3408175) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 927820693310537744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630403) (lf 954873077803057216) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 6789194542823244169252) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 3375457) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622125) (lf 927825091357048856) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181279307) (lf 116009617293350) (lf 7181279307) (lf 7181279307)) (node (lf 15906676941) (lf 792726996932493354) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677893641) (lf 107212987334686) (lf 1677893641) (lf 1677893641)) (node (lf 34638307581975) (lf 9371846796239801221150) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436416017) (lf 1153037517043269712) (lf 5436416017) (lf 5436416017)) (node (lf 7986896951) (lf 8707746005082144538672) (lf 7986896951) (lf 7986896951))) (node (node (lf 125355869667493) (lf 6862873421732043227152) (lf 125355869667493) (lf 125355869667493)) (node (lf 1126004372998013082) (lf 116553870114862) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 9002803819577788989454) (lf 15101272265) (lf 15101272265)) (node (lf 141304358887615) (lf 8560226103384309628990) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 756683905725431824) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956079) (lf 100059853537332) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 6789167512429386874900) (lf 1663131) (lf 1663131))) (node (node (lf 6198790635083801870468) (lf 3178813) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350187) (lf 711652307498156056) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302198343) (lf 1004392885984198664) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 9002839860469435924516) (lf 6912794663) (lf 6912794663))) (node (node (lf 14026940559) (lf 3162479) (lf 14026940559) (lf 14026940559)) (node (lf 97318323159184) (lf 7527028273677414498334) (lf 97318323159184) (lf 97318323159184)) (node (lf 130306155323589) (lf 950357389721616432) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983758) (lf 1044928579018129450) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1302683) (lf 1008913530458210348) (lf 1302683) (lf 1302683)) (node (lf 7010591510958326464662) (lf 9371783751342576058408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 8560036922513145774088) (lf 1728659) (lf 1728659)) (node (lf 17248985273) (lf 1153019369732145202) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061833) (lf 79169132544016) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200551866527) (lf 1144037459110920244) (lf 140200551866527) (lf 140200551866527)) (node (lf 106390194929471084095537232) (lf 9002812830075578630164) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1187979) (lf 3260741) (lf 1187979) (lf 1187979)) (node (lf 11879686309) (lf 774702702281457688) (lf 11879686309) (lf 11879686309)) (node (lf 57729796874249) (lf 950349691261059092) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 8707800041680603316260) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 86865713938462) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858267791) (lf 1153037514895786032) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315529777) (lf 9003074050948594499626) (lf 7315529777) (lf 7315529777))) (node (node (lf 999886538786652302) (lf 927848738104918074) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11511056563710617616424) (lf 1008900880973856812) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 581655) (lf 828737102253850632) (lf 581655) (lf 581655)) (node (lf 8523833451) (lf 7674728341350577111096) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 819734301314039824) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738222010417) (lf 954865381221597242) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 9445480653445977653284) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3539279) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049810471) (lf 918817891967991832) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 122606552842276) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 9002803832771928522790) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691241495) (lf 954870333050617872) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299797) (lf 8264979101420431556638) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750412361) (lf 129756532932668) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 855780690384879664) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 954875284275494988) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665754) (lf 7822320301741961707564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 8781587002582412951560) (lf 2023575) (lf 2023575)) (node (lf 17181917428) (lf 1062963868517138492) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 79791760605869320014209030) (lf 3522863) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32438747504683) (lf 7527172381168909221904) (lf 32438747504683) (lf 32438747504683)) (node (lf 55531042054213) (lf 954875276826345536) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 7674638258362913259556) (lf 15906709733) (lf 15906709733))) (node (node (lf 927828394321764486) (lf 3490145) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288719401) (lf 7527172385566955733016) (lf 3288719401) (lf 3288719401)) (node (lf 15772262603) (lf 950356289807319082) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8560081977201117233194) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252196339615170568) (lf 918841536971112478) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407757334) (lf 8265096195010743402526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573321) (lf 9002650693891923230728) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089207) (lf 9002947953457562779696) (lf 2089207) (lf 2089207))) (node (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 33539064504365) (lf 100059853537326) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564270233) (lf 936826793187835918) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 9445669822222513602628) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 7379454313390888255504) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705591) (lf 112155286831156) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 9002776801278559600660) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399558) (lf 3162431) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 7600770210677578252312) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503794375) (lf 1004399483054063624) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1044925280483246116) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 9371702681051725103134) (lf 1466419) (lf 1466419)) (node (lf 1062963875027697860) (lf 122607358148656) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976881) (lf 1153014971685634090) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671579283) (lf 13086752814) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 1008898681950699560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 7231889363602151653384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248887001) (lf 9445669812326908952626) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 954842291477266448) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1144019321196298398) (lf 9371783759039157452854) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140752589668560) (lf 9002839851673342902292) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1187973) (lf 3375433) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 7527046284777389129752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455614661) (lf 950357387842568212) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638012073) (lf 8781695104366632828964) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299827) (lf 900806791724957726) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717199) (lf 1004407182454145074) (lf 131405532717199) (lf 131405532717199)) (node (lf 8657707057) (lf 7674647272159237783600) (lf 8657707057) (lf 8657707057))) (node (node (lf 8191210140077751713934) (lf 109955995140131) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416639145) (lf 837764092986343468) (lf 12416639145) (lf 12416639145)) (node (lf 1827033) (lf 882780298319200264) (lf 1827033) (lf 1827033)) (node (lf 2056435) (lf 9003074058645175894072) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 9371765723749927010320) (lf 128104447385737) (lf 128104447385737)) (node (lf 70922862567473) (lf 7822320309438543102010) (lf 70922862567473) (lf 70922862567473)) (node (lf 1990851) (lf 7010528450110397169700) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723245044522893318) (lf 3490133) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 819738699360550936) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 1044957720103157796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 7674674288259443916838) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 878304192119652376) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 927828389891932190) (lf 1499191) (lf 1499191)) (node (lf 53331750412305) (lf 134155384815676) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724904574675183108148) (lf 1062946276330930224) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29140078370853) (lf 1144027568137027662) (lf 29140078370853) (lf 29140078370853)) (node (lf 138001528610995) (lf 7822347323339725979692) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 6493992582353198022670) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 1062977062656868412) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110510650499207) (lf 3375413) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884478223274941366282) (lf 9371846788543219826704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 1008919572671742016) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 9002803831672416895012) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 3195235) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 9371846792941266337816) (lf 35737416605737) (lf 35737416605737)) (node (lf 8634004080183119200394) (lf 116009885728810) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735119) (lf 9445525692740786323498) (lf 8523735119) (lf 8523735119))) (node (node (lf 101715094446217) (lf 1008893184392585246) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669491) (lf 92362466770984) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912724066449) (lf 6272631650169745866760) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880247) (lf 9445777897618454413360) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811084653856798556166) (lf 6198817656675055681552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1423172670715281452) (lf 900822184887795758) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007699) (lf 1152999578522845198) (lf 1007699) (lf 1007699)) (node (lf 8658083905) (lf 8781695128555888640080) (lf 8658083905) (lf 8658083905)))))))
set_option maxRecDepth 524288 in
private def p31708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc19c8d7b21463762856c45f1b6a0d9c8569061048642ce8558db8a15b0d9c6d590ab1b72090c6ca82cd0596375c6ba86db015e0ac414650ab86663702851c03f20e71a1c0fa49098a7e186a254c46f00b6150435184a888bf0d9c6d589091af600fc22f81f50cfa1a0c8398dd292031b1c13e445f921235ec098803f042a0d9c6d590a31b4242ac22f8db9048609746e88d9520c2374c1af8ca70d22401c43088630cae196c32f87490e9e1f2c40888151bb22154480866703fe001c022864b00421b240d38dd707de1cec38787ef1bb5117e4848d7b08be401c3a79099a132376222fd0a31b420a4c1b382c3194e217c4078897215a37041a5845f1bb142c636890af8da6186a22fc36708be36aa856cdc11baa0d9c6d5834b1bb21cc439a8dd30f26376a653c293194d0b0e6d082c31b5542ae85189091af604c484483291bb20d7c6e890991b710b0e83082c30716372a6e8cda1052608541b38dd0a14724246bd81310566428c844832f21531d4c3ed50a3856637546e081eb06ce36ac1ed83e707ca0a1414390a30e9e37641a58db904ba429e3988dd2a1470d9c6d58dc11b9611243ed85a3a00e372c098803f194a32a42d190a3214b11c430d50a38cc20084104866100421e140b4839e8b47401c098803f06ce36ac6528ca904860df41bf83bd1b2a053c16485a3133e176433084a7004124264848da10562328e1dc86871bb20d5c6e0490992120d7c651909f1bb20d446dc90a184ba374c1b38dab20ea0ee284fc6870e9e07d4008832c99470d9c6d58ca31b720974849cdd3057a41ca843c85f101e41ee44b845f8fa60ffc22f8dda921309d410a836712120a4c6518db91ba3090c12e8d9520c2374c34881fd10aa20444308ca784fa1b1c15e8dd499470d246e04909994624246dc4ca384ea08541b38dab048609746ca90611ba61a440fe88551022218401d81f50d063754363829904f90d9e15b90871b72424c6bd836712130d444844bb5926621821b3c3671073090441c4923807607b216fc2d305be368248bc19d07d90b7e17082df20f524266ec881f8d0e0ee240bc3fb04f6426c44b4707a02204fa1b3c3671bb212ce34382b7077300ec0fa43679b2a0adc1dc83671ba612b612c909c86d3116455e4367856e421c6dc82270d22199c8498d7b12121acc255909f0ec2248c4078853056e421c6dc8667212635ec113869112121acc255909f0ec224a440b88b706d20d9c1b28757194e328c65290a10e963734235802d096612b423e85bb11ca207c468893d0b5a1c1c5da86e51ba91d2e23680430d12123a383c91711fa1a4433381d7194e1a0c37a86c30d9e1b543258dd71b4237443a5872110821f8c38384ed0a5142868498d7b0a0242846e6846b005a11f2850d093194a11b40218689092217ac2d5509f8b32166c6e6892588da010c344849092130adc33390931af6241c40889250ec2166c85043b99b2a424c6bd82b7210e20e410a82591ba6199c348909f0b32166c6e6846d00861a2424884ab0d66242440b888f077142866e6904b8086412a84fd093107209646e982b7210e199c10a83b9111a2044492876087730ee46dc4839856e0c5240dc81b1071427633e81eea13724c442f43b9a0220ee2849c2b7007e424c6ea90958d0607d2849c03f056e421c6dc81f50d0e37648498da1212a42661a58dc0a12f17b40c750959b82116414f8bb0a1270adc805909181560a32847c5c5073d42362f485aaa11724b445a50898e9e0cba843c03b04aa07b2842c0430d1207c21f0c3e10c35420e496884aa1031b7c05a828ea0ff1a1c3a7832f002207d283ec131065d41ee6ba8dd720f302bc83bc6db051941d634190738e623752838c3290656004432881f4a0df179c31d484183b2012c16a81fe81ef16ec420892f11c903d607a801501ed41a66c48dc106a635ea7f8cff10ade15948344ff19fe241a42a98a789fe315ac2b08c8888a7114c7da8fa9089a3ef2229c4531fba111c7f8445388a6116c7e0506d9b82376c22d8db8a0d706640ce832ea0d32a042ac8a76a0cf012434881fea0cb02d430d50638162186a462c91f118941866ca8dab0582368282fc62b0bde160c31d505d81ca415a6e8d05d05ae375c2578dd0a0bb36842578d9ea0b718ac2c885e70bb1416611182171b15415e0cb81b6a07318b481c505589a213042ec50538db61c42828c6dd0519413e36c870c89d3068401044e389d21704271504d88da16943428492a0971a240fa46d98db21b5c30d504989f6186c36b854aa08f17dc0c650458332066c01050438bee063a820c8f1207f24d446d503d89da141a46ac4fd0a95208641088d4a07718b424e84f50ae6151281cc49d0a9140de3e487f6a06b1f0c3ed503389ea147a38ac6db05211c4e38a86550e2540c61e0902f8bf2063a816c84511f225021f5c289051a06460ce86dd0dbe186a0c3c1910b8a061a1f4c3eb0c320fa2815c161033e06fa814c70901e5409e32a864d204b0314811c0c30de9408637486ef0cc1407e37586f10cc140760d181b8a0370e8c203832106e940660aa813d02ed0d7619083f306b9405e235856d0ace11e280ac7230e3a3f7a809c197037140466bd81711b71403e6eb8dd50e3e36aa806c0a9015a186a805c64f007e07d2804c1d905b60f2c13e500782620cb2802c1d503c9) (ReplayFast.packedGroup 6 0xd640f48849109a24cc48c8907106e050409f85990b3605ac6e683c50922085413182490956374c6ca86910d65438e16490d9800e362486c8da10536370286ccdc1000e36241538dd504fb02ac36a90d884070b4c1e5827d04f6191c0028202a1bb1b1c37350d9855a0a3a860c4a100411a36235859b08f50b266d580071b120b2410b8d95042a0dec1178dd30d3e084402e805f002e3294654832d0ea24372164cdab059243641bd868d21c6082c10982510d4a4302871c37b21bf005c196468d878e0dec65486570426017402c8d750d1a36841ed83e520ea372c0df82cf035e2cc2346c0071b1207541628295014a09ec431892d10961a3286cc2c906f6437c32b90d90425438638881ad0a42037a86fc37b0655436e32a865b0426435e00b8330a013375c6e586c9201110c621890a7802a006c1098657066110c62188213002e01641988d750cb60b1487044318caa1a941488dd7058e3682164cdab1b2a10c41659061059a0b246ba8dd71b9602bc44fc6db07b60a42218cdab086224c4423868d9b82001c6c481d5054211246ec874f21ae1a346ea866f03c607948348023005e401c0988dcd0b4a40c40a7468d8e9e435c0038d8903aa3294654867f092607840f290690cea19ac8038dcd1ba60dfc23680410b4a415424844938cfe001c6c48023005e00ac6e68d7b08da1694853444983aa19cc1aa81e2886336546d58493113e217c42980071b1207541af90db06f207ec34686470d26372c002804b1bae35d4843827f1b421b6c0578291078e370422484310fbe1c3a843c00721ce3622249cd951b56001c6c4849306520cb43a78dd921ce001c6c48673078e07548438da107b6372c6e0844906aa43940f1508790be214c13e827b0c8e00140ff449390be36ac0038d8903aa006c008801f025204d40988d7b0056437c871832b0ca2196c3a487530e9e3764339835903ce212c426892d1232244c41b892921d2001c6c483590ce6124c6ea90870dcd124e0038d8906b200ac6528ca9028216642cd8dcd0a22124a874c0071b120a4c14a828f1b41438e0038d8921c6439e1508dc0a1c70f1c0038d891af600ac0ea827d1b420f6c6e58dc120d2112487281e0a1bf001c6c481311af600ac42f88531b2a36ac0ea86450c8e07fc002804b1aea437c1e390e31b420f6c6e58dc120d20a8422481e721cb212c496889b07f5438e0ea829504f5437e0038d89026235ec099801b0656195c3a8874f1bb20d6486f826d16fd43861488da0a1bf1b0c6528ca9052236843648dd70e22150486ec7a50bb1436e0038d8903aa0d7c1bd8d95042e07f286cc0170651435e1be8133065942ee2f485d887231a7c0038d8903aa329465481e903c2198c3398675042a37646e686c10f1241541c8805d0421424e02f8210a09b01048265075800e36246e0906906760d546da8dd906f60d9e3a79006800f0d9c6d590752176001c1239092901f1d3c19547b1901e0a023d4c7a90b861ec2003c0071b8106960d381a50041001e1b38dab20ea42ec1218db908ae001a86ac6a52193016410950bb86ce36ac6e0845d2191001e85d80071761434e0ec885310be07fc002827ea19343241b39061000e2f9a860d0c11ba5434643188151081433e3e183f0a19b196c38750cb8cfa0ee2864c2b106ce02ac14686d50db6403a863c699194d4316429893110f20c3a861c74f1bb143063928dd6a17f24b444d50bd836a03ba85dc3671b5642d43418dd5054a370285cc6dd0c3542de4968912a16b0a4c1dc50b3820635d2856c46d214f147424945118a22186a83ac03b20e942861e583fa92571fbc21e475f8ebe050440d892aa10f1d7c28090869223192c488893111f9426633e81f2a0eb07cc33e9074912f1a0c0f9480f90be203c44b83faa10f16642cd84931b9941fe2368492a0f7017c2ec4ca78fde1c3a651c6990d8122de45b89191251248e02c820e90af02bc38a43238416083400a865505210ace34f8dd283b71a1c0f7400790ae0c8c42b81db000e1a1c1598dd91b4237041e6834b1b6a328c6dc485783b6001c1e38857124636e485a8db520fe37641a88ca69ba302ac1474ca79af600fc09881f50ca20cba491d0a110af076c00382b11b42215c6da89231b723704651c3c70796372c1bc832b06521d3c0988dd906ae35ea491c8571b6a076c00383c7122b37041a4834b1af63764482c1312111215e0ed82b1000e36841e68dc0903b207448a45a39262214a0edc3671b56075c0ec81db1b2a36846da8857048636e448281eb1b820d241a584571af6376409890890e9e0a1414383db07ce0f942d1490583ae365442b82431b72328c6bd803f03ea1a1c84c485783b23684159c2b11245001e00382b305870a4c49142b3800e0d9c6d588570d0607bc0f982b3002200fc6e08da11af60d5c19e8dd91b6a1d3c19682c3210e329a42bc007064637541b38dab0cfa429a408c0430d1207ca22fc687064700ec0f9400788be36d485988570562215c85b825d1ba6090c6ca8691215a117c6da82151b423744653832310c2204442a81ff000e41ec6ea8665120941ee85688571b42329c42f880f08be36d485b83671b56370419f907b1bb1215e01d845f1b6a07d43438dd9067e370240ac81510ad241648086c710d2192c40e8904a16f0a4c85050759ba60d9c83a8daaa16b)) (q (ReplayFast.packedGroup 6 0xe460038d8904320a4c0ea8dcb06ca37041a390e71262211c0fbc1e3089207843378dd909263752001c0231b72001c6c4821903ee080c1568da1194a32a423280031bae07f414980231b72001c6c481d51b8241b41a382bb1baa19bc0f18849126622341fd41fd8fde435c38984410a7e0f7c1ee861a8007008c6dc80071b12086414981d50d920b5c3498d7b03fa24c442a88471266218413f80030722430e1a38dc088cb07dc1018023000e0d7c23290c321a6375c86bd0c70fde09bc38980e90635434e0118db9055a368416b90d3159611646e050d3804636e41d383ab17cd430e0118db9000e362410c82ad1b42110c3f78dc11bae116416b8acb166e2e0c0e08311146d242607780570bb111966ed835f1142008c6dc80071b12086410182ad1b420a4c2328909074e404485083c71b82430c1b38dd8a1874394224489d92322272850c131065124266dc8465000e362410c81f7194a32a45658aaf05ae09bc6eb86990e1e1c443f8890891430f740d9843a8f631a6438743fb80460edc6dc42038526008c6dc80071b120aec6ea8dc10f62365410c820306be001c6c481d50cde008c6dc834703c6212c496889b11420f1c1fd48a18cb62282814c0a505aa09fa450c0071b12075433780231b720d1c0f188491266223422c83b520fa4042101c293055a368436187b11b2a008c6dc80071b1208640ea82bb1baa19bc6e0834703c6211c4988d7b1bae214c42f82031b96212c496889b0cb632a4450831107f60f1c198843b087a006c09a8133205206da1fdc0231b7211640038d89068e0fea814c65b086e435c814507588861c2407a4d7b85ae35ea450c0071b1207540118db91b8219bc1a3821903c6213448c88370d86196c45083c7066241a609481310e0d35ee34990d28e0f001c6c48d7b005636e41a387069143001c6c481d51b72370433783470432078c423893110be0a040528d75022a0c6a101c36504051ec60118db9000e36246e083470576375433786c30caa0ab46d0829303aa22840f481e30006085482a8dcb088e0f2c3d8505587160832450cdc10d860a4c0038d8903aa211c498885f20aa0a041e388a0a0ab212c496889b004636e40038d891b820d1c32a8293014a35d402c8dcd84260e2c6e584472141228636180071b12075414083cb1b960e2c86d43918526008c6dc80071b1207540f481e10cd608646e983911b2921963bd842f8bea1afc3d6440180be083a1f2c1d504320b840fe42df855a3682164c0af0519050633f87d6804737040a0837b1b2a0de46e5802306be001c6c482c907ca368416f8293054e418c6ea43e78daa0a3216fc00720d237041e38401000e36246bd802b20d2075416f43e5800e36246bd802b20d237040ea829b21ce24c442382df885e07a2164c2c910ca0aec4328dc10046001c6c48ca5195241d46e683e51b420a6c6548ca50592008c43290751b9a0f946d0814106f636541bc8dcb05be37041af83c7000e36240ea90e71262211c1f390e3085f415433990c287cf001c6c481d5000609ec430851d1266228421743e58d020f941f386d50a221bd283acdc102820dec6ca83791b960d7c0038d8903aa19d401790751b420a6c87188471262439e429885f0405438e6e080071b1207540f4905506aa430e8738dd2a0eb2194831c6d5212121966ea814106f63654011837906fa0b246e0835f10ca240615688a3833a1f0c1f74865800e36241538dcb05be21946e58ca9018a40742258a2b165207040e48abd179e060c31d48658072001c6c482a71b960f1c0ea8ca9085e228c48c88651202368405580cf022a40746ba844b035e2ca2217c03920c6033c053842ea0c70454217cd75089606bc2174141800e36248718dd502820a9c6e04927a0c600820a0c0071b12050487a8dd90ce6008c1e381d51b82430c83a90e31baa0b2487c82ad1b421b1c0a090f51bb2370486180071b1219cc01183c703aa000c01582811af6218c803892d0e92249c3ae50f9a1c6050487a80071b1243e40158d7b2152401a87cc14121f2430c6e050f9800e36240a090f51bb219cc01183c703aa07a4425892d113643e46d083db1b82372c22583fca1f3211c498885f21c637540038d8900460f1c16481d50d8e0a040528d7521ef045418c50f3a136211a871c02321e6067487150f58e9e0cb2879c14121e31d4c19650e3994a32a442b90e2917323b445c50e385920aec87150c3800e36241aa90c3065943be2d18846a1db196c19650eb8ca2196c37a5055800e362433581d520a9438e6528ca90c3606ac36990070ca21bd283ac40103d141560f481e520ea144a42bc5150c351006425892d11361002289c21d1b2904fe12482108047438c0038d8903aa04fc1af837906f6372c6ca80230a2641546e9866b0d2208740f288471262214c10081fd00960b4c1708d751b42215c6eb5055a0aa439e3cd8dd8a0ab008c0038d8906aa3702289c0071b1200ac6bd8131211237041aa8dd8804704fc1bd8d9506fe0df487180071b1207546528ca902820cbc84486510cbe1d4c6ec867321ce07a40f18023005e00ac10e8dcd1af6374c82a81a9091e144c30d50e9815e0a42873c84d123224a40038d890ce61d243ae4141826a04c40d5413fa1c60b240038d8903aa0cac19486510cbe1d3c0088129026237646bd86730056) (ReplayFast.packedGroup 6 0x1f5a383c707126d37360cb863102b606dc6bd8dcc8f8b1f1c3e28660a0c70b747b050618c5e1f2421b87f8a0bb16442d545a78b22169a47bc8f911ed415636780de8ebb18bc3ae40a18942176204fc09f001a0282808c699201f19dc360500986423e5a6edc13d0b41202e405863c9bb30c847c74dcd81c2244c08981889b9717e40c54d95874e0dd2425c5f9109535ee0b2905c9aeb068407081b6911722bc44548ab91ee23e44554ca991de2dfe49c893696fb189c3b884130fc524a60a581aa922b189c3b8842b0fc5244e0a48145004123065be88a18c561d7244dc49d09cd223625e886191b624d4460485f8866059c80e483d91b624d441e475d8be21d72429c15b0315212e0af818a908b1d8c3b38660902f23e4422475d901a18f2383c939114d1aa60ad901c8d4f18ac83741e5805e0792324c5e90b5119160559076889f01cc224c8531262208a218c6a90d4e1762200c6db0e1d0f963e483dd8f061fd21c8c6a921250a062ec86a9080104d632d8135065d09ee32a81f780a6083a011c0031b6a001c0118d8881bf19dc37a402386763702001c0231b72001c6c480031b5608ac140826904f641840fb80df16fd0a060fb80df07ba0a0442689191252211c498885f000636ac01180071b1207541c88dcb071610c486d90a707ca0a446ba8da1014a116c13f8dd70c8a19243528213002e0cc43a7875d1bb10f9602c836904e6082a1c8c0231b72001c6c480031b5608ac0fb839106be10c422783dd01be0a04424893310f60c3c5bf827306d242ca1eec003210e36aa1edc6d501560ad41474391804636e40038d89000636ac115827b1b42113c14a81f701be0a044248933111a0eda13dc0ab03ee000c38a82910daa403a0fbc0231b72001c6c480031b560f1c13d8dcb089e37041a382a121ca07da1b2c3650d260f921b4c69f21910a060118db9000e36240018dab045611220fbc0231b72001c6c480031b5608ac1a381f684f70f1c1ed80231b72001c6c48dc1068e000c6d58da1052a115c11590e503ed0026059861a8007000c86c8dc10046002400180df03ee212c496889b1b721164201400380120e4400180231b72001c6c481d5078e0f6c6d08dc1068e0a6c0fb8847109624c4496885f122609ec6ea866f0d8e0a0405180a51aea0da428086e684f70e441ed8da1000e36246e0829b078e008c6dc8347001207dc423893110be0f741ef800303aa329465488570e0e09ec05180a506d235d2004c391004636e40038d89043208cc6ca80091ba51c1e6548ca507220f7c1ee885707b6368400180230e0e00540538d7505ba0b546eb8d950d4a0e2c1094707800e36246e0829b06d235d416e87070d9e375a1b4cdb9022a033c01c9011030e0da2383c2dd05aa375c6ca86a50e1e1bd43f7814087230e4400180071b123704153829b1baa418c6d04493a17e212a232c5f50bb111260fb8dc08723001c6c48dcb0006008c6dc845121862ec216fc6d50515080e36d828a83fb02ac14440df804624546dc400987161a7c126820c80070b7c0048023000e0a4c6ca8db91b1208646e0834703ee211c49880df1bae000c836884b125a226c0118db9000e36241a382930805037e3648d7a80070a4c6e080231b72001c6c483470012365410c81f7109224cc446839107f635d4001816b194a32a40fe8459076a0d7c45086d88013008c6dc80071b1237041a3829303aa002406f82331ba61a7c15990551aea372c05282d90891037e0118db9000e36241a3800302d60a4c0fb8847109224c4499885f111a037c0038d8903aa1194106801700b2195c35283311aea375c1e380a50d920b741414009804636e40038d891b820d1c14981d5042a07dc423893110be080c35280091bae35d422dc6c905ba029413f4203800605ac6e082150526008c6dc80071b120d1c0fb88491266223406f8847126220b442f81d50426005c02280591aea02941018dcb09260b746eb8329078e0a04361870f0fde116a249c0a5000e36240ea827b04fe0f1c36186c9087643846eb4203814a101416c849281bf008c6dc80071b120d1c1af838b076a111c6e540038006365406f805904060ab46d08293004636e40038d891b820d1c0fb884b125a226c6e6800980b2119410180231b72001c6c4834703ee213448c8837108e24c442f86570cb2081c3528dd70d9241a401180071b12075419883c70502028c004802100721c1a232c203004636e40038d89068e07dc423893110be083c10586a507164022159c69f049a248a101c0231b72001c6c4821504660acc10740df8006365410182ad1b4235d406f82d905ba372c6eb86a520aa085438787ef1b82116e6ed8293004636e40038d89068e07dc425892d1136116c20140df855a368405280031b2a080c14980231b72001c6c481d51b820d1c2328493071607dc423893110be20b413f827b0d920f1c6eb86a50e22084c290804501be06b421d41f7800e36240ea81f689270a4c0038d8903aa372c1e5827b10c624b442581e30cde0aec6ea4465804636e40038d891b820d1c0018d95055a368414981d5042a08cc6e9869f20aa372c224c4470796205a001c2ad1b420a4c0118db9000e362410c8391000635d486183fb80960b540ea83fb03fe190c32381e321e640a21fdc1d510a621544988933108e21840f186452051))) (q (q (ReplayFast.packedGroup 6 0x14ba296c6250a59149e31285268a57189429541e783aa079a0f0c1d503c122564578894902723e4409400b925a002a413c92d104d22f649988bc916724cc459489992662262424c9331091232e48f88ca90d7247c43545bb925e16ea42ec92f10b922064978880906b24d441a48c9926a2322304c9390c1104b649c812c912324e4448486d927221b2452c8a5121922ee45288ba893723b424d483191da20c2414c8ed1051223e48c888e906f246441b464b9262192a416c93110591b3648786cc8c9723f432548e59206192a45ec8ff0c9518264748608906b23ac30445bb91ca16ea409c8e70b75126e45e849a825b20d4096400b9026002a100c1d70401430e31190c2a213065c85bc15b03711f9e31387e6a12718ac84950578bf24482829c5f72259212e1e0884a8c931644324480b8c5e202a22dc1d908b521961df88649af718c46bd50378c62415a818c6a520a536d6317903691ab18b446a448b88da122a248c46d09211d562ca8754826f165c09b463f8c5618fa31dc62b0c7516b62c885ac8b5316442d444ff88e213fa246c46d0919123e236848e8a8b18b42a246418c5619022a3c62d0a8d150e31685428a9318b42a4454b8c5a152a3fcc62f0ff11fce31787f28fef18bc3fb4d89800e3622001c0031b6940ae0af9030837b18c40de41b78c6206da0dcc63103711fd631787f49f7317bc85b4ecd8f7a44226edc631205524de04885f9126e36f605f80b711b524de2fc815d0942410c3d084e691b700844898159031104fe2fc86ad047a08a411a823b09c6139c84285d50942127c7488e771ca640c409f45ab914216aa31ec62b0bde18f2469c7fb142522160628bc88b57234c2d5483b83f22eb22d5cbcf157a073c51581c5165218c46bd88c10b561ff45e88bb1229a0ec45dc8315175a082c17b8ecc8b572af446085ab07622ec22d5cbcf157a073c51581c5165218c46bd88c110762ee44428bc700da1ac42d5914f1b7916ae5e781cf1456071459491170c6216ac2e2879f20ae36ec08d8fb8910b2f3c0e28b29039e28ac41d8bb902aa445c2f28623118217d449b8fbd0afe2f2430f863711de23c449c8935110a236c8858bd10eee1eac6ed8bb0926f17d45e781c51652073c515883b1772230449b85aa907718c4460914d02ce415c0748bad062a1c4c5e582f70e063d422d5cbcf0bca05544038bd1176216ac0bb883b127222148854937979e073c51581c51652445c31885e50c4623040b680c51792187c31b88ef1272221449b880717a24574885c77122162eb20dfc631037d404e3189012a2bb2ee40b3885f20ae404c5df80e9080a1ee45e586ff0fc9234e4698bcea2b7127c2ec51598c6235ec05b81130042058482b511f893a15e427351178aba447c88b5157802e053a469cabd11a61fec1e291570ffa2f428abc7bd07ba45560e28b288b5704e409e85aa91a72af42f28623038a073c5948a2b078a18c40cb8167036e4534809885f01a203a45e88405177e2eb45e587b90e0a1f9449b893f1272247c47788d30aba18dc2fd852a9bb717943ab8769179a163c30e8ddaa2a735d401041bb8c6206ea8a6c62f229945460188096a29f02fc04e514d82ce10e4809514b827a2ec28a4c7bd07b9451e31881971af645160d5814d028e450e05b8020a28318b424e85d8a27f0d441ac8e8ea27b08a47284d758c6235d289cc4c90bb134d62cd8d34a16f18ac89c48b5a16e22d289dc15f0319218643084b881c303840728020a27315f431d51378e0e11a289ac7c10f7e1982899c6190fb53b360fc8ecc918724bc46151318cc221143ba87a6a25f0f74596512d82b602440c4512b8a9e2f72894c9390c4e24dc3f151278faa40443d3508791822ee45d681f905ee0c545e3856d0d62449489385d90d4614d41c88711210e3b52893c6131a5633b41b481b6a24b349c76983910bb1448e3dc8627083e1dc43f151218ef60f043d745ab8b562f3288fc0e917950f76318843907b9167e2c7859ea23b18ac31e511b8bd616aa88cc8070eee1eaa1f2c62f100e0f9288bc5670ada15745e48bc720762f2a88ac77717a1206600588ed1031444e31783e4a22317540c448df91f2237a887c62b0be618f2419c8af1065443630d85d90a6602c402d80f2919b24e4466510b885244122d5c5910b55247648f891ca21318bc40387770fe943f63c190fd20c11aa621b862f0d5116ae3b485aaa20f18c43544877915e21da882c1f906ed440e49f8873923e21ca880c31d1ec943f63e48435034643f483c83eea1ff1d5c3eb50fd8c62059c0d181bea1f713d430d43998e861b8c3ed4397872e175c1cc485f8c62217a1f2c43507c943e629c80f4a1e7024482150e7810e01ec01050e58c62065c0db8d7b01c2046c4898188a1c70654443508d8b224232443c37507ae221c449c9351125438601880cea1b724e444250d9814e0082471c93911c616ea86bc77d0f021982869c67f0de922b645788aca19324fc80ec91f11a526163188437203923064c288c0a187178c2b68636a17f1a7c36050b3a01a00825bdc07b161b02dc4894aa78f7e1f5a509c62b0be218f24c2cb7b130a072c0e881d3161a2a9c5098dcd8bf23732853c04f0135424e2c0863aa10f193c360506f8c321f5a746c3551d1922264978888907f24bc41f506d8ef21dd433050698f86) (ReplayFast.packedGroup 6 0x1ef43bb87f30dee01942fc8bc71182449c35887570b422eb446e82f7123a1d0437187d888ef1ef43bb87f30c5e01942fc8bcf10961d6423b815b210d1d661e18499811e061a23bc84b047f3b34096843a82232f3c09f8bc7179a08fc4428a2b0bba187486188f1207e04e42cf84750b4211dc47a891d11f620cc47988c300ca17e42b6898d13162ec43ac81c91652056c81b80d1175a0bf424c88c10786063c031811089331ac403584bb0e8e1d1424c86c512221b9a442c13911092f260ad8d751af6244a442cbcd0bba187486188f1207e167c23a888490bb201c3de883b8eee1fca11fcbcd0c3a430c479885d00ca17e44258bb9179228ac0e48b2902b6062c0c483a10786018c46086b1061620ec11f4bc980ca212c5dc8bcd0c3a430c478903f11de2dfc2fc85dd025a03145df8bc9224611d45e8859d0eae45ea8bfc3270ea945de2e085d503191af635e8660a2bb13d42a5510d8d1241fa849c15b206d3dde2eb818e9a2f407447a493782b6063a499c551126904fe09f8bcc91f30724594413f979e24dc515857100ca263c47c813f011a0254041904511820c741858d171652056c0db89330b1203ac0674933931e01944998e27814e244a68bc93722ed04fe5e788f9126e28ac2b880650bee263c0e48b29032e056c0db904303120f0c0a481ed027e162407580ed122523e649b8a2b0ae201942fb898f22ee2ca4318819702b606dc47c804f011a0254460831d0616345c2638bcb109604b405e80210b2e04dc2ec87750655345e032898f12662f2e05e891292670194425812d1c4e2ee45df8bb103da0c8473b8f3f06b20cac3b18f7691f3019449b91771652056c0cb81b701a218c451585710bee40ac5dc904303120f0c09c814911820c745d881ed061604fc2b98bcb126623e43fe8bd10f7a1ddc4c2910d177e42841908d1691f318742ee863711de23c447a88cd207e2474296859f0e8a12548ae413f9456019482183c311820c2c18e902b0bee424c73b813f04363dc43c888f8a2ef0724515510782ba236a872c49d0b1124de8bb8065012217dc30e85dd131e40ac0628bc9126e1fec3fe8bd10f7a3b343bb917b0fe61d5c37b8bad220e04e482685a111b223348bf8579179613b429580d91652056c872517f8bee138427185d50f36410a883c12d20a610ea49bc0c500ca02448158bb922ee17dc30e85dd131e18dc47788f116fe40fc8bf81390b421d5c8bd8bd12246441c5df8bcb20d215e449b517f80ca02442fb898f22fb06240ae8dbca2f7201c3de87770faa1e9c82a87f2a2f31b3c37a510780ca1bfc3b891230fce2efc202842b220e2ca28bbc567110945d64049148a2e710e40dc51718c2a1f6a032c8a100c92af680e893f0fcd223623a8621111a167a032c06514562af40e78bcea2df00f4247516d81da40da8b5c0a7019d45a63c184390ff1458e0ce87c322c5459e0278098a2cb10dc3e487f49087407442140a180ae02828b1c7d90fae186c33f86d30de9458638087e4a2bf1eb435684baa2bb11cc35684e4a2ab180c3f0514fa01a033a8a5c1a3037d44fe0198098a25b00c406780150131449636c853f09fd448624e8544a23f44d43eb51158ff61ff488a87aea22f125c294510b806e1232849ca2b175a0c6417e8daa80cb019488590931792417c2b28bc691ff05a447f5093a21617c48495041a0821672885cabd179e019488b915480cb2284032450588ea167c28290ab91962372298c7f30a62186a833c52d21921f92499c7031759247e48f859e80cb2af45e781c5165201944c788c4923f40fc475c8f10c6d23166bd88c490c3188423a88610b3d23964108920918b02fc08b80b7206e20f60b080208d5f171481b45ab8bea1afc49984e480cb13bc03240898d0a123a032cbcf157a01942d5898f0d5e07145948bb10112000e85580028d5f2af40ba806580ca13be2f8863a82db19ac802412d833a06aa032cbcf157a263c03281c51652065c6bd812d157a2ec40e28b290bca16ac4c7861d02da13bc044c08922b113be2d58abd1b72000c6c483bf06862ee42d0883d11d512e60b0813682db452c55e4065957a2f3c4c781c51652065c6bd8065025b45145e64065957a179430e85ab00c605bc0e28b2920ce18dc3fd858f1762065c318816d131a262c3fe8bd10eee453476687bd1772101421b87f3177e0c840628bc9123e167c46c88dd21b62314465837506e216d43b9876f0092442c5e3806509721abc39685050c0a13c4277812d11c9442e2fa86bf09ce447c2e3849f0db21c42833c8f1207e167c48f8884a0b31ef43fb5049a07e167a472c81911c9126e24d88e4a05319ec24750198f7a1fd249cc7bd0fe524d627685269267174c3d649318082123a497c4f50a8924b638084290fcd247e2398475178e1afc27149198ef61eb2487c169121b01542ec49038f1e176247fc163004123f62828527119a231a47ccd29224923b6316904886bb0e8c1ae48eb8bc24062474c357227d079633a81e491cf075c81448af844241623f1c22920cd07ee0eb81fa83ff075c0ff427f83b209fa141c1d9050511e6235847888f711ac23d447d88d611f20f1c1d503c507a60ea81e88a53189429445a18b1e16822cec58f0b3918de31186368c53189c3f141b18c5206c23f2c6270fc91f8631387e08fd3189c3f4452f8c4a)) (q (ReplayFast.packedGroup 6 0x1cc944c829109d4a1e32a86f4a50b099418e5277a4ee32ac1168cdea4ef08bc93b52838d4a0842696c4db0135327e6678c9f046a34b2921c69f0421351e6a3845d2485351e68f84631a8d4a06508840b14d14976317863124ba4a0492c9255a4aa2d92940d25d0c5e18c45a58c4b24ff109461c527d908e426c22d527b8d3e014c10852798d8e09fa928c63124a249e4216842316a549e6317863116ca108462d52778476325a93ac6a5041949be02c820aa4a349449375273885a316a938c41908562fda937c62f0c6249bc6018419166949be31786310816103459d4cf199ae347c10b8cf0a4db1a7c92d526b80a6082a934c05324cf1a7c1075265808e01ca931d0ef248949862f18c6ea4bb18c492e925f8832104c2068b48a4bb18bc318925d187e102c5a8525d8c5e18c4203841116b1496e10780190cc10826104839ca4b310ac20f8b52a4af012491f5255883a316a929c6a5041d49463178631082e10542048b58a49f0124100524d8a3646ea923c62d0c62029c923524b82421622924c6c904fd491e089923ca48b012c171923ea487116468d4b8197022e1c2128b0ea48305d4037523f8d2607fa91ec04f01e148ee35289228b7317e43d7437386920d34752437186e616e41b84da7845e08d46d352398bea17e404e5237852a48d60139004a467017c02c8544a46301cc917c8bb105538b69178e2d06a63a0a917c33d0676381a916c7050fc948ae24b85570a5148a6381855d0a55489e0e281cb15e14896099838d065932262b38c88a413154c2ac8c8a991315742b68c8882f301440bc9208a44717ac3b485a6a443135433d80370921487e2ea84c903112eb62ef8baca43b19dc33f87a6a437178c2ab8636a22b1ee488a47e18aba1bfc90c87e10b6216d431b8d170a4d486649f8941203a23dc29385af0c6d485e0a585ed0b52417434280bf018a02dc2478091242b441c0c452138bc615b4894521181560a42907c0370cf61354247520d829616a28fcc91d11e9364634086850fb935f66c8822f044608ec6be4d91a3f208d410e8d90a3f347e46c0520ba4163c5c74f82951eb9482e905829705423992905ce7905363bda904c0330139481e10e81e2a40b04540918544a40708741118e70a4031ef43ec51ff8a361622739cef11ce60a6c7ab51fda3fa47fc75582a51d3147fe15082a31f8547f67398f69054e3d5a8fdcbf104ee306a8fcc2291c9d47de12b81eca3eb1a0c0f751f38bce44728f8c5710ace27d28f7c041004147b630f8636a3d7187c2b38636a3d303b40758020a3cf196432e8710a3cb193c38850d9a386404c0cb814d02ca43640dd51e38c06149a8f0d01f0fb1477e2188212a3bb13f401051db8da613fa8ecc5e909cd475e01c803d0b51475601c91ac81c3470c07051d3a1ea34f28e8cd9b02de384a8a2d19b0cee09b2274d0452289038607081bda38606f40dd816509d1466e01d919aa39f029c0795159824e02fc8ac51cd8aba44a28e5c7b9225147268c887d68a3f185428f51c7834606ea8e2c5c50baa13928e1c19f02c206e28a1c0bf228547065e684788973067c25c51bf8de61f628dec829121546ee29c8588a37313b4295483d82ca20f2718c33b1c6146de37b87f2a36b17bc2c18640a367160431f51b1833213fc30d51af833206aa8d6c19703552eb63108475175946ae14a82a305423c628d4c29b053a3d7a8abc00d22ad469e007801b029d141631084ed10c21cb428251a5911224f48914ca98fce32a431b51a38c4216828d0c69d0d3617628cfc61d0b4146762b2888ca30319e48c04fa386422972763c1c9038a27aa0ecc1d9052a0792249c29b05423bfa201c1e30926100a746cec71f463a347cb4fa3867e0d0c7534ec79d8e3e8c7f65129a25218da8cdc683057a07d28ccca51168e070456e44458c6218bc22251978f860fb26afc4750b3d1d463a890069a870fb482883e89a7b1f0c1f891950fb133966698d5f19ae0d0c69e4cd399ca350c1aa8cd299cb0cfc19d8ce4a32b0ad41f34fa386763e8a8c9c039029d222e4458942a32318640d5518f812a0ef40af90428c93120c0a68648a25344a4477518d9a2e14b28c5c69f042546260078098a30f177c28251858e021f9a8c1c2fd0e021d128c0c6770fb945ee0299150a2c311d47e551278d321f1288ac42322c142ae3de87d6a10f1b3c3304bd18d7e1eba5e7cbcf158617945f14bcf8bc217745624bcd917621425e3c70b0e1219825dfc681091d06860d080eb036d2ee606881b697631c0c3a14bad8b3a42ac2864065914201924c7c7710b7624f2088c7c90ff1019603281110296263a594c49d0a8528ae0af818e931f446c088498d810205740c4460989da18224c5c5c30bae0622488c03d091923e601e88858d0a1242419c49712691d0630e85dd0ac611d448f447781ce008209fd045035504465e7813f178e15b4032898f0bf204443fd87fd17a218bc3de87770fe611dc515874103922ca40ad86a907ba421c5df8bb9175a0c641e182fd2232445448286b71762211419087090b163cfa3a0c8f900ca212c3bb862f0bf2056c0c583c3210d11de5e781110ffa2f443fd813f179a11dc09c87fd17a21ef43fd87770fe63b3431780650bf22f1c2b6861d0bba263c5e487410786023c88c91152056063c35b843b0b9621140ce86d88e83) (q (ReplayFast.packedGroup 6 0x458c36785c90fe50df61be85d8a6b3193438850c188de430297bc56b05fa4bda9abc0bb11fd4d56372850aa6a70a547535065a0ca0faa9a8c2fb060a2eba9a7cb8505de230203ec07d00414d3605b80bf11fd4d2e1fc8d1ca6931dac37887daa68f154c06c92f480fb23fc102807d01ce129403048438aa603640d8884325e91c5638a93290336186a9a2cfb106a63a5a716ce2d1d1e3e241a08e38a68710c4108534188e213f4489533f84d20da4139490f8336184c0af92e9121e244a72ac65908de19742388e54a59f48342f6814b12524b3c236864925a2411299bc0a7266d4cf62fb809aa677057c1cf5339856e47da99bc04f01dd4cd65bf87e6a21b010c8865333807e07ca998c03f21294cbe05380eea65b1e143bf901e851f1f04147532b8416083402e84308113179c82e808923c54ca605a82908a1b0a8476245098a1217ec28653278b8617141ce5029899a40a2992c5330c354c8e250808509c94c862bd84fea63f013c04b4163872e0e7c0b1832ea63b0ab423b531b8d0a4c6601e907e871b0e3c1c685d8a62f16fc30d53158cfe1a042d6531389da154438292190fcd4c4625084e688ef02ac06740e381c611da987c68703e54c369868425085a3002986cc6908423052985cf1f1dfe0a847354a03839e280a847c5c3211d4c262b48551150d414e5e4905282cb065c0b29012a60f03a481b41658376029c0b250e589ca4394271530584964c0e029809aa083158c23a90410c6d4c062a3854b093a1632966c5ed25994bfe25092dc87b309dc1ec52fd80fe139a97dd00721ea194432d86f50fb54be621291caa593441c0c74c3f8822102c61f525fa4be4b245ac52f78e064bd44728742a5eb1c0c8dc52f3801a003c07751b78eda46da978c309060a2302977c147029a0082976d19303553be673d91a91df14bae147864f03e94ba623785930bb146c600d8597236102e605c80c100414b9e90685ed01124b32883c5c5220d04de0ac8136a5cb057403052e3a3ea07bc34387d4a5c33d647b1859b1c4944462e091109eab3d5422c84631ec93d567aa845d1f653d267a4845908a2118c7ab4f49a5c23d2422e8fa4a5c311542258f46a5bf128403052c988164b2296ec4e709c24b6e33d907ea5b330cc0e98a4ea5af013c018809a9f3f3cc47cf83cd1fb9283650681c703a62dda506ca0d03962a2a96aca8925a7071c0e98b46951329440e58a0280f315ac2b38553151101de2c786211069000603b800100f143263f390c9237125c64b88020a5a305740418188a59f4834966876b22dd4b360a5905c94d30fd4182846894bf17bc2bb863a94ab297c534841314a90c0e18183f508d14b2e2bd863b0b8217142a28617036d357e3108d5e82cb0594097802094bf101c2068a5ea593101c2068b50a58f4b1c0e381cb13f54b1e55181d313c946762ef919c911b177c44648618bbe2182660c6d519814a160929284a4b3104c92c5271885a49c2904c55d2411369e1198da6925b1dc449652c582c206da91bc22d246d481e335920686e70d441b9521f8b82487a8d4c29523514afe31792be99af187466b4ccf8d0a333a8bdc24b22f547de01a91f6a2e7059c8b941e583aa07928f1c5e70b51477637f91e30fc915262a48547094a4772961d0c30ada23d448e8746a177164485d4527892e149a892c61b0162449247ec4ed11f94aae0d1863125554b060d181b6a57f164c23785f90eee17623f0c7b90fc14af62a58584a577197432f86590ca6331295cd1910fb54ade7968f73052e3f5a95ac5e50bc22782761cec3256a0d2c1aa8e94a56b3eb47f3834f1d413b0e7df8ec3068e3f9a812c5eb0b4d15fe2bf91fe9fff18b49574ed59ffa3dc438f8ffe9cab1c3c2a54d9784ae07c26bec65d0ca6409230cc6190fb122be6be8ed5115e39541168d96a56711b423785f709c94ac63e187d8a53f1e0c94f52af88e2164c956c19d25571f0c30d520d8bda4832954c7bd0c5e4a9e2388593254b065c30d51ff88da11bc04885f709c145862a791609dab35f46d68e7904363b52662d1ff0ffa200c6628660a54717ac2d452a18bf2164c237877b253f057c2ec4cc5939e331411fc62f0b261ef4238823f253306a430d423f8c5e164c3bb846f0bf217640ad815f047d33164b087bd0c5e11c42c9861b038a065c4ba4cc1855e1bd265cccb9198a0d1c66051ff8cc227343ff89e30c5e1ddc3de8ecd139a11c42c9846f0c3606740cb89810386259c2fc85d902be10ea8cac15b0bb134064e284751395335e2ee8636999f169424843d58ed241a21e9c3d50c0e0f4a35ec6b70d7917ce2f9880a9997333c66b8d010542332a66bc29719ad333e68f8ccf053633e2698c00d002a033a671d29919c60a841538d3099c7333c1528ce2a15b00f434090ac9a7307244f84d1599d2359c1508d389a13337467acd090536354266fcd150536359a663c62d0c5647fa65ac69f048219f40f8800d041d32ae06c8705196932660e28aae8fc702ac8ca41d783ae1f8a64bcc99198e337c1148c96993333d464c821d195533d610d823519e945ee08f917aa53b014c04b52778ba216fc0c44c9fa4ee327a94dc28f0cba008266bc29519ad4a666ac8d1f0546335a94bc1d115254a560e18b2ca5270e04221529187024a3e34f820ca51b19f412f803503e149ee129927aa517) (ReplayFast.packedGroup 6 0x1d1e54585f90ffe1de43d686ad0d6e1ad453d856d25861d1c2fe891b16fe2df452d8a0d02ce212c81590370292429a34dc7d70f521eac34d9134a82305740419042a54b215c95847078e0e448a3fbcfe91d4e1fb614e8f1e89ef1ef440391bf145e28fc3f68a6504ee13dc1018a7105de201c18c8eff10061fce4508a8a8fdb201c53887bd0c5e067495883190fda215a3becd210fde34da27cc1d1151513de27b87bd14e213e43be88090fe645a450647f38f7a13dc53884f90efa20243f987f914ca18bc52d843b032e186c2cb85950662293c1f983211a751fce31785c90c36065c506477d8f7a18bc49c87f70b921e0c952843a89ef29c427c84f714c913e63de877d0fe641844048a0c89ef13d45438a3f0e0613e427b83c7052203345388a3f05f628bc18c82771df54c5633b87a88fd7048c8dd85390c72473c38985870fd60282868d0d111cd16b698a85ad20ba14742f4916ea81f1fbc389540d8d3e248a3b0c6710ec1502e33d8490a813140c2588478916f0a4c37a47618b361a3445b8760a63317141c38ea4a4c719543604f958cf64c62752c391042201742ec4e8ba4c6079a51ec1070a4a28f271bce8b1f2a50241aa833b1c6d3a2ea058e8b1d4a0d147424e8b867a0d5c745540b9c0a382419f8e0ea8133e5471783431c8d3e561ac835306823e52a03c015001e025aa02c17f0355500e0c284dd013d500633983590056079a944c029251201ca9ffc0a508b603744188866a7fb19ac0f353fb8432079a002c1ff000a09fa9fcc5f72182008404184e0a7ef244c8d653af96fe233437f8601035e4eba9fac04f239d141e464850681cb057407281b6a1bb0a7486e53f38f7a44943f953f1843608b476c52d5a5aa2cf452381c918494fbe56e89eb03a62b4a9f6c065039a074451852c7a7c643942c64fa394ce3e8c5284d39a58e2a6469c8af2a7d7372425a8fd2a7d3007400980cea7cf1b443eb53e58d0a45ba9f1c5f50be216329f0c4fb0a954f7e1858309146d4f7600b801b01e54e662a99398a5134a240f253db857e1f6c81a87c105214f6640881f30cfa13929ebc27304d64f560298212a69f4d3c17982ff175d4f4e01a9098a7a330645f881f917194f3e05782888a0f11d42834d75832e18c40618289051635d42e590649d9744240cb91ad23863b2a7d8c66903ae3e3623c88b310a93a5e74b8e8b1f2a0d1c7c64e979d2e3a9419a8fb09d2f0ccc19d8e96a54f18c49534f0384ee0fdc1908f02a79b1de46624d45a7623512300c8cd16fe18029e5c1f905d14f262a18547094a03ba9e3c5f90f554b2e02582cb03fd46160cb81baa2ab1ef440487d685171b7414546098c4a187c30450d98ee220048944ed7882e4612765d0d925d9181e3c187f88c0314b429585b522a917fe07492ca81ef03dc314893d128216ec40b8601036103de30385ff01ee06c2708c35306aa0cec7088ed706ce3b2a121c38104854f1625a84788487090c1054e3f80ae016c2ec81830bd6455a71cc0fb274e15bc6384e079c7238fc1aa8e068dbf1b7c14652f5a31e230296bc19d017a03346a1525f8ffa312a8cfc55325e930fe61f925ea2ff17748cf477f8efe45fa6afc5df1abd4b4608992d6a58b17dc968419f833e4b12994c6df265114162ac8504a4271ff490944e9817e13a295dc63325751f863fe87e0a7871dd48a04b938d6a1e9a033c06717254d2e40187fd14e91fb65278a3f145e0bec9a545cf833a1f0c2e485cf0ef21dd430d92af204213dc9e1477d8c5e4abc0ce87c30b921df43c090210fb21fb41f780cd20c94f0e42287daa7830eb47a353bf88860fb29dec14b223536e6126831a97f7104420a8bfa8007000c6dc53bb877e1eb29dcc7790f5d4ede35e8272a76b1ad43d753b3a1464cc43ed53b18b2e165419653af8fce16d48ee4b9b970603645cd53ad8bd641729d5c03b26d14ea62108c38a14b164c8525335a66a23ba9d3c56d0ae229aa9d2cd4f0536341a9d1cfe71e3a0a647b153a182be0ef49ba48e589ea23942a550fb8c5a43ea030c5d300c1241e45989068ae713d42b98b28a73f09dc173539d98ae0c84623539b9a2e486a6e9cdd31d6a086c77650b38b96057485944a3894617629ccc6ff157a24d2816d02d03614c4e30f9312a72f052c0c34f778b863dda9cac56d0ace31aa4c6c68120fd16a60e28aea81674194059828c891317b44c685a9091200829c9c0270cde079a9adc0c526b5333e0208cce840b081403052fb82624bea5fac41117e94e4601f81eca71f03146174c3f883230fa9c6c22124ad4b7e10292dea71700fc987538983862bf29c3c05904214e162a98c7ea20b055c2139104a7071a0433f85a68e8b1c0c3a2492f8aea24ba8aec6f722b94e062108c0aa6ff0714576537d8e060b9a97ed0c125f94dee027802085070b741415379804e079a9bbc51912214dd6220839a97eb10545fa5373a01a13fa9b8c05901dd20ce2a78832a6df0c3417d89e8a6db0674494513fa2ae44fa472c5c70c351d163a288e50a594c862c09320a4ff10ac93f536b8b2a1dfc2ec5369856211da9b3c293229d04463c184350221122e340848aa6cb12742bc92dca6c71c1c5345361a41a11b490b535fa2060b9a41ac4eb10694d6e061935aa6bb1b7c27f48a98aaa40f2435c86b11514d6e40490690f921f6433f862b0dea))))) (q (q (q (ReplayFast.packedGroup 6 0x20044cd854d0aa2157c52489a70bba187452591ff129d292e4d391ad0272056c81b80d1221210145e48a3514961c1452984730b3e23644668b7f0fca1f9c3018a5a933720042fe850502b640dc06881d3134e335c47786010e0a28d44cd905317d1269e8d6814b134e2f2427b45fda35a4fdc2fe4a53828a052405e93f8949b0f0c0c74505a7ee14148d685fd934a2f24a1b8a4c8a0b17f4282880117ce17f42828bf30ff6155c24b91ad0272056c81b80d10e0a30d429687b3119e40fc87f917e8a0b14144d5d1ad13562f24a158a52986b2fcc2fe8557092e46b409c815b206e0344884840510021c1429688cf203a40fc49f917f0fd21d5c3b687710ff64f1c1e08c1697e717f428291ad029630d44008c228bfb14142ab91ad0296056c81b80d1221210145f9921b19ae17f42fd8c35245640745f7893f24592fce28291ad02b640dc0689109080a23bc4668b7f2456180ca1d8bf3245a26ac5e4942c97e7442428288ef119a125c2ab8b7f080a47745f9543b81a223bc46684970aae14b48c6c70317cd14162ab8497235a052c0ad903701a21414a1d8c23231a2f9aa1dd2a9235a2f2428291ad029622840ad903701a2155c24b81d325b228d48c6ccd70e064632282c8030aae178c8d692a91792291c5f3814b1846125c255813927ee22840ad90370c6217e43bb885d0952162c2ec82fd0a0a349c60f8c29819a0c62524c5510abe30a40628a48a8731c0c296543783a63082a1ac1d3146950ce0c48113206d50c643b88d6a85f074c524539f85de4e7aa16c1d314a54fde0ad903701d24fdc45089a9129e074c4d153f782b64fdc81b542b83a6309aa14c19712514fde8b680eb27ed509e03f9142a36f188c49991b70b7520ce46c88cd106550960d1861a96271afc5895423a3421b02857c19d215e4ac2a10c801082e4c4aa0fc31501860c6a713c15b1c4e40daa0ec5f5228129ee30f855114f52e5e0a281490bee244c860916d0106162496e4b1f8bf202dc05f92c900f6439c48981591b952c4e2fa84e6885b14e43894421885a10842118b1e885b2c4c2168b96a78b19a49e2541b83461f2421b83ee800b1a4c36482d70009191e2d1909b1082191c47354198b9a17042ea85c72342099426486c0a82f098c3605415a82a394c1148dd2a82b077411a8dd29b433c9425a8da0a82712d475753c3886e3b329e0cfeb1e3e0b5c77548e58c5a23929ccd3b1200e1d4c30d5379812a410a9b9c2f527950ba617b870305d14d8e95f89cea2db05748b65345967e11d45a25309831209840c5485382b6214c1308188a587165419752a582b606da3a2c0d70e892fd6978806506020c1c50e40b1816203ca5a4cbf5254a2d242048b32a54b101c2078b34a53f18bc94f524f82ba24325fac40b17e946a69b9861aa2e708440be8430a23319cc9bc510597fa2cdc20e8bf6a203057c0ad843aa1670564859502183664c925d7c8a1175d3a0e0ce83e320c91196360877b08c9381e7038e5da02a3f5438c8fd69c0f3f647f0872f1fc92f2e08a81b6951b2a348d591a91ddd2a367388ea10532397234dc5eb0d352a2e7d98ea704323baa543c231044a3942541c6990d9e3312538ce0711d24d12532c3551d05293e19f8e96947f28fc19c834f1d0928fe74783431f1128be2fc83c317a1241e0128667096a166c23d89070d65288e013924f21de40124fcc15b2581255e01c81648b670e9488244f789ee29c227cc93b127a250c4498889115a0f4c517837089ef22845068a8b03a227e4884840509ee2a0c0ad9037149e255c5118a8d100216cc27c884b2056299451f8149028a013c3dc802101d62a1c9848a7b8e0a13b490c922c949f2284545861f149d296e2da852e949f13dc5414a2f858211a2405c1970c56202c40485bd0b8617149f99036944717cc54587770c5e28340cb815b0d5240dc8b98a6514b6293c19084f7100e4fcc4018d44885f0f0c217427ba056212c1e0815f0bf21ddc3de8807223220ec82b87630ece241434c8661073a094c13d47f38c0223ba27cc5b309f227e450685db886644222d9ca5b151613dc541877110021fcc2ed85b30b5e17942f1939913f229ec5438a2314ca448c49e88892036293a511c62d12ae1f0c0968a23007205149d8900721664f0a511c7c3033a0fc427b80ab144640d485682b50daa033c37a808d0cee4392511c7df12ae1f0c0ce83f101560fb42218d3d235a1e5ca0889128fe713dc54185670ee2200430f863711de2dfc76b8a3e8f0f1f0c0ce92a489ef29c427b89f903a21fca3a3c5f9031e372c0408bca8a6b10343ff83a326c6448a27bc0cd063203343a38a4f09ee2a3453887ff145e0c141fc9021144622842fc8f471eca347468f83a30f0e1e4c3e98a5b1eba3d7c0af87190e5e17647b08f5b0a6a463c2c54a23945e29c41fc830514460c749e050218f2e0f0c8804747819a28bc538830509ee2a343ff874707420f041e18a4f14b6288c18e83f903be104c2348e71114e47d45bf9035224629923a3c5f909ee2a3453887ff019a28bc3a390350fb629943d987c10f7e10341fa90210f5a1db43bd862914b6250c4568a690746293a810ca2f14e20c144ab86bd14460c747a383ad149d1d1e45085f9019a28bc538830509ee2a344ab86e30dde1a6c3e78747204216544508a71141a18c4853c19710ad) (ReplayFast.packedGroup 6 0x184c97641778ab205dc46087fb0f7a217427983c100ca17cc9719275062a0c244018bb7177a2ebc0fc8e4f1c223b3a440c65f198921fe3b38763198920fe1c0927489e7228427987fb02ee156445087bd0faa01941e281c3225d1f560e880648f7700cc0a747a7808212322acc7fb1426019440185588f03127c096876f82fe4134272417b830605ec2ec4709841a49d43c089388d9b101c6ec417791a605da2fdc77102ae10441f987b90642438a0bbc1771d9a01941e184f303a2156603285278ffe2f920bbc3c302ee2284279c06510062b120bbc3bf0ff605dc3ef843d08861f0c0d1835da0d24ac43f1876307e20d6e803812c82ef0e8452583bf078622840bb4279a7320fc20bbca5b00ca101410a87fb10062ef45f28a5302aa217437b870917c205dc3ab8769179e2f8c0e18b2d086e2f141f9832106ba21fc44190db1122233446f901b06e20f4c2d085b505aa17ec297417780ca1c245f0885d0dee1ddc3de862f14a62ef42028a4908762f140bb88d10faa065c36787110d321e9c2de85f50c362f6427585590a4d05de19083f302aa264c4ca8881107e22241ae901b06b616c43b787730ce605dc91a88470faa192c37187bb09e609e41e988950d991c2642e870b132e1c2442287770f7a0194524843b27da03a43ea8197206e17142e5921d21f61bd2524d3c314912af655e855722552af65ec855117a5296e03288a103a22eda525c0650786292a529c139027a446c5f14a4d83a22b1a525cbaf03a22ad2524d2951589291616a804b1082036c418885894874f2407a4a2f8a3240a250bc61b0f7a413a4d5c67b22dd26a62ec83892685269e1e3833086270454189499b914a1aca4a7c90b0d65246e25a80290dca3ec2346c02d0d1905f6028817d012d23ee26785fd0131238612690be91af048c18c4875917620ac03a4871807a123c846907e90df00d46cb486d806e2efa419c5d30f4d1d7e35991bd00e91d3637a87c1201904ae2cd802d02561d341a2875e811f023c1b648219af6450a1ecc3f507b11eae6eb84b51fe917f6973848c8b6f17d43bd83bf17a111ee33a847b0ab72f340f2452d80620262295c8331abd14160e6842f85f22b721ccc83d0bb10db62fc8a4c85f3228417282f918490c0e24b855b0a590be645082e50732453460c86a9235a428418187fb13522f24528815b206e2fc417c814b18664fdc31885f90eee217486a836d145e0c6c9e88ced0142389a1b6cc3114a215842c7862501a230ac2c584a9092e177c2ec842f19e635041b688d087330c0c45082e506ef1ffc61b430385ca22848d689a9179229449fb8c310ac20b944508505185617dc8d689a9179229440ad903717e2052c61993f7186204e488484050bfa12542d785b5104230dc354914d183630643d5839906ee17ec3108c2f0a56229c18180cd176d14ae06888cd0e0614aa1ccc15b11420b942828c2b206e442420293f7235a04e40a58c3313522f245288bf105f217dc2fe84950b5e16d44108c37229a30643d586a9183616dc61880d111b2238443690db115a0dd423483cd26f90dde0ad88a105ca14146159037221210149fb91ad0272052c61989a9179217dc2fe84950b5e16d44108c37229a30643d585b70b3e168423987570732436c1bb93d10d7e21c21ccc15b11420b942828c2b206e442420293f7235a04e40a58c3313522f245288bf105f217dc2fe84950b5e16d44108c370f7a30c448d8703073120865288bf11862034438286010fce236448d893f203a14ac2fd859f08e6460c35693f509c91eae1d083a9208602545c645fd85ca22848d689a9179229440ad903717e20be49fb8c3101a2442420285fd0f5614b446b887705ce0b9445089a9235a47ec5db850518562f240a580bb019a2e5a3d5c8a105ca4fdc618870317e1141617288a1235a26a45e48a5102b640dc5f893f7186203448848405092e156c2fe85048e8f1c1483345fd8d52217c61b8c190e0a1dc455e852c8a0b22849fb82e5186246b44d48bc914a2156c24b815b206e2fc40689109080a306c217901d127e141461b87050f721f92282c2e5114246b40a58c330272056c81b80d127ee30c44d48497179229442ad842f119e40fc6af8c2f11ae21dc5f89109080a453460c870326e62e341e18746885f50e45f842e5a35a141421782e5183a2f24a1742e5885e46b41728be7179250d2172c42f05c90db61b6836b0b7510be954886e85cb46b40a588a117920b9496c8c2285cb17f42ae886f229a46b45e4882114861aa4522899b0f5604e40ad903701a244242028cd711e240fc8bf87570eee0b942178a1685cb23ec45688ef21b621b417981f9075211a417283cd06e121c62fb8870904321bc8a6815b2212101481b80d10f5617f42af8cd703a6305c8d6813911e240fc8bf87570eee20842178b88904323bc436882090e34c8c713486f929e26aa410c1f905d11eae8d6814b0f56200c61147ab8f56200c4cd47ab83a61eac8c685fc8f571eac0e98be68f57074c2fe87fb129e14148d6813902b640dc0689109080a309c60e914d182e17dc2af8777145e2e240fc937310de21d4438903f104222248bf852d0eae16dc2da87ab07420dda4a7c5fd235a052c0ad903701a2253c4d3855f18462f9c38287fd0fe71fcc66b49a7929e266e52391ad13462f224a7c5fd0a0a)) (q (ReplayFast.packedGroup 6 0x197c32986330cba19646628551131d044632e86590f6625dc03b897312ea0444386862f12b5044632f86530c66197432c8cc50aa204444c186ff0afe335c47788cd126616d4a10896c92b74a840e8895a92a308e41198d80929317d4272455f818a25442af894912a5157e727855e92a3157c23885930392073c0e989512556256a4a8c55f018a007400c898712e9157e062807712a2157c0e7895e8abf01dc4a8855f039225ca4c7c77112ea15fc20986ff266a335a4b1c7c90c5e258a4c3c0f313f125ee78d8efb054239a24b7cf151dea0a8473149498396074c4a449659e3e3d9414c8fe887b310241ec4557839e27320a8c5dd208101de0a888a100ee27320a8c55702a211b4009801f2446053c4b281c9235a256a4b2c1cf0aaf155c03b89cf0e8f479c42e455782a2228403b87b30f7227344b089530bca25bc4ba8557135a1dc420f89cd0f66197432f86590ca603144e2861f12c9155e4e687b90cba197c32c865302ce38442fa89c3092e155c8099037080a03444cf8cc50e8d25be0a8807712c222840e289cc92cb33148e6455f82b6157a43bce9710ee299451f48779d2e0d2c51f455f803a00644e8415190ee054445080770f6611b432e865f0cb2194c4e689530abe25944ba815b26c61ee43b8841f241a272c2ee861d198a44a24b2c1c9139921de0a885f9114201dc4e68953135a38440e4897482a3228403b81510f6515fe236922312f50546236865d0cbe196432989cd2446272c2c785dd0c3a21dc4e191ff012215fc2a692b3138a1afc2768cc5130e1f8466b9363139e23bc479815102be3b343de880721b623348db89ad080a268c2da8bc290ef273432e865f0cb2194c662855708da488c4e5861d243623c446480c5138a340481e40779142263c4b7896510ee1ecc4b389b100ee278c23785930bf24a7c3f2c3c70c4b10ec766407789da0654312846d0cba197c32c86530f7248344f08077127633143f249b192ca27644b2898f12de071c0628958931f259443b898f1142259a4d7c3a9061211a24c7c631254226944bcc3c711a525be4b288a1130125963d9896512f2072c236922312f60f1c40185f90026197c2c9801f08de007400c855d19ae23bc5bf87e513064a7c403833112e225bc1f990088fcb10343f2497992ca21dc0e5895a92cb4aa44b2496983a613da4b2c98f10ee1ecc236922312f225a44b2840d135e335c4778b7f0fc926be2ae87b292f318c41e38978931f4aa44c749a582b64afa4c7c8010c6221dc1e3896912f34a84469c43d221121de32f865310ee197432c88d3198921de0e18877114225e243bc9a5081a1ee43d988a110ee250c91681d1134121de23692230f66228495a89a5081a18944568877039a07444ac89af0186163c4cb89b713a6125c4c789b102ce40dc4d080d10e0a4e7a4dbc5f51c2226c41d58a68931f05544c79122934b269445081d113c51f963dc86ff0fc926be236922313c126960e192a903a21d744c0497983a226023d9c7b313b6277a4b1c19d21491ece3d98963139225e47c487b312c6272472789b7081a27744d78bcf134927764ee81670ef6389a727c7c31c9d27763d98963139207444ee4f899392276c3ff89de93b71ecc4b189c9255225e60e1897892ab067421f47b38f6622844ee47b388da48344ed861d0bba27244aa8f8913be3fd44bc863122124a9c95084050f6643644d74ff5839627227c4c9c92552072c4bc4e4f8c62068c8524e278c5617c497449d584be4f4a4e8c0f3206d25562b3856d0ae227544e8857f12a938463bd863102ce4ba26ecc6110c161762164c6d50591375e60a840918d1365e6408703181519e633c84649a870d3c88c4bf38cce12d43464bd38a3217f25e1c321074a0dd25e0c2b909592eee6d48bb3820635ca5d5c15b260d2afe6c282211ca129366a190ed051918a6134918b04e50596450816517ca26640328dcd149905960328629081a105c0b28baa8c5303146cb8dd7178605940bb843d230a03440748bc10c522ecc55f8bcf17752f0e0b28167206e4c1c0688bf30c5318a45e94bc1978218a45e14dd782ca442421e863110964a845e44d9782ca22844cb8bc5176e365c6e68ac49b2f0fcc0bb83af175e4d4489b91149b2b157437f87f299e7107c5e7c771179e448a676c429262530d61728ab6986711c48a14bf383a22afa314c1770aa22fcc466901d11de24fc8f685b1262618a43dc8baa97e713b42a8861f02ee46e429487050b5e16d48e58baa97a7074456041659af6065c31887c3255e04b401c914302ca165c0988e8307e12f463b487d6979f222c5cbc155064236525c4c09506d92b1e0ad843d0371296e81a843c949343bc91a48d1838e0192293c6cf26b245e20bbc8d31492149c468817714b601944008999163d296e29388d100ca20040e98a3294a7136c2c64a4b82ba063a524ca490a4f01944688526949301944688801149923464688064932702448799411030e05648f748d190061ef43fd899307ba2ef403288d1178a05dc5db83f307460c847c4880f0fad264e5968993158a070c032499580524f124c9c9971d9a234413d843a91bf2b1494a806491a3234456281770ff64ac4834867f0eee21743b18a830b71234603293c3252922565438d9291071ddc82c91270fe915667678de905aa3bba279c5970b22) (ReplayFast.packedGroup 6 0x5c60ee817119d629a467f832519ee115c150822b07fa1a7c1b0884d1092223c43d86f9061e0da465782d11a1e0ed415f88c112ea326c0ba83ba876b16542c98677210d0da634f8cff19ee115c1b4892306be094c1da817519351be667b86f9195e04245328c9a8df303ec07f81071936341c018805304a634b21b0c32519ee08ac67f82a114d207840f183610cde34321fec32519ee342c1fe864b8e6234321fec32519ee08ac5348cff0542342c33581e3109221ec22b817119d60ff464d8a65195e040c18787250e760b3c6878d131a061a945e143618b2200bc1b043fd9a160c9467b8cff05420e840ee859100c609cc65384b506c342b4682432599fe11640b88ceb064a343c35283a10b2a164c2e485bd06c21b3c33086770cfe1eb21b0c17119d60c94687895b193608c40138cff14d2293c0f0884d111e22741b0864a876f03f4039436187fa0f1c2ca8597076e269c1af892b06c1192e30887d886631b3c388432582e233ac32583250566342c19887231a0d0c9632583250dee33fc0b88ceb0c1e171c657854b0df6342c34f81f7193608c437c46fb8b8e183c37b854b195e192c1928cff04661be622c8b9a8c9729a40b88ceb042a092c1268c9b1a16009c9fe884f0e461c644148d071a1a192c657804702ea2f3a192c17119d6171c30786f7064a152c1598d0b0e3234342e3860f0a96150c325c11d0c530aec18c4331823a0c6a192c62906621be464d82310c961be464d823106621bdc0b88ceb0c220c94685928f22d22c3c3818b18864b1be464d8231004e18a467f8a6903aa19ac9fe8325108d1be631483310dee33fc0b88ceb0c2207dc935869f1a1608cc325916908b22c52325cba70e062e1a198c17119d60934685821514d2092c64d802727fa211c335862919fe0754192c4590d1e1bdc30885950b2e17246cb87f90df630144ce8b370df2192c21c941b17ee0cc41928bfc8df71bdc2e486110ff216542cb86fb0e06271c5af864b0872506c622833118aa0c961928cfa9a0312dc68346298dee33fc0b88ceb0742183c2e385cb0b7a18a42a58543023a0c6c22c824b1936063c0ba8701159518a638086ff19fe1164602439b814e4dc21b0cd03088e0e842e485cb19f60e6c1e4836118710eee64d802719ee08ac53483bb1a1a4e4c151884f0c5220a4022806e8777009c5348591215a341433a81e7109a223c1dd462984560e840ee81e1109a223c1da835f0c5132ae25584b5096e34149bb8d06994f009c534822b03c2213c414817119d61c9461a8d0f247632ba61ac04701fe01ca5e7c0fd00dd2eae0e881cb186a2c8a0b8c17114d30d1c67f455f8596157a0b8c17106c633ec2ca835f14d105c667f8bab109a223c10c85910b2e11640b883b5197605ac8c94bc38d9e329a0b8c45902e12eae10c85911756164433a866f1a0a42b46864baba7f6078c0178d05215a29c65278cfe94d3165c1964a658062164c2cb80a726f5293e153829b1a1928fe2de9316947b112403749f98c9a193c38749e39ad212d46b549e18b22186a4efc019003a03ba4eec9dd0ad6159c53e49dd94ee15c4645453d8c5a171c29e861a93a7183c2a1437394e2274c1b98e09069e391a43bc877147e3a5a4edc017003603ba43bca4f10ed274e5388373068e0d2c70749d180ea15bc03743e38ef61ddc22143e187c60f824adc24b12b5273e3c987da93430c3417d8a40933f0efc195496d978e21724aec8090c7d253645089a1129a267c03b81d1039625745d5896c939b12d46ea494d934225340e9899e9397272c4cf82fd12a5272e17d830d1299269e1db83fd06be269a3b0c0a7022e14e402c80f2805b00b43b049c98bae4c624e2c2dd27fd270e5a49104937b0b4451e495f80523ec2338c02f12bd04ae338812a8bf70e8c2fd447b805e11ea4ddc66d281126e633790dc936f1ffc76b41518c3e054223ec67508f921f614c887c936b08c46a149b382264cda4d8c26728051a36338868c935b0944948498182d226024d2ce5500ed268e15b84ac931f0af48fa40b5816a4d7236fc0b50dbd243e306890e8e2b1b6c38a498781ae4bda4c1c621230d260604292de92ef106493f447d805e11f2222c4450426017483d49758d3e25ce12981f692e31de434f85b88eff1f2c3bf496382e601d24afc675238207924adc05324a524d601e90ad0a3a47645df49338cde401243ec2c5014a49e23f9c7ef08591ece3d987f31cee088c75a47f3843a085c7b847b39dda3b4c1178e528e8f18c430d85cb0371197e8f889fb0ad62c1231bc66f2469170e2fb808d0311157e10b8103061e21f48418815200a190c965417182e20ed22a8c5c31271044638284170fcd03e683085d7130901de450811100ee26ec07c896313c503e63ef81110aa2260403b89bb0f66197400e865900324abc4d080f90e2e32aa2a8c0770222228472789ba822304442a88e4f00ee26f44d989a503a2257a2a8c55f0222197c31b87b300ee4aec2a8861f09da11b437f92190b621f9c202922313721fcc06891848c6f393c08845b18aa2187c2d885b50c6e345c49a465f80ee393c4da41118abe044432f81cb1389197e2af87470cba19643d98551022218cc236865f0ca633140e281cb12c2273c90693af139615fe4778cd68223007c0098019003a04444b889770f6615fc3a389828aff))) (q (q (ReplayFast.packedGroup 6 0x34341b0c9d506271cc468542018786053a0dccd0b00c600ac66485c70b7a204468284e5096a2e2a0b8c0b919ee115c1998c16817300ac66482b7017103d60158cc9067a0cfc65d938b1a2102e60158cc901ea076c05c8c9b0056332407a90a31976009410a824104aa09646758cfd1a16012434881711a0a12d44b188230b4608041af8363213e33ea0b8c02b2096332207ac02b199217242de8d1101ea05c412a82590f5905c60159391199103d60158cc901ea33f412a8171213a342a0b8ccbb0056332407a8cfd04aa4214682859b0172172c2de81890b8e16f405c86ad09ca326c68284b50b2205bc57d40f58172326c65d8025005633242c885cb0b7a0e840b9818d01ea0854120825919d6342c02486910cce241c682892509561d7a07ac0b9193605cc0158cc90b224214682859b1562089411e8ceb196a342a05cc02b199247dc01582b7199100ae2c8859702e233f407a802b0df232ea015c1b91a1603d4189817119fa184c2c985970b9600ac1b08caf036e122c67b822f0206227442385a306d233ac1278053017227fc0d787251a0620fc687448b81ea047c0b88cfd01ea0ed6130831a86d31a44965436194ca03d2192c037131906e607a8313052605c467e859104ce4884682802f0cea06e41928cbb0f3634442cd835903d2213c45c881b0d1a12ac04f816b02850c9607a859102e21bec67e42118c2606aa0dcc0c3062503d61088d0719360c946578101008e009c1b084ab01ea4a2c44e40f581ea16f42e3821106c2138433d8313037233dc30783250a8a05c467e8263193618442ca85910b92086c1b48ceb0d3e26b4936820f0fea0034389907f0dda1b821b0c313037233dc1088d0719360c946578101008e171c307854502e233f407a82930c2217243d083611a0a12c4944821b19d626b447087f50cee1c4c3fc436182e233f407a81b919ee1e6c6888673064a32bc64d80270b2219eca0588e1282e010467586991976086c68783591d150c960dc8cf7022a03d40dc8cf702e2077467e421181ea06e467b817119fa098c18d81b9024633da0eec263063503d664d8d0b06c2342c0dc8cf70626077468380f51a1e1c643dd41dd837233dc3a3831281eb342c1088c9b01ea03f465740f59a16084407d8c9b046a03d40ee91ba8423326c0138235113a213c41481b919ee05c467e82111a1e0c940398047009232bc675824924750c961b08c9a842305c467e8c9b004e06e467b8235113a213c41482111a0e0c9424587191a190c961088d0700e6011c0248caf19d60474124831a842312dc0398047009232bc675824924761c8c68741b98372341c108872b1a1d08460dc8d0704221cf468542118d320ed464d81b91a0e009c116889d109e22e418985910b8e16f468689bb1a0a19ec01e8491019a4b720dccc9b03720d841928d0b02e233f42bb8d0d0e6a08422bbc88f1a150c9664d81b906c2342c255895f1a1d06e664d822d004e22744278829186a32bc07a817119fa045c0dc8d0b03ba46ec687872904231e8468941dd86260a4c4d341b9845a009c44e884f105230d465788470b461c94687876119d601240eb82fd00e503d664d802703ba03d467b822d113a213c41483250372342c1b08c35042232bc13687610e4a343a108cc9b01ea33dc1928027045a22744278829186a32bc10881170212287a108c0f519ee326c0dc8d0b0b22171c2de84e5215a192a0dcccf7064a25d44ce8d0f138e15dc2c18027045a227442385a3133a343c4958ceb02e233f4128869f109e20a461a8caf00b208441c086130b96029c0dc80f0938f257c67b499d845a009c44e884f105230d4657817119fa26746758049021201ca4d3c5010a3219c4682499d84a248ea4bac4ab19ee257c6878699076a0c4c0ee82be92bf009c116889d108e168c0b88cfd125633ac128869f201e1c7c686492b859a4e32192c5bd1a0e190439e83251a151fe6687871d1a1903d664d831302e233f43fc821504c60c441248d0b19d6012407a8d070e8f1cbc3dd40f59256009c44e884f10520c4c15d8d0d06c2184c308860f00e61c6407e8d0f195e14e4a07874701e924ae1898d130e5a1eea245c591095612d4682851709151fe63fc831a913b0c4c149817119fa4014339866b1a221e6c685488f8d320ed23ddc2bb1a190da664d817119fa08d43d08d0a86270c4c1b487bb0ff316f4091863a8f770c641b443618b2232aa189c17119fa0da4447824919d6098c68587bb19360d843398027062622740f3884f105201243fc8318913b0d5467f488f8f76326c013831306c219cc3ab83690c22164467f87db06aa42b40f3831d1a0a213c07d8123022a20a46838caf096249923fcc0fb0246340403947bb86d205c467e82610777047c18e431386260c941dd4313842a342c11a8c9b06c205c467e87bb19760d641b486130b960c4a3ddc5910df7165c37cc17f0f750c4e189811f036e4b521fec4b512bd0eee1b087570c221f5a1b0c8a106d20eec0b88cfd1a221e6c68585910f2e344c0bb90ad07fa0d84130831c86c3341468585c70b7a326c27284b506c230ac4018c1c86c333fc309861107f20fdc1b083ef18a10ff609187391a0d0eee5388d1102e233f40bb87971a250da667b8cff05421174032436182e233f42cb833b06aa33ec688837921e90c960b887a119f9) (ReplayFast.packedGroup 6 0x16347ee4efb950a162464885611fb93be6542858d191615bc7ee45879fe2161c7ee4ef5881a281a76bd32921713a5e7d98ea7151608c44ad8dc89d2737fc8dd8fea961f11045878fc88fdb0a4c9588fe9157a1fb273fc293206a1f6c1478a8c9ccf1a042888e669caf088472b46ff8dfe304a73dcea1066a3e4a734cc1f08ea3072733d0b10de9222e1698eee8b671dc4496888b0b65301638086ff18091e16211842918791556382855501ae4322248c7850921396617d8c108c031bfc3004e55882e103459a49b785f626dc380935e80d301a40358aac97a700f45e94a238436288a2a4c5430a91047608e91ba9393172c4e445519012154244ec02711391fe63ba87f8937700a44dd424380b2090a517c03d145d1e0608e90f88edf17dc3c045078c42141a3a6c0bb0e9913e620d84f88d371da434d46278c5e4fca07bc62701ed060e0c1876e932711b44c94e158ba242ca541c62d2041243e33b8a82830306044874dd79c2a375a522c0a51489394e03194149c9f1f3485743038e0a0c0a723c62d0f0a128a29bc5370bb1389e9cd8e1f89da387a5b8c46f08e22dc2711c3af18312d465998b511675387e2a791169bb74f746ed4d0f8e0a343a2d8c7050b625082683d2110d1930b62ae8c2c873f151403b4209850e0a1433080210f0a0822140c281073d2cce20b8b329723341c5c883ad1831340e0ad8631034233ec68180209c2f184c0df4e15882e10346004e1181621762707c4170ffe0bec49683a3226d2d4620a840f16a12cce209927116653756351904e9b7b4d145a04d039a06493a6dac7510bb126be38389ae9ad719ec3604d69840e09aa301c6b123390f5e30183d690c3125c2a788609a871a042714d3992721bac86b4d179bd2418c7774d13886e36d2688d165086e175c8a54d0f81ae4dca686cc9b057d342e56e83a315c525664ac81d1128d33fe32b8cfe8f8b1f1441d4d0787520e8c5c64d05861a0c245124d038c2606da680c0d7245133fe32d871099fb103c6904cfb834203b4010430381ae0c0a0ebc5a303ad1d1624b874499ef085c74e46e189f61b82048c5f701224d92676c77119d933ae9808588999318543eb47e9832a1ee421287e8996b1a643d74caf8e463d723a2c2fd0e89324e1e0877b278d31de33e86870f592dc62a580769607233491446018aba18024ebcc77195e2dc44508c9313ae074465a8b0299770aec18b4cb583a6373427b4caf9142072c649427b900e444c13d453d816a0f82058c05b0b8e186c29e80b08ab7156c23e4cab8c620cb419493b10ea6509244bc035112d329e89e8d84993700ec84c4c179b923a9c11a8fe2971f21143ee4aab971e0ebc1d18aaa971f2e3c1d38aae97ef388c7a983451e752e1e5cd8f63052a3c725c0ce0306ae39fa4b7c96f170e0a6c5c04b87970e3a725edc0bf012217dc6de936125fd2f5601d909520e61f725e7c29b1de52f0e6d4829b1b352e9e71282951c312e6e14d82a106a6384a5c5cf1b05a2379a5c3c96f052e39da5c0cf15052a3d6a249d30b09264d4c7b2449389260a5c740454388de11c42a18076951b2a345c08b87052e0a947334b879cf60a7c72c4b81951a46ac1538ef896bf097484e4b4987b60a3c3ec48338b8220ca58cc7650cc12af616f828b0fb11d963df87650fad158e55e8be117b6158c5ea4b0f961e4c3459c842316f12c461658ec895532aa45c681c516212c3e9868b568a13159423a850895f72bec70b8f0f068a3c0257dcafb1c3e0cdc7834afb86a20ce470a47b18d9e1ec2558c2472139260e27689828aa3154488e4a71886207da46ac0eb11a929a632b90cc949f0fa487883ee944315c42b38a20884310845c047f18c2a1fc42a549c7938e08c411b8e78938f3d341168e928fd3150c2a286f701a240b43f449c38f7a201c3ec499d82b6062245ac8b50dcd25d669c8975133a269e0e781c116c5267669c81cd12e9109e5a489c3133a106c2138b52933b4ea45a5498d875a0bcc23449759a7225d40e881c3141d25d653981c51411046e02785390236258e05780f292bf14e42c3490780de112492b489d8cd608d4802488f8c9a4a1a40dc62f0c5a1c4a3fcc7630ea91fd608a91ce8f7717ac2ec475f8bb21d1e02b90bc8df721143eb46ed9fba11647de468d857e2a340bb464b8d2243422bbc37320fa21da1b4c3691b251246103839e81cb056c0729152830f005c008818b267a061a245c01101351116218844486d30da4772403f807e426222bc2d505ba3ba21b4c2351ca10d8e2cb92c286c33ffc03b4313899e442a100c22306d105ce352821281eb0b1c92440b992560b3411090c4805733fc30986110b2a165c07a83ef07e20cb41bc80b919ee00ac664919b1a1a0d840158cc9007602e467b8cfd08ae16442cb8c9b02e2053c65d817306922b4a0b8c5cb0b7a063a07ac5950b2e0cbc07a802b199217242e5803b02e20e742488247213105c60158cc92336343401d80b9062633da07ac5950b2e0cbc67d8cff005633242c8803b02e20ccc19e80f519fa080465d41718b2a165c1978cfb005633248cd8d0d007602e467b817119fa0c4e18981b984ba42620b8c48b193600ac664803b017233dc11b8171213206e20b8ccff00563324248824719d60d8c0b84491817233dc0158cc923360c4c686448b817233dc0158cc92336)) (q (ReplayFast.packedGroup 6 0x3f746ff804716a12d7e15b803b019e029c6ff80470b1a3f740808b50898b047401d8dc903763d942628215047642647f144c5898a0a4c5af89649cb30a4c8654b5fa5622af25a8c74b16a23f4c0149231137513167b28fe9098a19ee3988fe289af3fa47f187311ec913167f4867b1eca00ec6e48633145e3f4c0148b5f0b1a12ac2628dff186a208c84d887d1cb113163198dc90b1a135c26284ab145e3f4c014803b23763fac77c8eeb048e4f6277cc049125621644148075039e01ca5afc0c316be3d540324e59a6d23c7a08ecdc91fd206ec753811d1eca39641db8027054608b431b884f105212ac61a8dff0c66045c8dd871f1fd539666e481bb023a06ec7538f65045a3fa415186370cf6211c84d86331cb23c7c43e8dff022e163272ccf651cb2030c38f8e8d8c8a3faa72ccb33037519ee7b28fe9076f1cdc7ee411d9fd23a9c1db811c8cf31c647f143b7853a3c7c05582931ac6359c1f5411d9d4e372401386330cf23f7409189c90c6e19ec4278a2f10523f8c72c84ab0e323fac08e8dff008e0eda72ccfdd166718cc2c649c99d4e37246b18d67042a305c10d82311dd63ecc2c4858d0d3e1e944e4849d0f22176233dcfd31fba048c3198dc90b1a12ac33d8fe31cb24a240238b329cb33f7431980fd166737fc08e889b8e323faa33dc1e5109e20a4013867b2512011c0248b328cf719ec77582b301fa37fa33dc049039e01d233ccea71b92359c2a686791fa600f433d8215182e086c11889ab09a213047758fb325ba1a7c4e48791217519ee2a68dc9004e18dc42788290ae2226c33d8e238e5e3f8a44dc03d1b9245bc83f84ab0bd201cc0228047009237fc77582b311361fd233ccea70cde37240138d631ace12c428189bb0ce222e410a8c17043608c44278eeb1f6607a434f89c9251e083c1bd805f0cf23a326dcc293209521be34182b910dd344e08e895b1bfe3bac688c21d1a17191c42381e4992b0abc8b182de98d31c947f54c3385264252609c4af08f129de2b38a76824b04942c64a778ada29da5fdc68122dd2d4625b84b11fc626ac7e94b398dea1b542494b339bfe0acc7754b0f9b923a9c60b821b0cee23847754a3b8f223a92496c265099e3f8c429c72f1fb91fc67f5872b1fb91a5e17993de8cbb02ac1f541bb942606ea222c25704b211122f3cb3317f62d4216ccc49181207e45cf41bb85b206ec42f81bb0bce0b6406187f10d2e056c5c4865c8d2f179c14987f110a626847b28697042a098412a8263049237247538fe31dd62274335869110a2229435984ab096e3c02429ca731892302442982fd1fba28ec6438701125a24fc48e87430dc64ac251dcd13237634423f8c31b0dba3d9234bcfb31a160eac711404d8d2e01340ff42d983761fc416c49db98f2320c23a8c708fe3030c2f342d985b206ea36ec6dd061a0c2c5cf46dd9a0a29ca16cc2d91eca268453982fd18110b6618d89751df6179c0ce89290dba0b646ff92f313b6197424e85f7231e02543f892dd149e3f248dd82851fd64dc41708eea8fe30b646ff89df12ea0c6c77d84430f920f8c1e1883b278e41d4385884485b30c6c4ba85e705b23f243f883e3078616e47d98265205629cc52e83a325a91fc608280fd1fba372404a858c8dbb2ce452081c718110b660d78b3905b20ab478f465d8b1a31a47ee45e79ac6359c8b145878526033a298c031263d0c76149831c888b4fac7f141bb961e358c0cb81bb223a18fc88785c50bce17bc0d59013036e244401c80a7022e3f4c8b3858712be033c6e48a831fd614c478f865d088a3d9232ec109058e28ec27b8475147114c636e90e8888b0a4c18d82b7057608547538fe90c6e1c644238fe30b46426c6dc8f0683772c3c0dd84451df63f7403b85310f0a197408a8f6505f639642a98c128cbb40dc8ac85d50cb91e169048c8d0aca324232ec0c3023e2c4c18a4531a70a31e2222c1bb1df62c3c03b88c483772c3c2228d7b260e03a42ea816118661514587844501d2065c0dd930702ce1e142eb85d51ac6359c3f88530888b19747ee8c69088a214c4d08f650b6e0c6a634cc691df11116222878498d315944ee4c4f8aca2a12429cc790ad629ca32ec445032e1e140b3865d10a527669f1914090a706dc42991bb1fd61c046438b0b039a2a3a32ec4450f0a059c2c68d632212424c8b685f701d646ec8c791411c8e0c6c49183850cba3d546044785887a3f246eb8c4f0f0a3022222c44513b23f7432f914918d23f742b5856514e629744ee89a1075612747b28fb30636098458949d98eee16346b193e3228227648c291bb20b127660da89d898d331e40e68a8493b3163424e81971ac6359c0db87f10bae14c2429cc091482073456844459ac6359c884815b212645b421c81a110a617e43bb844522821764254858d0cba3f742b58a4090a731e44ec8e591df2244c7b285f710a60c6a32eceeb1fd6424c9e082cd21d23d9432e831b1226214a37fcc690e021bfa634cc950e063052627cc69189e106c60a4efb8b123f7403c8efa9e9b298c0368a1a9e1f11d45424b0f9e1e22847a68b0e9f1304f42f091a29e9b25d43de885d13861f5c367876720453c7600482909e1f443c7874135826a186a787cb0f0bf2217476687770f7a358c6b387d90fae48743b1917922024afc2ec86a3203d3c1e0028eea9e03) (q (ReplayFast.packedGroup 6 0x46e6b18d67055a197207ac71d1fb901d6753866f1fd6013403880751e3e03d477593c10092086c3498a4903fd03d628082b31bfe116c434881d137101d6337804d1ac6359c15680751dd6086c91a88c1108e098c2d18fb3248a0d946ff8fc90dbe0f849e74075815601341568071049a2304144928f04623ecc1c0837b25ad013608d8fdd009a1fc47f1404d81ea046c7ee8f6503b23a9c02681250d9e046c038869900ea0a4c24990790a2a0f6c3e187110fae1514237884480eb01c403a804d024a06ec78f8f6503f63bac10b85011ac6359c28e80311fa6079433888470956191c6ff81130952459c164c5f90f6226cc3bb919483f71a644b941bb8fc60132092c44902370474026c4d7009a03d64ea8074809b3fa47b283b71fd23d9403a80710a0214647e9867b1d4e00bc7f48f6505461ab40518eeb042e24cc338855b108e177c2d1871f1fd6013407a8f1e809b15340318d611aca02ac08d8dff0596012c965804d03f61a5425d88bf11c60dbc1b58fc9113e3e5a051c05304a629da03ac0752336028a08ec51b00e101d67f480a31eca01d4865867a81eb1b1c3368851103a1b9a051cdc900e2028c7b28ea7045a009c280851b0a3a3f747e98675096219c423c8293092622ec4158c35059237fa051cf651fd20edc03885011eca3fa4753866f05463724013822d12661c7c7f5884f1172211c84d85191fa611e42558075014637fc43e86451e3d028e7538f650546045c83c85390ec23c7c2c58eeb0c660b045d74075819a01c60dd811d00e2028c03a886f1d4d01d66b38d6301460aec0388031023e033c07a8fe3015a029c0cd80751fba0494262888f2242285a092c5471fb903d633b874c80eb028c15d80710062047c06780a71bfe02b498e8f1f0c66358c6b38b51125a01d409285891fc6198c255930112b63bac34888411336216a051d19b00e203d406180a31fba3d94224905503b111267ee85031ec903d603880a31fba3d9401880f508ee033c24980a71bfe041c2b38a2c81eb01c40518fdd1d4e3d9407a81d98e7a3f8a07ac2930062358c6b384c5099213740ec821504563ecc3c880f483b31314255920f11363f4a07ac17d0bb1028e7538f6500621b8c319854d0242294c7f1822f089211dc0678f1f0926028c05380f51bfe3fac16291790b1a364425581d8889318cc0908a531fc608bc2a686e305260ad478f80f51fd646ec2c68dff0956133c16280a503b33f4c0ec847b0ce2211c30e8cd7213623c413f88c90d96142a07aca530e4a3f8a038d19b00e101d615d81230e9a033a038c0f505763724753802700ea3f740388fe3182e12dc335844901f604546ff804700e6209445990171fa61a048bc85478e463faa224c07100ea3f7407a82bb1ac6359c9f484c509c600f43408935229e127c89a407180ea3f746e48ea7004e03d415d8d631ace19dc8bc80df19821d347f585430da642c478f819903523924085816f089204548a18dff0a8e011429282dd014a322406e84ab105e209c03844498c661314067865f007a17dc90f84e080eb3a9c07a82bb0c66048c4e4858d0b12223c03a86cf22f219fc3eb87bd0e1d01d66e48027095612746b38d63192a01d47f182bb089219fc6c88fed0fae3f4c30a9301014e033c01c8e4909e350045e68bf28893127415d8d631ace1d3437a80cf21624f84006819701dd01d615d8d631ace19dc8bc80df1fd642c49f081a90566392477593c102de012492b844900e903d68cd864b1fc603d406184f11fba1fc639e8f648c9703d406184f11eca19dc7ee91790a0513c607d8dc91eca045c6ff84f11fc6192c340917918d1192e7538dc9008e3d941168fd327d64a2424987251d1913c67538f650cee28bc37a91791fa61b547f586751e3e124c93e923681eb37246b18d6701ea13c432584e308da00f48568681126a127c250904521622c62278cf651d4e19dc32584f1095619dc7ee822d14421ae43f891790192226c7e9846d20fe1d9480f489b8ace19c2281c72b1fd503d66e48f651d4e08b431980f51fc616342558503113a0a4c24984770daa00e4724940121a63fb2281c22d004e213c4148c350e4a3a4a07acea71eca19dc07a84f185262ce207aca2f1fa619d4319858d0956153411680270dc648d423d8671108e213c30e8cd7213620a44788c35119237fc28591bb09e23fac07a87e31e3d04760dd811d12364ce47f486331d4e226c4968fdd1c4618cc753892d1fba00c408f931d1e3e0a7433786c7241e3f4c017850316be12ac45a8478925b085408f80311ac6359c5a88fe3046608747d98eeb02fa45ec029818501364d0c26383898712176244dcfe9023e18cc44d8fdd1a26288444d8fdd0062047c98e8f1f053a12ac599892d1fa5344e7ee8b5f823e131244dc031023e4c7478f829d16a23f8c09284cf1fa6344c44d4b5189b604924d4c17d0136131c26c89a894ef00c40908d2c92373fa47b2811d123604841db491b9fd23d9408e81bb123629dc1db4b338a0619c253bc4db0cf5246e599864b9fba13162b88a76823b06ec08e803b098a0adc3258839842a07b2325c9a31b923fa43198b510c96048c271846d221a17a498884e88c973fa44d18fe3056e00ec98e80cf1e3e029c3638dff0c9620e477582d51236412c7e9464b918209043258eea96a32d7c07d8123022a) (ReplayFast.packedGroup 6 0x214e60587fd181120e65cf87fd1741017602e8464888b19f4651404d888a033402680c5063120768ab91508daf1b5c38747339e163eb414e8e8e888b0134a0f844502460c64064858d00164f8c35f804d0fba1f643e087bf0ed21d9c83f92c704c24f343d744458016111439947f59dc63c5416b8fd88fe30e644844445809a507c35b8445022a48043ec87c1134a2e3a222c04d283e1adc90087d90f821c3c22247ed8ade27723ddc7bb112a3b723ddc7bb04362a1c74747bb9b0a08646db47338f761ccc39c8fde8f773f5c3968fd48f0301644b146878c6225d2170c2e10d0e3eac10c8e9e8e6b3a8c14e8f1a8e371c6c7e684b71b7d1c6e25784b11b851a363468fde8b7305fc2dc46e79b0a371414e8d9c8d971b1c74283371c111b1e19a834d1c5d1a1e34382e08ce319c47eb46c59fc23c5c16e8df88d2b3c4474c829d1f851a1e113821d1d1d0da634383688ae715cc773468d9d3e0a7478b46878d0e08741148d84814302848e746879d3e370c10d8ee485b716443dd42d38d0e0b6c77482d31e351a1e7888fc505ae3b82170cee51ca208cc76e42db85c20b6c764445788ae3ba476482dd1bc5115e343845705ae37f2343cf1b05c6379a33dce9b053a3c4a338cf15053a3a722b9ce51053a3b22026c00b0ae601347ae872d1ebd0136005804d0ae619c468e8d1f0d3219f430c87dd0ec61b646624679896a00b2338cf5f0d1a1b6c3968f5d0d3221fc3ee466f843636a2336c10b1b51197e0808de88c9702d429e8f1c8ae70134005864b0ae61f7434387d90f7e1b5c34c8a131989192e95887d90dae341a31bc637042e088c74f46379ca208bc772459b9f223a741a08e428ae71cd439d8fde873318c41cc455b907a40da2a3c2b10c8906fe41e81be8a172e7c0e48b148a07030c84e4107820e379c1608de2820f0b14588407580ea37040838d7289af09ac35293d689ab12d461a44c9806a4a7225dc8ff073907b601d80cd03d912b605793708953026c04f85f9249d11ee1108ee4889335746a6859b1985111635b86bf171e16342a14005a1360012216c10917650eee01d930f0fb90ede34f87a514750b1e5c582c7058a37f21b7c913027d0dae1518fde862f014c0188121135107c60f88d8504763a7a0f8c22f045a370a0eecabf045a085c6c941d9821e3f5a092c2cd247d047634786931dc90436255848e81df12ac25889ab1f9d01d608680ff1bed01c607d80ee809b002c0268f5f0e363d82026c7350e523f92005c04d00ea002c08e886f05721a0c6e484ad1fc601c410a822903e23bac006925280e30134005811d00e221bc6e485010a3a268c4c78fd31fc609042228669132a3bac45c8691129d047603a804d001601c46b18d671d4e047410a8e97024a37244ad8eeb043a3f8c33b9419202213743c885d90062047c0be41259d4e1b3c031821b182e2c3c7758699056640ec388411d8016013408e8dc9023e18a208ecea7001601c40928eeb023a3f7402480270a0214747e98675096211e445d882b021601ca09dc2df0f8602ca092cea7004e01d400586cf009a01c435283310e1e13d408e9233041e084c126824922263f8c7d981d91172213c9fe89b5069a0cd47f68e49120a3e5a08ec11d001701d402680711fd2002c7f181251d4e00ec15b8839024a3a9c15b813b23ee372209dc1251d4e0adc280813b1dd6214c07a8f1f0a0214647e983fd05aa43dc6ff413b80c61a94120820f210a01147e993eb132a00a445d882b00e603ec18b412581ea3c7c14e81251b92256c775821d12b63bac34880f51e3e0a7436390d11bfe013c3fa853910a50496280889d109e22e44ca8fd30e5e14647ee400b80ea013403881251dd61a647f4850113463a9c07a8f1f0d8e0a7409d82151d2e086c6e4836b1bfe012c05288e710c6002c0ee8fd2801700bc00541bb936206ea1b5c04f25a229dc3fa84d5206504ee4d18ea701ea3c7c14e866f0d3204ec6ff8647108e18dc0f28dc91fa609940eec4d51ad504ee4d18ea7022a04ec7ee81dd1f660d946e4826506350d960139235109e20a402481fb8216490209dc6991ac6359c21685390f0201dc388864f0db206cc44140f58db603d2092c0750d3201340388d631ace093493a820f00be0174232864f0e2213d49198575019a0c5a03ac0711fd601d409d804d00ea2f04092413b82763f8a0ecc66b0a02146c28e8fdd1fa600bc60941259fd604947f1807500e204ee28d87231fb90496753812500ea3fac02680710a020764775813b2782146c28e8fdd1fa607ec6e48265077507ee33a802f043601242588f8d247d07a63e1819d10ad076633b8feb0a02358c6b382b3049a1a7c4708dff095615cc03b81d91e3e0b74052851b0a3a3f747e98525005e19d423c88b1105a07a46e4941924f645ec0af846483d3011c08080dc83b31a7c12686770daa09f492d928f108a1dfa09dc07500e2358c6b381d88017422c84181d508d619d423e800b03d21664094813b0df239220ecc78707b5049603a82bb009901d67f58fe9009a01d44d1867880eb3a9c3f68feb1fd201d433c411b856e421207ac2ad212101d603a89a3009901d67f48feb009a01d46e482650d8a358c6b3811f02363c7c0928eeb0d2603d46ff90d1151626c438e8fdd0377136c53b809f0f22493a07ac04f14ee03d2092c0a301e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196402682d31d964cba169c3bf21aa217402c82130cae4a4c21e81b30fc60d6c86742c7820e01d402c8141077e084c813804c828301d422b933f0b6e09cc026814105a63b3416342d380ea115c99f8141020e01341c582d310ba1ef421c86cf0ff2277c9db42d380ea115c99f85b704e601340a082c78f62149c2a14141809a243403a810708ae4cfc139820702820314766885d07161b3c82a888105a5050622b8273009a1ec403a81170a8501d60838075058e092c026814119750b1e083807500a60504163926b24ce1b12163c10700ea01340a082c704d7014c129824f10fe1ea412286cf0d4a135c42285b70026026203ac141020e013403a831b04d63b3435087090f7a1b3c3528711107e0e2c107890d0ff200644b64075828201343148389073e0504083804d00ea22fc42e87bd0d9e1a9437d43898cde0504083804d0a364b1c2c4846d0d0242b434d8765049225b43554387870e0e22362d05722a11aae21688be8cdf1aac5b8810704a6093402686770d3e050435f87c50cde22fa355c107009a19dc34f89088cdf01d4293c51b0b19050602681410cde149a04ec4df01391a863c189388cfb014c2fc91728283041c0268527049a048c3f18141113e1b144a787211fb105062938311020e013436786a50e1e031402691790f7a05022e9cd9d052a3612293c5d310ba030c02685d30f7a031429345d3809a041c135c9a504d60b1e3f182c7113d0b4e83688450ea909ae36786a513f229a43304107809a09ac4c782d30cde174c33e86371136041a2e9c04d04d619bc4c785d30c6e239c083c7e3020e2e144018b828cdf0aec18a45d385a6013406180c520a9149e0a0917884d7013413582bb063209ac062804d05a60aec8bc85270cfe332490285c10ba648722a0c34d1f5109ae169866f04d61a6439c42c982264fd2135c66f04d61ef4317804d23360b2437981770fc6246c42b854104da1a840cb89b28a830b24135862f0f7a0134379817705a61b3c8cd87e31236403433787110fae1a842a080c50c5e1ddc76687990ebd0b2602682d304d61ef48cd866f0c5e0b2413686a11366065c53291248d4309ac3de804d05a61b3c1cf86fa8593013416986cf0e221a848cd866f1036150413587bd0c5e0b4c02686bf112a09a40189167059234743558d4e9037013433b82d30d9e19bc42d470b856a1d1a350c6a10cdf09ac02682d30a36466c33786990e16492c136466f809a146c13582d30d9e19bc8dd858d0fc6041c4a6877727c61afc90e91308cdf0134169851b23360484337826c8ddf066430d46a1809a0b4c39c866f81864152135c88f0cfa1ce41358121009a19bc33e888f0ddd04ce09983288cfb013416986cf0d3219dc33e426b85a60134367870f0d421a8c32c87b11036223c33787e310a6041c053826b23360f0c136804f0062299404c85f50fe124b628d8a5292131b3c33e426ba33609aa447c88f116304544b1488f85a60134367870f0d461c4c15d888f06311bbe8cd826c8cdf19bc37782d3009a1ec445888e7822e1ce2458c04d1137493439c473f9faa370425a8fca8cdf1cfc484866f0dde048439c473f85a627e439f80c30cdd1cfe33786ef05a601348bc851b024d1ce644d873f0e723d723aad1350eaa407a44dcf5b0e763f523c2cc890f09216e1cf88b08cdf1bbc026883911ce01344c7804d05a61b3c34c870d202240ec41c86ef03ba294c337803110b5223e497888e8ddf242402686ef1976226c41c4909809a1ec416948e7931e18da470c19712a90e7e2378471073d04ee36a813a917f4d2c53987ff151d1fd600a91888e8f02ac87042d3809a1f8c169467d9266331231ac6350cf91bbe15c91f48cfb3d843908f5c8c6b1ca439d8fe088af466c02642d3809a466c026867d08ae0b4c473811304da09a48a2879b018a030c470804c8a8724244d842d388ae19f402688e7014e150c4d486eb0de2227c16988bf0e8e24b44e5906d08ce18d43fa46ab88ce18d22a1c45711ce19f4026851b0dd21bbc499854320da198435e86ab04d609b424f805b078614b24d8cf5b0e523f624d4c0cf27d224cc018826d04d21e6c9f386bc88af258c22b889e92e70f1c19749638c5201324a7c7390e4e3f82499c763154d1fd63fa858913b21632496ccef059a356a48dccd51a3a0a54015490d8cfe4c5222bc11508ad2426393873f1ec123869f386f486df02f41b7467d8cfa217441c467d8cfa239c0ee890902262382484c04f11cf041c44f48e18c6e07740188a770cde216e39f863703ba33c468e8ecf1ce21e4442d48bf9d9e3bbc16b8f608cdf3d6c67b8ee28c6f18dc76792031eb9077633781dd1d9d22d63788d389163211488f467d9162045433e48b188ae227e42e885390a6200c3ff8c14907320e440187ff1751226e08f8368912b1e6c3eb467d9976013232fc67d00bb017494744018d4a1002163c2c71a2d07c60f88e711b5208d47ae407580ea197c6d44883848e136c01a930280bf108c643405d8d3e499c02f805c8f071e0c38447898f12324a43fd05712e2084a030c5d700c110b62168bba8cbf197c7ad442d885a03f46f4487d8f7a46fa437c4ab0b1921a60858fd68ab301444864107820e15623c4c7890f3221a23c8c7910f4a05f4434d1390951216e10c82171e8d18d631a810f14e519be0ee866f1ce1) (ReplayFast.packedGroup 6 0xf0458f435f80ca0fcc3dc82d302ee2df41d1832109f22c82181c7df032e42dc181835f08790c0e032808f03a6424c2fc87df02ca252c513877b109640ac0a48145009e340c8e742d380ca072c04740e18f721dc40704133902e055c0ca81b10a46204a070c157032a20d43f440cf8fbe0592047c8a1011e237c0678a3101c245340b240e1819e28c405f80cf146205940678a31132e04cc81b930717c203440708405177a26140328bc5176e0fcc1908baf011e2b141d3817726a21c0c23488a721b622444668b970b6a14bc30283d68267265c0678a3101c210140478ac5176e2ef41d381ad02ee06d41698437175e2f14099806505f60c841f98469114e436c4488b9706e20f4c3b981f9148a0b5c6fa87ef1be50b4e06781651461023e0678a31132e023c06290532126485c5ee8bd901a203a44b48be10ac613b41698e1e811f2cb41818145176e033c5188997016e06a4873902b00ca2ef40478be50bf603645e244079036223206cc44309ad023e1818997019e28c40628bdd00ca051405b90e720562ef4208914302ba023c4608baf03f2101c5f080d905d1101e03280cf14620574047934f0eee18bc2fc8bdd029625a40a48091094a2f642fe85d908ea0c546924303819e28c44cb80b7017e17e490a8997019e28c405b91af21cd033e5db86a9060603ec20393ed158a2ebc17e8197216e056c849914d177a01940678bc502ee0fcc1d1832108d2229c86d889106e20f4c0fc82d711821ddc2fc83c311a21fbc18c8f5091a318bc0bb86af9a8a1ef4708440780ca033c5e28407177a1aa48a683028d532644032430380ca26440cb80cf060603ec9f68ac715890c0e5f288d1165a01940678bc50d522edc1f9877b109640ac0a281490bf210343dc899702ee340c5d78be1245a24fc4a1901d115a0c0c4c692f517b11aa607d86ae819f01944c889af158a03ec5d782fd0d522f945d789970bf21aa40ce815b21261f0c09680b10292051405380cf19f6173c389870107320c6469949af81f64fb24c8c1c7165925a64b488a117c525a6032896903a22b0a4b4c06512d225c4595909301a226440bb9053018a03a45eb89d71162389c5ef497183960192175c2eb12e225da4d4c965052e0a9479c47f78fee26a4762829f1cd526a614d82a71e7126961f78379219d1fb63f68f711ef61c747be47ed8fda1cbc3918f808fdb1fb47b949779daa1cac39b900292e31c9439e90008a27394c6e985131b110a1605786df20a2186a0d3c1a7050a433a363c79f2845131636384c5189e29f215cc2b9077525b64078aa706550816716820506920ccc70249638ef232d24aac6110c16468489a494fa26a47824a6c33f1e7524ce0ce83ee925f03249ab455588521552324c6491251246e76b8290921b1cbc7ae490990ee42841b948fd8d6e4ee247dc08114951f162fa87c491cf1de42fa93b485d3467ca1882e88e8b440c3a245d58ff2508a2e0c5c10baa063a467cf45079a3bfa458c61f0c3a275a44fc6eb203e41b45c9489b9b66040c6bc46498296192444d489386421dc4449489ba58a411244ad0a1235e0ca2449d1a506e9223e7ce83cd1e450c8e1ec8f9685bb3b44191927524de3bc47b582dd1bd52236447888d27e2395a447c88d1b1e085c6cc488d9b664fc4740420d841a082c32b90de91033a641a08f8e90ff277c4d2448b802e122a42dc30b05fa2e0a41fc7fd184d041e2b8810690371e8445747f98f1a44e23fad19b07751fb638c8f748f8b1de48ad47b1957a124a32fc5670aba2c0226bca4d149d0bb617693ca81f310dc07c43898ffa2bd207cc0f909ae506a1adc38906b50c5e123865e849f093c18b43b784a20eda3c4c03711f51e0e20b89b68ecb1ffc3b2475f818a1d7a377c7fd1b29125e2a784968d8f03ec3f644c98b2e1bba102c3470d8d05a60b48204848b09142644531822614c23b6c51d17f51cfe3df87f8873f0484089839f0e7d1d9620689ae8ebf47fc5ed474d817a1d323a2c4291a1d1b362b7874481631734058456d87e61b32026c04d1ec90f663fd804c87531ff45b242ff85fe0ea2173c56d2186484c479876d0b6a230c8af419384ee1ee420482ef0e02445449d893f112621cc1ec82e703262ee239fc0bf0e7d1d560e18b728e7f02dc2ad473983a6280238dc1d1038a2d92212c40d08491c2654e81cb15d91bee178830117051bce2ee92608d8b10e488446afa7da2b12355c1cd14151a860e68a9a892f11d4310849711f911b661f846c8d371ffc679467d8d622232337c0cf229e029c2e59036877b057c1de818a8cb3106472a452d8cb2006429646598a5a1fd4006804f0ab50ea61d484688c6b40ac21e4629907a404a212c42508462cda2dbcc051b2d0ee663b83b88a871b945ae4527962a0704557446d88da4954625450794ea0d6e1ad8a0888db25dc23644d7a0f2471a236d2591695115e1e0913a8713106477a435b884a2982169c507119d0b1e357863a828307340e38a90820f159c5364075905207ea005c00b009b01344588074809b013408380750282044c2988a650062491c163815f0f12415a163c1130a62299492393870cfa25c2026c107028201d402c926724760134350898f03e220e2135c71b0e7d05060838141058e094c026826b0c690b1e0a0811300e90506163810700ea01640a083bf0426)) (q (ReplayFast.packedGroup 6 0xadc03242bb8576019215ac2b500c90326064806485570aac03242af855e0192156c2ad00c90a1e143806483df0a4c0f7431585260c52144c29305110c661498318851b0a4c14646f18de201920f5c1eb00c90fae14983ea86230c4403240c18182019244fc7bf0fa2227a453c8a700c9038e0718548818f031c03247878f0e458a4acc299052a3f0c8cd8e98913f1bc444f4957852607f47774955878204da1b7c0cb06dd0fbe0ce812d0f860fbc8cb87e306ce40d24a9c04f014e194a4a7c87f0f59252e015894b052e0a5466a494b9a3a0a6c66649479cfe02ac15f492f85262f52493c33d1cd9244e01c81a910ae453a47fc9ef155a01ac57348df853e3bc246dc8df11b63dea46fc297054a3cca46dc29f1ded00162d1800491a30f647f448219fae3a741518f5a882f159c20b401380262082462c013228d192600986489183004c49748b580262552453c013129d227e009889e9123004c8f4436f80260dba25dc01309750e6600983988ab7004c2ad41bf802606fa446c0131a0508260098208910f004c45a487f802641b2422c0132591038e00980e2907b004ca134835802620f240dc0131c2909ee009827a9027004c9fc47f18026450a244c013091101f6009807c8fd3004c9a647d580264cb23e5c01312ad1dce00991068eb3004c9774739802623fa35ec0130d7913a600984e8837b004c0de47078026231237ac013179104fe009813e8d97004c5e346af8026236a354c0132269198600990e68ca7004c489464180262112314c01321ad181600990448b6b004c80f45a780261982010c0130041142646485088b3f004c5864593802637322b1c5631d7a0a6c7994563854e0a7c732436b8ac63a7c1b58f5c8ac7158c15082a71ef5158e75e82a51cf1155e14b8d7e8aab1fbc4fc4511853e3bca27fcb811ce10ec67a38f5306aa39ba1d2c373007202b648480ad2069030e55583a5075a0ec456f40ad86e621dc80381310aaa053c48487cb033a17442e585c50b4e14445df89e10cb6155c00980ad018620f427f8a5f12e9155e87590068aab0dcc43b90071212004c3e58e148a5f12ac36041a5802617442e58057034a249a212c42527022d92291cc99162910c6218839c89f34e9c71c8a7289d717e43d644d7817a032c23744719a4a34d465e446f802618a209ac3630269118e8cc8ec714062a5a1a2c46308de3e2c1a28fbe88df118c1a883371f41118e7268e35067238f220bcb41038a2b5a20accdb19ba186a03cc079082a15742b08a84882b01e454084118ae23242205c0130f8a2112204c7770ef610f2066c0cd00c90b1e08a8123058d0f4e51f863a840b081436542bf857e2a3403243a39d6e3ae43e98eba85ff1d9c17f40bb817601921b8c7710aa90d8632691e48667004c76542ff8fa2215c37a42d5818a2d020fac4a501ce4b920bbc7c3051501de48290a920f9007600988a10bf2309417c8b47003e30dc20c8077025a212c3ac80c3183630645c88065032a1ee40ab877107ea221c18f917d002601ec0439045003904de0098b1e80ef004c1b8807701b3030c032407780ee2284612801f1832306c61b801307ea0be45a38419163e0f0c1ec8b8d0e0e0bfa03bc013028a0be400f819d01862dec05b902b01b1007e2fc80c30a45007609b9142802705dc238846f00ee48140098d7d02ed004e0bb80c30025006616a845d08c63eb2009c0770c5a004c2388593003e007400c81f5255a4a6a0fac0650026194c0fa42d59ebe11647a7417782ee0b544b089471142074c4b342d5914205dc16a895912a50b560e6855685a70a9c74042c19352259477f829f1f0908fe23083d884073e641998fb483eb07d45464177847e01dc31692a108e2164c43f9109255a10f20b9c51b0c81059662b8c5108ea314a072c1af1489033e0678b35180610645fe40cf819e105493940cf96b2105c5a9408f8816102459d406582ee023c06784d701ca0594318819700ca0f4c0e991092126056c5198437087228a451383210bf21ddc40386ae82cb039404782d31402074c03240e5811e03940b2817312e22a4a0b9c7d5011d05968d681650f7a18c40cb84d7229a201c0bb80e5011e01940e88ab927862aec1908d450c3613ac1b0885d040635ec0b98ab5081e0e8c8508f091db60b541608df508d203a44538b031581039604780650396104427c8145029214bc0cb80e48a5f023c03281cb019e2cbc2fc8523900e21743bb80c5138648748bc44f9825a023c03281cb019e46b4597884b0c49135e0328bab011d10460678999255225aa1ebc4730b3e167409c8757035642b48994361956e0fcc55d435f8f7a201c5e843038ed2488c0cb86310b2240d43e18e66819f1f7c0478065019e0c0c0e881d306bd0c0e06782d300ca4a5c04740cf85a6019404780cf12d60c0c1e083608607033c1698303025a019404787df0e7205140ce80b701b10d8658f8738819f033c0ad9093060618c40968361029205148f482c9025a05243e1814506c2029c010805922d6067405893b300ca05dc2fc85cf06da1fc4964831925e2230440d8d3687a7019404781d103a6279a181c2d300ca1f7c04781d103a60c0c5938989157628a44698bc910950c0e032808f03a6074416987df06062a4c1afc16513cd0c0e032808f03a60b4c181896b164628041af8b2506e3) (ReplayFast.packedGroup 6 0x3c31880bd0cde1ef44fe89f10a6b065c0d589eb09e64bb451f89ef168202ec0538535206e059c4f64b418bd6175c5454a3f8bd61da40cb81ab0c621f0c181900d147e227c5454b3b809e008259cca3712a309dc4a84b358fbe228445f4b33a12605240a288909663056c8b681a1165f194c8d64b2d8342194a595c6110f2e1f62561c591215a2b0a108c2111b7208442c880cd22192c9e05d80208423084401d85910b2e171c2e585bd029e2c9c04a937904ba1392593c5910b2e00ec0a785c70b7a0b0c9ec80bb0106194a3d7c2590f5d2c966738ce90c352c8e2a98c2e926b138c8568935094213a2590cd8b0536368a2abcac50542155a58fcce7054234da58ccb21163e2c640b785578aae3602590cb21164605bc5d34b2397860a546ce4b219c1205bc6c24b1f85420a6c8e84b199c060a5c700409d806248e4090809c92a30bc418c8eef12a2067453083f7148d254601582f1063233e40d5895114c21f0c48989d9057d25461788319148e0fdc777423d847a25424bdc73d0e4625ec7b0829b1cf92c4632985f911f52c3e8e1889103792c364fc8a00960750443294875896a26540148874944337746e1829f1b4515665108ba50ad6289204bc559012d2b2675a82a71ff9255e147861a8d2b255c34a46718ce22b2414f82a71cc52b26796829b1d6d2ade6bf829f1b191a3633f8a008ac73cd47f2829b1d81002636f83e100110a2e2b1868c8513377c07e8d8080131b7c145800905112a1600d80110b0d222e4458f5685830b042494a3592b20a8472f495792ae0a7c14d8eaa92af397c1538f2088c703ec231441d8f4e3092099c41d0c461dc489192f902662502160d19b058116c640085b0888f111c7b347a78c661e9c96a450594a2141496a40b5816a476c15f42ef85de0fd413b895693bb2b740e18b468f4f0be42ffc633150a4fba2a7c54f15922f9c17c8b310bfe072c5f845ff8a9e2b2455b8a350c6600722a7cbe713ba2fc455b8a3520be03145f48beb160623148d682c70bfe1c1c5f787a717da11d48b0854f08ba3db2581c1c316612ade5818b3105f22adc5644b03838e2f9a580c94b23362b0a23bc1ab007211da55bc1cd17cd27760e88be6934b28cc8a84959852e25624c1c7c31349238635b8ab68847103c21148cb8a9e260a300c7fd0c0107d603d81f4810f021c03d86050b3e06aa454c6050c351ffe37a815b2865064e3ff8192837704840dd47919cfe2772133c2670f211a8646e88cb08ea188445443bd8d42282a0c5c61311c2057c1de8189031600c404d8385249d2b1e0cb92a5234e156a562cbc31b012b0e0158ac3052e0a7c6974ac39a3a0a646ab4ac1895e12dc6cf829b1b0d1cce3998ac11cb60a9c7864ac185360a7c74a45498a92333467082a519a915262a482a1054e34ba2a4cd5705463472245d0390916152255fcabf1ee502263ac8088957b2b045618abd1b012b0e15182a51b092b066d78d8d0542371255fc2a71ced2af61538da88233099408c831a85071b2405282829577029c02c80208503057c1e0877b0bf20a0255cc77b09d50cd666c8d3f066a352255bc3bf1ad12ad61e184ea845708ac6d64ab18bf2053a211c41b0852316a1bdca6114ea108c51b420d86f60832556c05923bd2aae2b28c709527271c54982351cdd21160a48653249e2112553d2511a452a760028846869f0d3c7068eb906a23a421a7ca9d1c960d3c71d4a9d869a0d647dd438187020f12549c23b138d2a465488c7f0ac229ca548c5710aba29ba506ca0d09ee2d840e48c82951b4dfc63c40e18ee2055c49d80e1127915fe3fe855d275e15fa545c14d0b221d642ad805b07312a160e88a848baf175c2049012950f4c1c0b08012950b073c52345e58bba179456d497781b2285246fc97711be3da414b8f2091bf0a9446f49779f863c4414c8f568fdb20d40db42eb8fda0bac3988976950321fc16d4a6987b2358a4f3c7d90a3618fa112c2251d9d272e42f81970c6203643e1812d07de13cc06289cb13ce433a52fd1ad02ce40dc0a3814d014e416c527c05b004129361b789b6913f1dd43bc85bb8d5216d43ed44fb89f61902070c5bb092a03823c3c80d23e5019644f806485270a4c3c349138526244a525c293169129261498dd08cbb0a4c32e4177852605da46bc29311ad19be149866e85ff0a4c17f430385260c0a0d3c1a700c90a161498284920324040324a3fa6920192460c8c100c903e614980f885730ae40324a3b852645aa3d8c2930f610ee614983b894670a4c698413b852604ea3a3c2930e8d21f643e8064841308240324887910e01921f3c29307cd28c66868064945b46fc0324a2985262af240fc293103d02ce14980b2944f0a4c55841fd852607f250bc29317e9280e149939081bf0a4c06f4a01852645e24f3c2931d05076e14981da851f0a4c147428b85260a2a4efc293279d27769ed80648dbf0a4c36f49d985264eca4e5c29325f52726149906493730a4c99842df85260b7a4dbc29321d511de14984768fab1f5403249b185264baa4d7c293251926a6149928493330a4c84e4997852641da4c8c29323e9263614990a293130a4c8964971852643f2322c2930c8925ae149908092d30a4c84f4967852641c24b2c29320a116d62da80648dd71bac03249618526402a15ec2bd00c90ac61588064856f))) (q (q (ReplayFast.packedGroup 6 0xee625c81bf149e0e6219cc3391c660d4c7444339867a0cec706433786720d4419b8f42867338ac19c8e20874f18ac343437b951a2d721bac0d912e90d7622183ec85ff4ac40ce894b1996393c17f434b8bf20d2a032c7dd00ca1f5a1a5c3c311f90c7e2028607084d0bb6236843f11bd0a861508ead067e3a1a150c35506763e6a147c0bb01921aba13cc307060a03820dac1b506960ce479e41ef86120c2c07041b5929a3d1a03bd03500ed063e3c78f768317307c60e8bad1845060662c81c916a505ce577855315d904f64108abf054a0a8475b40f7948e006e07088070f7a006c0ce835c803703841af84f7027a17e43ae8a7310ba1ddc40387bd14ae18bc53083210c4a065c0ad9093003603dc058832910fa17648dd81071a8103de530909313be2ce2070c8a101c2063c0c040e192ea038427b817312524b3c324814b241a17b4283860d0336066424484870a3a062c06681ef063a47f2070c0e101ed06060c0942901ee13da0c0c9e5030210f40da82791122165c07b8a3f09ed09e6318855b206e13f42e592ac836b28dc5398a5711fe29d453781b519da156c05e8a6c8303461458781b481c3060427b827901c106063bd911b0296060452f818e830322844ba40e18ef6282447f8a75114204f40708a730bf2057c1e08dcb145629842bf813903021f0c53789b3051e29ac3a08a6d019a02f487d88e507720c644cb894a851f057c1e08dcb0ef650748c78b0304220c6c05d80ab129509e6450818f90be0a3a0b9d36d12e904ce90086cf0c8103de53a8a570ee223fc09e80e101ee2284530909314e61f0c504861d0bba10ac09681390afe29bc0998173094a020c53584f90e8232a48ae8a6c82e718b40a28039033a00849a080ab04f104ce8498a0914ea23fc52b8a470072206c1b68a1d0b6628da07bc13d01c229844508a730bba29d447f8a5702662824096814500721f0c40d815708561dc40ce85f901a24efc0538abb01ee0d9c80393b10ca6125483490350eea013c2ec919b06da063c3d08c97143904ce84991ad0292051444881b481c304f44508a730bba18742c783c702e6295c07088d31411038653a87b911fe107c3b891290a9a448c311813301c229ba0b9c13d114229cc1e38a750bf20a3c3bd83c1109628242bf8a6f0c5a05cc03b836320fa2114328874c82e7057c1e0877b26e904f609e813b0b32228453981c51412065c00d92ec827b05cc478903f027905ce096803911421f0c0b989e911fd05ce539813b0bc247ac66b8a6d12ea2a4405e84f50c62156c2648890827b04ec523813d0f8606742f0859902e629cc8bf92ed025a13cc3ab8131206a433c8cd82b519ca244a0b9c7c30be220343eb92b10eae468c0b98a6c836b034451b8a6f14ae29cc53a88ff08521dc4676870514da1f9c26b80cd127e06d421e80a7059221cc1768a1d063e0db409d431f946e10a438287710fce24f44448a73032e18c40aa86ef09ee16441f58a47074e0dd418f90ce851f006c530819714e645340b38a7511fe0dec51b81b70f7247544488a6f14f629b44c280cc8037006c0cf8627146e0a3c9ee4627a386189c21e428fa29a470c2028597002229840cb8a73035627ac53690fb019a0a3c4a84627833e165c0cb86310c4d27ae2ad883511fe29d409c885f14c228dc3dc8a7b14de22442cb814709ee1d0453585d7283927a64f28975032e18c44f480bb0ab613cc31349e9832e06ac0d28a61146e26160fe8950834b0694097898493cb47544ba41a58f9210dc4c281a5230925c60d591d70c0924e64049200924300ec51d435b86b64a0428346e78dce2adc153829b1b4901b6036813a889b11341ec48ff966a29d21f6c36703520fb234ad0350fb611b421f87c114921a523d7c7cb08d91d0e51281cb13fd1cd60e381d31639158e39a85628d174ac4525466f990e19a60e48b648ccf074409d4665994e08d410e8d928a7f19a433386651ff50ff612a82630d150ece7ef83fd1f9d0eae09d83b307562862102c2051c5914d612a87ae85830b0429a8cbf06a6334229ac33d067632da033c06711fd0fd634b82fb061a25da112cda9044a3d1a1a0cf591b523d741fe8ece80d31b6c36782be80cf3d340348066858334ec66a8341198504ee29f89fd027620244ba82778a7e27f429a831913d227c418287bd0c5e065c13b83f513de25c4a0d843713da33f44e4427793e2065c29f89fd0a6a0c644f483050f7a18bc68e89c91dde506c13b89ee827727c429f89fd0a6a27ac1fc88a10c5e48041ec8a6902760c64160453f93e214fc4f281cb13e514fe29f89ef13e214d442f89ed13d227ac1fc8e0e8a6b1d0c4fe8b3513e227cc3198975032e19bc06681ab0a6a27b44fa81470ee2104c30f84f723e21774654870113d11d0e4f8936f100e1ef43ec87430dd61bc431448f7a29a25d23a1c9f1114227ec40187bd0fb228b449c86e323e21bdc3a1892111ee335c1af84f693e722844fd466f90be27bc29fc53f13e21ef44fe8b350f8627bc30888a113f6065c0d5853502721f2c0a3812f033e13dc06886ef13ee27a42048193283a03344f9874113e914fe318819713d613cc33781ab0072156c31389fd01a21f2c45089fb0c3627c429a83f3028e13dc37789f721f62a0c29f89e923e21c047ec46278f7a201c4e1877710ae189a337c0bb0036) (ReplayFast.packedGroup 6 0xac2060cfd701f6097412f8fad1b8a28bc7e78029248101a60638ee700d20304123850281833f7c7af86131ebe01a42a38f191b8a039c09380c1007637ec389836101b63f3c2c088d10fde3f0c0de82ce81b73d7c03480c71dce151c78c8dc501ce049c06087130d4a1c443e386c3047637ec02380a5058a03ec01484b500e6208c84d882d04fe036c0d78fc30fde112c46840c18476039c6fd8047014a0b1407d85210af215d406e874b105e3f3c413802909a901a60638ee70d4a3d7c0738dfb057e01a405584010c8a0304148898501ca0b3c9ea84351f8503960638ee7057e191405580690522030481884011ebe039c6fd8985024e0b3c2bd8fc30fde2342063cf5f01ce37ec072820105963a8415f80c7088a157c013802f1b8a483c7e7444588ce11547f488df1f850b2e10080e501ce37ec7af82cb01f611846e28127044228bc1588fcf1e3200a4323882310f230d418784ab00320974222446193aa0392100c0e51cb2191415f40e581ce37ec7af82cb00963f7c1008859106203ec2388f19014a037429082230d22291415f803b0b4621e44148855176a03947e184870242371439d8fe90fde075c063830f04fe070c36180010e1a193423041d7824237147af8fdf044603ec0eb8464890f121c7af44719ebe3f7c2388dc50c270484243c73d1fad11c636d8f5f01ce37ec1008855109202ac1468547113a3a82073c11701cd0b361108049059a241a073c11501ce121c82f86a708e2029c48888f91cfe031a2cdc0c527c9121e08a859b1fae197c3978fdf0f42006424380c50c25197e07381151fae3d7c062886b0b363d7c90787a10d7e371405b8fad0032264c0ba8237155d039e08a859b1fae3d7c395872f1fca3f7c27780e7018a1afc3d0923b1f5a0064773821f1732159c5cf40e789de3f5c08a872f1fbe3f3c073859a8c274e5463c40e7818a1e1407384e90f4200649ca89da8b3718fc4684585847608b47ef89991d41123e0908fd688cb36e47e74461895612d42478fce889746cc3eb868d127110863408517116d0f4e33f83d3082b062c45b43d38fa2263406287e3079b332c4a58912815302ac0548ccb1296215a1d1ca351ce5062e0c586eb0dd20c7c0cb80e30da61b3c51988a1265e33aa18fc6d50d9e1bac37480e30316065c0cc819b033a02fc0918121022e1fc48cd83a30c1a184c36886550c9e0c7c42e8440863f0c7c0b484271ce628d44ac8f10863f0ce418f8e728747430425288a10b090c7e213831f0fd211940678421084a112c0f84339860a1bea0c5c0e30dd61b54327818b02460ce485890b519950ce6071818b02461bac36a8b00831706ac01c86d301c61ba437586cf14762284675416599ce0a6c6b1412b83520f4a071c4ef0dd21b4c37586cf0cb6193c0718b29216a059403c812b032e06a483592d502e70ce42cd41658dd61ba436986cf01c62ca432790b50daa1d7c0b28199033a06a441e818b12de2c6432f817315a20bbc574418b8da6038c0b28199107a02fc36880b70b9a2c4ca0f41658dd6038c32790b50ebe13cc36a90b11996047c49a86bf283d04ae36986d50da210549d28cf52161038e8cd86e90d9e1b44369864f0dd61b544f984c901c61db432d816507b23f747e58d4f0fa642c494c8fdb20d6390c0958f9082cb1b44369864f0daa1bac4f984c90d9e196c3b686e3074605940158f2521624a648358e1b06723c140958f2f0fa618fc798823f2546062a0b2c64f0cb61b4436786eb0da61b544f984c907461db4371829b082a05940d492a287472284071c0e3017e1312071c78501c613120b2c29b082a3abc0ce81a920d6383474483cd0256059423083a293e718ac31685850f0a42d468445cd8b9a132486049f19d763f7414d8f3093df00a44dd922f03f527b647289b093d7047c06c89af057e02dc34589478f26251a2d4c5a916b527a62748147002a4bf24f2c3c30639262e2c8898b222249dc2f687730bb1135e54984d6930b20d496049718062029c59d4957823e0c724a8c6310c5e1102167c2cf035e115459b46f9829e1be40208948901f3d6c6578f608a0b1e9c28245ff8bfe141461247599c5238941538e02872f11040b183968a6f02ec3ac8970897714dc0794033897600cc13741638e9e058c407494d91fa19022c0c5830b02123a32bd4131b11194632886570d810ea61d48b62927b02fc05b8121031124364b5895687d7338c2a483ea91ff2b343a08ace91cb207c81a48df8db6431a444ccad054a328243ecdb909c52086152829f1c251d36410874c852f0a5c6d248739c3a0a5c714473790e61cdc48648739faa1cc47ad486b8e7a3f7a422cf5f1fbe1c947f2474da7461d347c14821a7460a9414b8f368e9b0a7c77e4471a21a3ee449244498056112414b84708e5f1cbc39e8f5e8e0b1f3c30d4687a0d606ac09892ec868b0d647124337866e0d12313c035186514de31685368c0f073c0e98aae8be3051c9d640a18bea507405045b380360ebc09d4507a18647ac5b344f5839229aa26bcdbb1b4e360a24ac77b244617ac9dd881089130f0455c44878ace2aaa02fcdd71812017c62c41898ee6062219bc33705322bea214c017239e067a154c2a910d611a2178c2610639075e02484b5005201cc17881d710450cd6317863124ba10fc19a43ed9122156a19bc33717ed)) (q (ReplayFast.packedGroup 6 0x1740258245013e3b9c1118fdf09b63f5c24589bc8097012c7d68185042a0174002803b02fa3d7c6ab8d59015e3f7c1118a711dcd02be0258fad00ba001401d8d571ab2099a025cf5f042a08e411b821f1fbe37149348ee6806b001401a8dc5042a01740258f5f014b0c7415b404b842a08ec64d8fde806b001410a802f1ebe029c4b8803500963f7a01ac05d042a00d498f8159009e026c2fb8d571ab208e41118fad1dce090c9a191c3070e127491e404b99360012017c957056d0016750802f009600140578dc5009e08546ab8d5914ee3f7c10e8233014a3b9a057c235045a086c0634005800a0afc025802f00ba355c6ac80af01723b9c06080c9157503063c08533073602248e140b9815e00bc0608dc5017226ca060c0051ebe012c750892b21de030205cc005015e00bc7af80b91f860afc0258d571ab20b2429980888173101422a80b91b8a25c48e189b28173042405c40af800a0afc6ab8d590cb9022605781b307c2246a002c0dd1b8a012c0178ea101ce0304156884710a23c6445280051dce01641598fdf0cd61a3c35980a700ba12ac25a8fcf0a3200f424680890b19039e02e831881cb146401e8a3a81bb00bc027804b01ba3f7c1328a7681bb017418c8ea10cd600bc0728fad00d201740f188470636092c773800501b9039602e83b4818f3d7c7ef82b31dcd01d63958f5e809701d47ef804b1b8a00bc7eb872b02323d7a03ac7231fad01a67508e7b069a3914098897080973f5c0178ea11aae3564031802700d23d7c0258e5d0566031c7738fad0f760d9433a86731f9e3f9c03a81e11cf60d343a78e45120a41346679007026201042d284d109820e340a785cf267501d60248ea1004e01d442740c7809601a47af802f1d420acc77380c701bb0ab478c40c78436001442392350ce61e6c7f3404b9fae01a47af8e5d018e35640178d5713be1bdc02e80af0095031e750802f05663b9c10d802700ba3c6406381751f5a098c18e40c785ae495c42c882900922742025c6df1486068c142402f805e3d7c0348dfb005e012c6e28ea1057e02ac1f58f5f01fe08b402382d10dee030442388490b4621ec092830f1dce21147af801908aa26b47e140c1913a07947ef8a2f1f9d02961278fac809700bc7af804b00d31cac7eb404b805e1bdc03480e500d2085401782bf01563d7c6fd8ea10dee3b9c025812510aa21241f581e51f9e28bc4224069805e3d7c6fd8ea100ba01a4773804b042e049442a8849014a07947e784cf17a6027a052c02f01470afc05583ea80d300bc37b80a3108900be6fd8ea100ba355c6ac80691b8a00c405282ad1e32116c4319083102a031c7eb80c101ba3b9c0519305049e3f7c2678fad0cd63f3c119802f2009030610a824b018103766ab8d59248a036e10c821d1f5a06ec7ef40c780d2371405282ad1e3237ec22d87231fbe218c40a80311d4201746ab8d590e4e3fa4063927b260a45ec0af84dd0ff1031e6fd8ee7248a086406d40a58dee01a46e28957014a099470340a580d237146fd8ea103aa01744d4895705e23f7c10a824b1f5a19ac3478ee7248a21545da80a50e8e2a145198f190f121b241418fcf078e11ac01788bd1d161d241978e7a814b08546fd8ee7248a21544598fad00623a8402e8d571ab2140405e85190a1e3f3c017847908fa3a2c25585991d860d3473d8e4502621d3c19790f5253244fc01083df211e23ea034c0631bf6371407e8dfb008e0174450831900d101f61e3908880d3017415680cd1e32271429085250b123f5a02ec05d01ce37ec08f81231b8a3f5c023806913463f7c25b82b7096636e485a82c30a7e3f3c1fe8215048200a47d681fb1dce20ac348899a80d3039c6fd805d023e371402381231fae3a8401380691f5a08c40fd8825109226d47f380a5018e39ec1a6807d0e9e39142e09007026205a43f840c7814a01740348fad023e3714750802702463f5c0738dfb008e08c40fd88251092208c2d193fd03ce3f7c321824d1dce49144208fe501ea3c6203ec05d023e37140348fad02ea3a8401381231fae039c6fd8047046207ec412884900fa4ff47ef80c5017e02dc2ad80ef082e2b5482f8adc80fb017408f8dc500d23eb40528ea1004e048c7eb80e71bf6011c11881fb104a21244da8fe71cf60d343a78e450072401c09880c5016e1fc44c0868700fa1a9c3c240c1a48a3b9a034cea100d20296a0f805c80d3017408f8dc5004e039c6fd804702463f5c07d82150622098c70382490c8a3f7c7738f190d2212dc227884080bb3d7c0348fe500ba06f405281af04da09a439487a11fd1029602e821501ce37ec0348fe5037a3b9c9228859106220a442a8bb500963d7c16880fb018e3c64052845b01ba14947eb80c103ad08063928fde837b039c6fd81bd1b8a011c02e82151ebe01a47f282d101f6355c6ac872b108a3f5c12382511d420afc7d68027015628bc7e7801902ea19d4565806f0932209442490050dbe259494c41bd80ba01a4072c25310890176034884500ba3b9c0728dc5035f3d7c0348fe50e56123a072c0e71bf63d7c0348fe505a203ec110833912ed01760738dfb1ebe01a47f282d101f6355c6ac869f041e01740fb8317002a193c6e28ea1057e0a34116897681b71e847d640c781ce37ec0258f5f00d23f94922885910521cac42280c11332) (q (ReplayFast.packedGroup 6 0x1d9c308860b0f8221fc06480d90951001e0ec87b30776225c00341e183aa036426241d983b2088411d8eec83b33dc41148ed280cf075406c81d5098a163418d806683af3e6419d8ea880cf1fec0eb81d900ce1ea43b38763114d019e0ec87fb03ae20e403383c103de25b49c38f710e7e424c39685b5087e11b47b441d98ff6075c41c86a503de3dd43908f7080cf22fc41c83d9013e0e04429820d05ea3cfc7b38dab0792019a0ebd181217d07561ec81bb037b0fe404541bb835e06ce045816d82da0f620d7c7fb20d24ac43b384148347165c10883630582060c37c4185856a433a0bec3d90ff60194834816d87ee316c3fe8c5882d31aa43eb41658c821f5a083c7fb24021ef43eb867f020e280441d4107820e04ae3fd92010f7a1f5c33f86eb0c524064443862f0f3a04cc351811d07820e0c27985d8823b1ef43fd92010dd618bc3eb867f110e1d8c36591b10c52406421d90f5034e0472083c7fb24021ef43eb867f0dd618a480c843708720364095896d020e0d7c9ce81248257163c3fd896d2402221c3de87d70cfe1d5c1ec80d90256041c3b181251872310c365833d079e0f44622917f0c122362095c7fb12da48043de87d70cfe221c3ab83d901b2006c0838763024a1b2c19e832118aa45fc5fe88dd203a314c2768d00824b03640cb92010f7a1f5c33f86eb110e18bc3b186cb0b1235048d4411d8f7a1f5c889819d23a503fe327926281b7047406d80ff1d4d036e06d850c823b013406d8f8482331af443f8ab481ff0a8c00040ef8a62156a06ec0dd0002386414c8e2481cf039c14b8dae81cf0a7c1528d9a81bb208443940db854a0b4a063c20507a621da060cded053e379205ccfd51e560a6c75a40af8396299a03cd1ad0a361454095407580ea3ca414d8eb280eb0a9c14f8e6080df0314015c0cd0172036c3ec86e90fae02bc03780dd00560f643208079018100ae06e80b901b61f64057806f019a145403a80c7255a059401540dd8172279c06dc8a10f8602e4057806f019a031e00580c187f20fdc0708c5918b615c43fe89f10a361fda05cc0af00de033405c87d30f9e03041e6827909fe2e1c5cd83448183030405c87cf0fa602bc06685150a3a488c18e89e5077e031c01c814f0262339426440c79c6e04b444a40c1819a02e43e987cf015e0dcc1e680b90fa602bc1b988770262033418e851d007202f49118b11029d02e661482be815f22840628505114202a6062841c814b00744ee408b8116200c41f408b86ee309203cc19d219e1d3c1ea82ff063a0d2c34340758c1a337c592406f818a033403782bf0f7a0f3403c80750a3625bc28e8515129618bc05480cb255a13244ae889512ea4b5471b88130fa613e411f87b080f301d403782bf0a3603144ae827b12e901d603782bf019a252c31787bd214d01be0628c2880d31ef4404844b0aa1017602e88811c81017602e8e0b067a3a1a02ec3531c61012e0258e9106923a72025c3530a8100ce1148874804f2c7c534401991163b3a002d2031eba085c74f40019142017400288d100d2009c7e180011fca1fbc0198f5f00321a5c037804a806700047f288d100d2009c7e187ef000a01746ab831b06321c4c0378fad00ea1dec03c844102ce5074019813b02ea14b46e2403382ce06842fc902b1096256c045826504ae2234098803280f310cc4ba884b01762c4203ac44300ea17e40ad88fb165a4c2203ac13b0b660744528406f877e1e5c52d402780ba11542288f5f1f5a0c6418d821504c6098412482551fbe37147738ea10d220124013816d0cd6211c51185a3081e07fa034c8d1000a017440380e080970bec50a4035898a01e43c7941c800b00147af8035009600147af80011fca14e408482c91b89012e00281d91ebd00d60818dfa800b039c0028ee7006a37140258fd7020a37ec08c8fdf0d220adc750866b00de017418d82611f5a01a49038851114a15bc3598fde80df017410a831a80970adc75080011fca03d478c805d1aae35640258dfb00de01d404f8bd31f9e036c685407589b6133c7ef8d111f9d01be750821504c2191c1fd8fad108e3b0c1a681e51c8a3f3c2678cce8097013c29c91ce806b00047f2805d1aae356408580fd1fae37ec06691bb12be1fac31e400580023f944ad8dc5000a1d8407e8dfa800b00047f2895b10d23712000c0011fae01d401a805d063a00140008fd704b2405201ac0011fae001415b80748003012c6e280011ebe153401a800500ba042445083d9014a01bc50e8a2508aa072c0e88fc313fe04ec8499429048613dc77385dd0c3a335c16688f1004a00a4824406f8002012c03780a59b8a3d7c084805d1f5a00640ba813b148e40ac00d406f800a1bdc12e88448097001400086f70096097c422404b8096013c00086f714ee2112025c00100de00147af805d00963b9c4418200809737ec7af8f190d9200d4002869300964342037c005056200140008f5f009726bc1004001800a000407382aa80033c640258005007602946e2803500ba095412c82411f5a0474773817500920b5c0ff8859105202bc09d806f00024e5c01484ab124a3f3a057c05d01fa37ec05382b70b0e039428083b2814b4ce40024035806a0854025c00500ba029201ac215000a3d7c01a8dc5047616147ef82b1146100d6002803b1ebe00d46fd82150dee) (ReplayFast.packedGroup 6 0x277c5e5896f23364ada022c197035622840229093028a31044b8902a81ff228408881ad0392041c535804512aa310203cc9390f7a01e4405404583aa000c08893bd18de1bcc0df861d11e240fc0228a6b03922d6c8d681b3027231cc2d088070f7a43fa022d3bd18de18742c786f316fe188c2fc89c1137e164c04380bf016e007c5ad8c1d01fe1abc6398157027201143b8842b122a1f9c2d088e30afe1ed43db86fd0eb6126a0eac11111de06fca14936109ea2d6a0dfc003022231bc66b84f9018a4e520a4c5f9114204440e9823f02b6424ca1487ff01a213dc52c8b31235a05ec0a4814512e22aec51c902f06da287c17981f9037e29fc40380071db106fe3778110837b40ac4258145037a25c484941bd941602dc33041b3a1262cc4068860102f506be0e58b6e83470744088c1af18c231c40d98c8f0346000c5b68c0d037e31343b881bd15fa424c0ad85f90ffe29f40968145007225c4448836d02f62e8c3a28110837b31c40d78c610366068c5b6816b037a272c53e41bf98e206cc0d78c610346217c5b641b3835e318463893c3037e2db20d7c1b316da06bc6478c71037f070c57e81c7003e29f20dec1cd18e106ce0d78c8f100e31c461583f3035e323c3de83c707ba25b46268321064506be1e38c71035e29f40d98b6d032e036405b80bf106a2f2c1778c0c836731c49c48c71035e29f461585fb12aa31320d7cc7103661f7c0d783c70377424c88491ad028a25c431a41b3838e2db20d7cc71039a2bf20d1d3890006323c20c8c2b038e29f406280d9026e322c1fc83a107860c143728ba303be0aa20c4c0c9164d06160e98a0a8307074c531417d98c20744573417b82f62284646417b82f62da4636818315f2164c0be418383a231b20bec1d314f105ee0e58c6c82f30bec5d841739eb636a42588f5882db0014767822f1ca1058e4b7920b096e155c135412b94920afa092cd5108ba34a208ec197037d041e2d48c7081ff17e40c44017900e005a061c06901b102662f489e8811705d42ad808b15e62c1422c86e50001022e2b3870880cf057483d406587e60eb47d24033809200ca001c003019a1fec00180650f7a48043eb8067033a444c3f1806f12d2433a033c2df233601ba032c0650b7e16f404583d90ff60fe4149816c80cb026403288030365019604c806500cd02663fd800320d24ac40ce87e30dd201bc04c894d1321026603790cf130625a2033c16d184901960de83d8800708fc001405f832e06ac892804b8072156a001c7fb00be1ef43eb92010cfe012c001885d0ec6280445388e7020e04ac17280d90bfd017e0dd808b00ce1fec00185f500ca012c04c805f0711019e02580030ff6071404c83a88097019c001804b0ff606ec04cc197035600e431885f500ca036405d87670ed21d8c98d88350ab6229c3e28a650d6a4392033c06706ea012c0dd40678006012c2fa87fb011605f402f81af02d9017e3b18767114e1ad4473849f0696415c3b78183087e11b419587f500b9012e3fd87bd0fae480433f862f0fbe31e400183d91d9a21741af80170ec604cc40286cf140231fc612890f11ce127c4a291b10aa622641ff83c7065e068c2058383023a31241908124800708fc00187fb10ba0d7c37b804b18f2320c6389201002e1b8c24b8c7e809708fc001835f10ba1ef431787fb2402005c36791b100ce012c60f81070022017c1bd406780061ef43fd80170c5e217490086cf236208fc1af8c1d020e00442d4805f832e4bb2025c7fb0006005c3de862f10ba480436791b106be08fc0258c23020e004491392ed032e2d82025c0030f7a1fec3eb875724021b8c11f93951759005e42e87bd24021f5c33f87630d9500463de87d710ba17e44b18132800f0f0ca0f40038ff6075400187c32562001c15a8932800f075400187fb256206740c28011000e20e43fd800320d21d9c0ea92b10dd621fc3b188a7033a0f543e1922501b213142c686870bf207bc6938d29094646a2008c1d500061fec15d92b0800f1fec0ea800320d21d9c3b188a706960f5434387fb03aa000c958819d0309000e0ea87fb0006001c3ee87d70dd61efc35e87a9077e10f40ea808b0006001c3fd87d70f7e1f7437586bd0f52267c1ec801123360a82008c003000e1fec3eb87bf03aa1f7437586bd0f520efc2268016800f000c04581d507b21fec3b38763114e195402584c50b1a0044003894d08a61714248896d0406005e429805f0846497a003c01100961634262800303aa1d9c3fd8763114e1adc3bc808b07b21e741df899f019202ec00b8535057a001c30c8b2b08da1f2c1dc401782e61ebc0eb4011800600441df843c80231fec00181d50ece1d8c453804b06961adc32a894d087a081c993832f002e004404c826f056e09c2025c1d501b1001e7f7873b1ecd000e0ea800301b21632001c7fb0fea1fec0ea808b1072019c0f0800723021b0434e80ff10fe19441ec804b126241f491181630f361e640bd8335000646846a5834719b5000e0bc800303b2030c76f821b1d2107660a480bb0ee505ee1ce8167072d058e32887fb0116460407f887f0d821a74025907d07b2334c3eb906f0aee18443d2817b234204bc976404ba30205cc4b688c100961f5c1a787a51169012e0b983630f361e640b1804b19720e32003c0070572144c15d87dd0fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2984003813b0eba06b2003c8a100561ef4403885d138609ec00b877700221f5c1b086250662000c00383c30f3646b43528a1b0b724ccc203402b81c222840328a67029200ac46981cb140d00ae0a4802b078617e405781ae82930194450815514cd01960d188a101c20524032850502761a6c0b140658292228407088d3087e01940c28504829300ac1df81a301c2103459a88a10a0a0fcc0bd81af02ce40dc52089a1014e44540a48943027622b41d78468835f00ac1df877b114225d42fc93a11096052447d907d120a01dc52680ba82f700ac1df877b0346038420687b9166a074409d93bd0bf240ac05793a1231e212c27b8063003e24142ef861d05cd055633380e080cb22840bd80e0805700ac032843f114203840aa81cb140e281496a8185912a15b20aac0e11142019401581a314ba283c53385fb035d019645080e10a0a00ac07088d3075604ec0e880e114aa068c59a88a114ba299c0aa8892805700ac03280a18bf20f0405740658056028403284f68143059c3bd806d832e06140db406581c206bc09d802b02ce065c318877b114216640e884f3035606dc5338a251a0a028440e83f300da0c6c6d4402b835e00ac45080e10e860eb41848065078225d2032c77b12ea057c2448c93063617e468d83b11a3231dc4ea803f208e1b1a015c8a101c200ac09d85f9078202bc0328a88815f424c59882c91455019645080e106b61d0c03280af140d01962208064805722840b589751142038401581af07e606b20d7c8a10a0a03820d6c1d114cd00ae0b381970c6205ac3b484f70ef6228407081d1144a06ac81b84f30072117c8d3881d0142221448d801f00da36fc0158f0e834722840708a8f0cce068c0dd8a108347228454781cb01c1067e042801e830b065c2f581ab014e2a2a0c1c5eb0a6d05f624e801e82f729740e58a0482c7074452e4137a83a007a088c5ef003d041e08f82be81ff2b142ab85d281531b9c33884b7051502962d281aa81231644108892480db007c035806c803b284c0548505003a02440e581d105aa031417c8ad68123007450980a9271e141200eca13012202a428280a50122284c00e8c3101522a1c2824091803a284c05485050006072c0e8809105f22a1c56c40918ace140408380ff0c3e2a5c5a180bf0122007c6de815102221d5c8e44107a59e041a088c13901f203fc0a58107918a2a5a07fcb4505f22b6a07cc5dd123d007607c8553142602a4282800301b202fc05b8305003a2b740e18b47032e1c1c41a8bcb1ef103e62768553142602a428280030396074430f80bf016e03e446388c9119a23c466b91ed0b5e14a4068855b152e4d845a240a99426000c61287a701522cf406288c505f2307c45885e50ace47ac47888c9150e308427680f9a6aa0362054ca13184a1e9c00181c515a617e49b080bf184602a460f856701f23084048801f122239a43a08ff7027224f207cca13184a1e9c0e28ad326c2308c2ee80030152307c8f588ef119a4d1c2a740a9942602a2061c8cb0a561c64430409582c6138c00f4079812a007a022c0bb08dd007e0f18079020e4f0c00f810703ae01145058a9b0be603fa00fc01f01b101e600f80d9018601e45738045039a298a03cc1d701862d5400f8107008a17cca149093022208fc5ff8c5f01a203342ee8c5d23d623bc466919f02f603a40c1401f83ae041c02280790be6044407c8185003e041a07cc1070be604440619109086e076402240798186075c083807916aa2a6c0df935b033d01e602280c3020e03e40be8079020d030e08380c3022201e40d140c3808a200c3198137078e041c06180171386201c0d6817b0b1625b42ae8f9f04fa3de209bc1370347030c1e38625020d04de0228137034603144058106826f0f1c09b80c301b2164c6ba889515aa3c0c566413783ae030c0228b4d026e04440d781d10b262b820d7c0c314b2079c09bc0c303ae2d3408380450be62b84199843717f230ec0f082c70379041e09b8045114206bc0ea8045026e074457f8593020e29fa061c1df008a030c09b88a1035f06bc08841df826e030c0ef885f18c506ce3e18917064e0efc24886410365077e09b80c303ae2dbc0ef81ef14fd077e0b38137008a077c60741ef9142079e083811083af075c02241df832e0f1c5e581bd85de03620d6c045061a0bec51c40c38186044402281d10359030e8ba80c30be601141de8045038617cc0ef8044835b45340228111039609ec54d4193900e004209bc1d5008a07440d6813703260be459f419395aa04de0d68045100204dc0de8ae71536065c0d580390272041c13b80b7018a231406c883515ee064c47f41bd83ce04dc3ef8045020e06f40f788950b2610fc2b68b4c83df04dc3ef8a0b037a234a0f3c045026e2d540ecd1ad0dea060a0a4cb11109504de02288a1029208fc088819d03a2072c0e981d9167e282c0de892901b2031409b8b4d16d60c141fc88b10742104c2ee84691156141a0a4c04510be05240f188a1022201144e581d30275078e02288a1034507860e68a5883bf071c09d41d9808a2a6c0ebc1cb03ab228408841bf834601120cfc045033e1aaa0d9c5b5206906b60e58044833f070c022410783a6011207fc1d302210116450811101fe2d6c0cb804515d6073c53580c501b2004c38389cb18d64e543728161033e) (ReplayFast.packedGroup 6 0x4ea02ac8a101060b0c0f682b70b1a13147ad4053800a014400380310a624544a03809f0282014c07789750c563ee42f789a502f60adc1088171012e05243c7805482f70b843c780971aa633bc10e8cd482e33d740818df8829308e41138ece80ab3eac7a382231db901460288149013d014601880510106181464d81ab0ca602ac05d831d057d01463c6879f0062026c02880551bb2273a0b6c22513461eea093c007063610b208dc7a1205d03b6003830b063610b47ae871901da48ec7b040ed8e6236a41148ece81c7354c3988d1c80cf001400080c70bf2019c81587310d62007c071812309ce138c1c8811b0cc9038e2fc81f11b5200ec11493d907223b3a063c121023e1cda033c5f9000a370c815818f00ce00ec6aa8d53058607cc15b864d1eba3a9423d40679aaa354c0f883690246019c9418e06800b03b40718005085a001c09380c70cee146c0aac0d9063e22da063c0ed01c600142168007024e146c2a6898f0dc61fec0f880bf016e036418f87cf084222dc0a1801f018e4e0c406815502da0c146d4816f896a3d620b6c01f17322e7c5ce85090de622c44754155885a001c06c83391eb9031e2fc80ed01c600142168007024e18e428d898f03e2002406c831f08421f4c4db90250f461a1c0638aa8828715e48ed85cd1291038e0028cbb0246038c07b801281c732ec09182bb018a038c06f4005800a255c15d4005931e050c0029151013e014c0a086370293136c26e9407006203bc31d89748283501c003803101de0502002c0c50242050c4c780d90012409c07b80e30f9e22dc33b800502920c145578b15101a07145cf41498242347c074801f00fe1fc404e849d2361001606c8005060207dc7674143810e22840769093131e001c09981631a3e37a40898105125a3d6a089c0051ce234746f48f5d1d9e041411981431eb503b608980ed1976263c0a4853103e250340ee4149822603b465d898f02aa058c68e814902de3d74407923b02d905be33b92d10bee491c2ea815912e1058e185800682ab07c40ee80592056490a0a4cd1f1a3a39c40278a771eba08cc0b68143849e3d1a089c0ed000e029c0898531009e228459781328277194c0d541338e6a142a089c0ed1976001c053898f022642b428e803d0b0e0ad409981410fa64b32099c5910c62065c0d58147112200d2089c0ed1976001c053898f0226331c28d8133056a04ec0848ca10f9e050c0cb93250069050e00388a10a16074c36e41418282149a09dc1130a3604cc15a80ed198e32ec4c78e711b523d640f2884d106e3474738851b014e1f4c3e7813b03524a64299803482773d8c7ac80291c4a4b840b78359028504ce0768cbb000e28ec50b80390fa606ac2d692e1032e2e740e38b1a822703b465d8007014e044c0668a17024b19b47ad4113800e044c00f84e30266138424e84a101e21e842778937024904ce00385ef0bee04962ac86070dba3d6a089c173021f043c0848dc081db044c08b80ed003e1db41359027201d03b608b8113024a138c33b80c501d9049608b80f78d021474076c0d901c622da074cf5b1eba12bc7ac40e183922bca05ac19b007606744d840b18e3e1c647ae40899b8e3f4425a8fe080cb3d642888f6e8027138c135801e801302dc06280bf01b218c46bd819700ca13a42ad846f0e0e004c07481150b2e06ac00480b10112396485a89610c9a1c5c17540b1832e004c0988597073e1c1c05b80bf106a18c406280d92336038c8568035012a46c48c0801d116a1e9406340898b2e18c405a8089057d019605b80bf0ab604540748013032e18c406280d90f7a13240d591b112c202d201ac2bf016a1c1200dc44307dd001e450800700ca03340ce81ab016240d437586f1056a0aec15e90cf114604c40c4801b11821dfc21a8379071e169c0708d47094e238416d92ed0bf212248179411071a0fd452984c51a4d006e0328007016240d415d9069019a006c07b80ed026617446638d47006a0492076c0ed0bf225d2099c065000e06740d580b1206a0ad4867813103121f0c37580cd01ee46a425280ed0de221fc2ec815d12e903de0328007016240d40ce82b52762433a076c065000e06740d580b1206a0ad48678131031202ec066803910be261407691db195502c603280bb000e06740d580390f8603dc8678d3d050e0ab400d88070ec61d9c43f87970f2a19046a3813306ba2614058839909e629940b84133918210c42cb820881ef001c0ce81ab06ce03dc21a80e106f201944608131031202ec066876925da17e4588902f28220c6c1fa80550b1a13146a38d27071903de00380651146240415a92b101ee006a032c31900c903de3cb8f4880cb001c0ce806503560f4c4c687c3005501960039035033a06ac3e180f70c620c0c48984f706321f8c03240f7800e228400d9035031606740d587c301ee04cc48985c90b2a13cc35e8ab48267001c81a801b114203dc18c8d47078625d207bc0070f8606740d589d9142e0c741e684770a2a14141fc8d1d1a3e186a032c94b158626e4224402b99c60afc2a489c88037001c07083e501ed00460d592c50b861812003c02b0eba001c523801b04f623da003c02b10ba201c3de87d702661a8c3b187770eba0d7c76680070c5e14141f98a69002204ec47b868703a23e8c19140118bf244042ec40078056)) (q (ReplayFast.packedGroup 6 0x1d2027c25904ae013600c804d1442013c258829f1e4d00ee01d80c50116007c08f80ab01ea00644b287db27ca014c4b287930fb1022e18c80c50a9a043c003811f01160c7c089408b8a9a043c003811f024a006408a80b7017e417c001812702021d7c24e90390a8a265c30a86170dce1f6c0d5808b209a1ccc3d084e2824f1a2c3fb4125934621f2089c8b701be350a080c113024a0fe40808b22824b15742a98c788227044c1fc8c750ace31fa089c1011861043e07d831882170a847e38e9906863e3a081c5d922823752080c567185903fe4eb8c851906311c63e8ced180d039657881cf1905031e09880c70f5a24643a840cf851204240818d708197032c08480fd1bdd032e6bb81031b61031e2f58ab0816b042407e8df08163012422083a2815317dc00f409f81b2001a047c4d7047a271c1158d8a811306741f840679b420a7c033407389c6007c5648067054e195a033c9cd1fe5014e02984b7095e361c1538dce80a7013c153871d1d7d013e6ee84b11ff1013625b84af1b9e0a7c6cf40498092109406740498cb2023c06740339292007a014c7692069006600c80330052268c0334029806600640148067049a0c52014c019009a03d4044804f005219c4091809e8053006402680f50112013c3738033000219ec0148573009212c44dd88bb10561534085800700e60854029409f86320062027c677009d022601980890025013600c803300ce006418c8019024601343f18001013e371c38e8dc0813f013400c812300a61f8c0008215006602a404f871d1f95027e0148001022a048c07d8263049a1c747718df700920b8c04f40a98032045409180331fa23f646fe804700a6085413187e31f5e27bc00040a78cee01bc20a404d809a022400c83190066004c33b8050813f3b8c7d4923f02ea28f2029c0530c7e002a044c8d70031013602680190ac6235c000829d0e3a3c52026cea3009a006404488d70ce1022638e8000809b00cc6c28019009a019e46b8012809b019c0268e9c80cf19dc0338de1022a027a033c10100a2001a027c06f140100ce00c8319007a019c019804f018a443483f86850fb61ef4004869520be002c4328004809f0314246403380ce0064019801f016e166c6dc87db12ca031409189ab015100ce033800108fe417c4629361009d006600c803300cf1474340841480ab139400f4033803200cc028867700aa002c00987cf018a02dc05f80670286007a033c0190066014433b868301961f8c07f80c724160a540334055803200cc0288677002619fc341818b204e02dc315905f264245542bd801f0e1a044c0658089255a1c941ed920a80a303140aa4033800e01540038033060e3d6400c804d1eba39c46d481f10a36062c45b867f1ec601442c3803909e23892028c007014e10b2026c51b0cee1052019d19b003300cc003842d0146013405a8019144e000402887610161038e1838006816b00cc0038d1d02122222026c033000e0c1c68f4019814600cc0038001016a038c21681091cb23b3c777803301462484280805101ca001c065810f003e006416b857d1ec21fcc02640b58146014401993ab0a1e02d2087c307068101460198055000d00ce0878051018a00cc3a58e590025043e0288001021e001435f873681c736a414c8d9c8067007c55e813d006612dc4d5836a80a3049c00080c50e0e0144027c6e5009d014606280010b06007c028812501621d2c32280e280a30524509404f80a2013c38441499cb2251a093c127000a02fc05b81418ee60db2071c0e30195049e450800a824b0afc00086450161046e08d800a80672af4000803302e5044e6508d4d096a354a087d1b5001502d695680ab016a2432076c81f0fb5038e14c87311e2d02c60588f610e623f8201dc03b016e27b2065cda902de3d72063cf17096a3c4a04fc10b000d01460288b0481372b2c0e28b3680cf12d474d4055821e0492019c13d054612c474d4005901a00cc0298007000a00be3038b9f039a2aca002c053000e00bc0028001061603b43d0816d0d3e248c093403380a6001c01780050002228401986dd0bf240ac0c7805502664b54076811b0f421e4c64d83a480ab18c4849899d126e029c329831b1a3a38fa019c053000e05ac017857100aa140406680cb017a0c7450b842d1eb636a4072836f0ee63d6402c8ecf0066046c7ae405580a600bc00280010bf2063c02a8631212626740ad8937014e0c6c329811b01c638fa02ac053000e07240e988a1005e001400081330a8603b406480bb0ee6046a029c005000200bc06280d90012014c05b80bf0dca019c02a8b1680cf019c002800101b21b9401780c50012014c05b80bf039601545cc4067800a000406c86e5005e03140048053114202dc05f8ba500ab1dcc08d806680a71b940298709101a2c12029c04f101a01463aa8c78809f18cc028402f800a013c017405183a20dea027c00113d6031a017c31b005e22840028051000e0afc027813302c618dc68f84ad0225013e0178005057e02ac02985f900a20004849815b12e229940278737028a061c3c784ba805f014c450800500a2001c000802f00aa04cc318909302b6029c4b88a6525a2013c39b8653030e17dc263890280ab058c01780530062015404d864906de204445080971476280c0ed909325c2283204bc6050176) (ReplayFast.packedGroup 6 0x33408640f183a6028605080f9172a03c457483c3032503e601b8c5901f200dc62c80fb0142424c88486c501a2101461e8c0103f200140668c6516620ba463340fd82fa029a050cc59006e03ec62c80370142234c07c40a181e2028457440fb838e2d5a07cc1cd15d103c6078803681ef02cc062407b909601ec07ac0b30ca503ce40390aa81e3073462c40ef803e4b6c05140ed82fa1512074c0fb10dd039e07d858681c703ec2c440df81f603c206ec0fb01e5024607d831a800f0244003408b8116001a03dc07b000d0026004800681b7052c4c540d9834a46b2062c3c3162102c60588d3c8183002421440bf919e3d9205ec61d01f1014e01e805281730c3442d40b7800a16d2059c005017502c600281a6815b001437840ab8956123200fc4e7003d029e26f801e8147138400f409d8906007a04cc4cd003d0256267801e812711fc00f40918af2007a046c4bf003d022e049801e810f120400f4085890a007a041c6b5003d01fe35d801e80ef132c00f407589b2007a039c083003d01be046801e80d3128400f4067893e007a032c5f5003d01462cc83d6809f001444f4043800a229a01bc005013d00c600280cc805b1afc00f402b80861a24048910d0e9600ac01681b90ed2446c24a803721421cfc01d87690f0e001401887c501b202ec41a8974807700142dd4031800a182c0184037800a44343b482bd206900b68868769005a1a243a5800510221ae43548031857a1f6a016d10d0e961a242f480050ed2227c3d6402ba21a19243a54011802200dc00285fd010600ac0a28b268057004401b85fd010604fa008c011006e00b483f8685091a130c269864f0c9a0c4c01587db0062053c0978dd90c7625d43ed87bd0c2a40d438784091652376a018c011006e00b483f8685257100b688d8005017600dc0a389710ab600ac3c389748057001406c402786fe0df2008c86d0986133c01b8325241e1da400880270bd2026482e4027800a009c3ea83a7217602ec39c40278bd2417400286f10dd60f140498085074e2a040978188803321dc0568db48023001437885e90dd61da44a74005807600640518019138600ec00889af103e1f6c81a8177000a122446982ec800b00ec00c881f0fb605dc3a69035002200c40028007004e36e42c38989134a488c255886504b6259c8d3833701ba00b41838064804f006447280bd007600140088027101a25d40188007235a03bc296898d00a2096c3a690a10bfe0c1c0da4027807600ac00cc011000a001c01d80190e160f6c28d8515004e013c9568a651a4e0414658404f8a36001c9238d29020a32ca013c00501c5006600880190c4e01ba00cc0110c4e00140088031146618140d5803b079a1f3c02740119142004401d80030032124c51480db004e34543e187d70cfe07a420a40198022001401d801900ce1f8c03740678fc61054340867700cd006600c80110076152415f8ce30322004401d82bf19c6152400c87c301650066008803b00321f043e7812a80330044002803b00320f6c0538068803300640038549057e338c55e812b015625ac94c890d026a04240cb875925aa0d4c49340698022001401d83db199601bc4a59367007a019e96380948023006400280070076019c9d5892100ea039c084801080cf019c280892f00320014003803b233642d472c82c31b72207c073866311b61f6c28f80690afa007c25a810900c901a63ed87bd0c1600ec3a682150032236c89980e716020014003806901ba01dc0848065096a265400f88b90b5647142fa8b8912161e3c08185ff0d660cfc3478f4080d30d5c183867900c9019e0558965233603b2015c7d90fba1f043e1881f0255004607e80c0800b00ec0028011057e2394015898d0fb61ef43df907d057e002417687e905861dec1df937480a326344328a028057001401d8011057e46440764011802204b40fe4011800a02ac4b287db007606a44c6802a800b02dc1f3818b018a22dc3408677233602fc01d8ccb1296482c02887cf00220484043896f0e7a25ec033801f20be024c03f80051152040429d809c80cf25bc90584af01d22f3c73a40518076013e24980359142000a008d19b0076062c06288b70d0219dc04a80191296332c05b8009002201a499092ad016100463e7919b0076062c06288b70d0200644db80090022201c91180b10d0e0222008c7cf233600ec0c580c5116e1a0433b8095136e00441b080171619004605f881b022e00640628035035600448888617257900d601d894b1996031405b80090352167c01a81f5009e005c058404f914602241c59006807700ec06283188077013c05589650076019c00c80510d161f6c18c8123103e1e4c3b4931b00e5019e08f874680a3013c05583e6809f00ec46b8319023e0314027818b01be055407b86830115013e18c80c5023e235c01d8671009e019c028408b803202e4271801f1b420a6c32b40758d061052033c125003e1d2c033801880a7146483f40519e563ff414f8fd4809f268c338404d8b96385a01dc08b003e00ec2b78006807700ec02686d5016e0a32026c04d0076022c00f804f0cee1a0408f801900a2014c2588eb105363c9a029cb21003101465608018809f014401d404da33600ee062808b003e00ec029874b009e266408f804c80a7007c08380190dce12c425b828b1356))) (q (q (ReplayFast.packedGroup 6 0x3243e58051011a04843f684f300d6019c02f8a83012602d415682b5139e0baa028c041032e06ac09c8005019200242b588a1000602c4059816b09e64bb406080e9022e073c0728c090c42178488a893b127e40fc48e80511abe460c03286ad01f902c60598591006e228488d85eb029a073c0e08b6302922a2c074806b832e06ac00280c901661fb41998631011a048405880670111016e13d87e4808300dc450804100b605a40aa405b80b64ef40b6405b808222840b085710006335c47788f1207e04bc02088a102c246b45989093027205bc068917f0c021d5c07981728083041445080030282074c0e68171000a0ccc059811501920be45989429212646b4092812b023e0514329897100b6052c011870302c60104366806b0f56056438987ef0301058e05480ee82830024082c141020a22840b141858d5a460a0b4c1cf02c105960e381cd085e2d1a097c1c902c9010602080aa81bb2b1c8d3915701b9039e09a8184807b00a401e80e68207062c08140a193c63292033c131200e22440504043808604bc03f808302d1010e02a883300ce1d9c3b18042830f3d2c2238f5a830b04ac014817d0065060600183c306da01e409a86ec82f705f4095403180623e5208bc031022d039e01880e6815700c4055412580620492053c031014d03be01880ee81ff00c407f405f8062017a0bbc0310c9502c601880b082eb00c48d84173806231ea0b8c031160905be0188c7482db00c44eb416580622d720b1c03116e505860188c7882b300c45d2415580622bb20a5c031182104be8c0812e8293051c1f640a18062196c3a991a8803b01940cf80690142007400f412380f2048a0a0c1c7006d01ee03d902a801f0034007413f8392073c54c40a1805a01a402a408981120282024c3c70091006e00d80a0824f06cc050410b878e254206cc0d9014103c61e38aa681d30f1c2eb40e3878e25b2067c3c70aed03361e3890881970f1c16e40b5a19e0282058c53d014102963bf80a0813b176c0504099a06a028204ac3c70e29024e05880a0811f0f94050408d8f860282043c7c9014102160ce80a080ef0f1c2204071878e10f202ec3c70875003e00780dc80af46842974053850e0282026c699066100460188010805f4ac4050402991420072013d3b105810076047809f009a007401794290265007604280e9009a024c043802b077e009c0ce81990352065c21d8329084e21c402e87970039009e0268085077e02ec01580e900ee02540468099013e02d4043809d0126014c2c8802701c618b44768a81106a06ac82689c3088600a4850846d0216118a013c0e30176015c1df8591000618b4299861b00e209b415682db15021ddc3c7878b0eea1f34005905d0be2009c21e80f080af20d402b407180b22aec556816100e1021605d804d01d2024c04e8591016a027c04c808d012a01dc015826f04e60ab4071862d0196029432a88ed0db2016455d86e100e2084c0b080851bb1029602680e9010e026403b80a5129d032e0d4911a80a70f0c08a9096809b014c067804d011e0522029c0530c9a02ec06680cb009a02d404f80e9011a1f6c89991710f7a06ac07186d70a96455c03840cf817600f407480950281032e3428052809b027c02680cd01c50136029804d1b210216065826f072a0e4c04240cb86fe0e14042c7cb097101360748631016a027c04c808d012a01dc01580530d0a0214065804d019e0e6441a87770f1e27e48b887910a960244556826e819f23544e189f8809b165c3078891009a15542a540cb8ef6059c0a540b581d2055405a80cb215a065c3168681011a01dc2c8809d21621f3c4f084fd10fe0e62065c0b501d2055431685170d02023c04f80950056014c15d8591027e41343e792990a66033c21680cb0ce60d549698126827f02d434085170fa621c205ad0ad057603a404e81550c5a145c047809f0006026404a807700560ad405a8533027e056455d8199028e27843e8905c82b309b405c8eff1efe36cc7408ed91f0e2a7444e4155813e145c07140b5800602d20a4c133013d050e45180a0825b04b4050408f842a027c0748099011a025403b802b02920c2c048808f193e050c6958ccd046a32720a4c21501d2026404a802b029222ba0a5cdd90fb50526048809e82870e1c99540e9813e050c06680e881f300f407c41438f0e031e01e80cd0155009e01380c6816b02d444d413f8a72038a015c031005504f695680a0826b00c4074412f8ec6020c021412786aa100a078c12701e104ae01880e2809f07ac0274127911e0f2c1e48f08824b15ac2b0841080af015c0384027804e0cb2091d17700a9008603780730041048642f80a081f7057407d411f91420334648411582ba045208bc0e901c601940be8398822b05640c44111822218ea078c3e90143228407880a082071aa40b240f181e2074407881cf020504260e78008814f029c008801e81e303c445080a081e3042407841138bc618cc001815108ea1d5c25e86ad0911036e2f691d701b504360598b2e821300dc0e981090062314a084c03703a618cc0c0942918ae18742ee90932212000c2b48cd711e240fc8d68139028a16844b88757205603cc21e40f1914203c2083c02d0a6103c60788ae4820b074c01b4103801207145a941018bf2115a07dc0690bb103c6078803681f3) (ReplayFast.packedGroup 6 0x4ac020803c80a700447e58fb7005605fc096404180a6177c02a806500b201041ab859c80cf006c01b4045800a04d403c804480831a84020401582f20052032c0c30081018e00a85b10081017e1b8804080bb1e0c00a405b8eca005202cd1610081015e3a0804080ab11d402040538c420102028c30d0029013e2b38040809b15ac0204049839a0052018c3ad002900ae1f98014800700dc0018031005600c4001817d009203ac00280c9235a052403280ef020e029a024c1970356000c07684fd009500ae088802a8063000c0be80a90062028c01ec06f00e6001404b40398c0a04ea018c003015205f401c8031014d00e600280bb0022036a001c015000600dc01c82f911424b4a001c017000500be00292cd241a1dac07c40038082005401b8039166215ac001802f00920fcc7e0402f80820054002856b061a050c01785e7055a3d9a017c041002a00140a180530ad60c340af83c1024e02440c34003808200dc002856b007222849de80c70bf22cc4001844300ee0f8c0af83c1011a00bc01e89cf013201342e385970c1e02844b88544809b18b472384fb027900f6046806700720f040af85f90c5a062c3e984eb014a431c08c803d00ad00be020808d00ce15ac02f88fd020600ba01cc4ef0082005401b804d032e00142b580b30356074c0e6816500720fb40a480ab02622c245688475011e3f2c15683f301690136277802a805b00b401b403d8b8e274a016c1c7002900ae00a81d3038e0734551401b83a6005600a8037003617e4015815b012203dc984402b803600ac45080ad006d006e4508015006e043c00d803d190e2bcc01689a6807b005401b810f003600f4028802d8082000c01b856b002a021c00b89c3100e453409582af01c63e7a015c05b010d00762cb8188802b00d40208015010e001400e862f0eba217400b87bd06be270c40386f70d9e0cc40268cff0dc605d435189730056159c01b812b1ade02547cf402b8082302463f8c83130e125c0458065003d007600d805d0082006c00a8c27003a00b457a93bd0786321423a874102a20d441ab88e900563e9a016c01b038a04245b2401d8036309c3198005005a007402781831909013e020802d00ca159c30f801b0bba335c478903f00aa013c3ab859d22fe3e24239813902462bd202ac01b07862bd40e780090e35013e0168065000a021c48c87ad009e0332022c135005a039a00ac01500aa016402280b900f6148c17b809a808b021c022805500ee1d74001810b080a217400b87bd1386201c07986cf0efa05d40bb807d017d01660208087008a015403b875d080a00546048b63032a016403d8af302a6210c00b8c7e80b30104043804500aa01dc2b5805880ab011400a801b0872015402ec8a1190d015602280150872002405c863300aa006c21c8063001101562db8054808b00140228ecd003600545d088a1190e021c60582f701e210945b28d21038a0a0457a4015802a02bc02e8ecc808b0324022405d80820054057875d05b2159c043805d001201663ae8003100e005c095805e802b021c00a805d00e200243ae80b9000601644038ed880b349d442e4015810e006c049820b00b2003400a809d1d9a047460584250195024e7668092815f006c6058ba103f2312a04ec0b90672027a049c0870036302c5d0807118960bdc20d8ed0811f010423a80410aca027c06382fd026a3db2043c087010a006c09688a1190e023c40380f306ce024a043c09d015e021c31780850316023c403801701e605d487a8092815f04b4002809f003619a4020809d0dc618cc001801b0012302c4c38c8116660142056c01b0cdd027602086330006159c00d809913861d5c3b48c8519ae23c481f917f027204b2031cb3100a3073c57a403d800a04fc04f4021826a05ea00dc0410036014401a80370ad6008401e8af111422bcc66b88ef16fe4454565403d80a2008401e88a115e500f6031803d028e05340288021006e006c0e4809d15322bbc0b381a107d9018e0288021006e018c54c88a101c1018e00d87df007a01c43e5403d804200dc02881ab0336065c54c81c915e61a9c01e91e280434ef402080370ad61f7c01a801b015a02cc05781c919ae23bc4798b7f1186448c010897916950086020902b1096018c0a28113004102be01b80ad0162010445080b30ad617e41e0902b109602bc0318139028a0314010867d026502c645080370fbe00d400d8c4912f2448c20f8b63128206540ab88170362035460440ad9142006c64181c9013a2d845988c7c813b010430f84ed0fc1019e05687670fb500ce09a81370255006e02088a1000a1f7c03393bd016604b4329809f022a04e42b580330e020274641806b003603148158b9f00c6180c039406b8082001404f856b16621c4c0958d6d00d5027602088a100ce4ef409680b30ca6001408a8139013e15ac01980030fbe07240588b611662027407f40b1808215ac66b874111ea02a40398069123a061400f40338082000c6048c07017a1d0423980a900e601a481780430f4200ca033c04100a2228457985670c3e2b2c3808003000a02cc096809f0192072454c812106662b7c202877106e232a457785dd02922bc202fc09101723de202ac0410ad604ac3898f74803f007c014805480a322840288005134e027a028c0b3000a05ac31881970356)) (q (ReplayFast.packedGroup 4 0x4ac3168b31168e00ac00580450f261e343d09099019e165407d4013803200040ae800d0022228409a802128520be4055802b0236004a00cc001001a019c4508019026a000c01080d90dfe01aa010c8a1026a000c000800d00ce2d1c5ba802f16ee02ac0204019800200340088069003200769de8162803300140008069002202a400f815d001a019c4508029025618b45988b47003a011404180430f2601fc010803f0f4200642ca803a804318b4046936b016e273a00ec8a10256040400280690152007c006815d031a06e401380050c5a01a4054801f01f604f41db853300c1000607a812d01ea2284033810d168e00440158001026a0072000c005016625fc4be8051009a000c0118f5b1c862dd406f80251bee062415682bb008e034c06b81291e2a000440c886724f1007600280a9051e0046008909312a646b2008c0050022032400e401180ce2284008920d16ee2d1c0268073010204d402a8b1d0062014a00ec00500ce2284008920d16ee2d1c028804d0c0a0074a02802116ea04ac0208079163a00c40488f4a804300e40af88a10c5a000c010813500ea1dec2ec4039800a019c4508b47169e00f43168003026a01cc03c806f163a181400e8039027a186c01587bd00b62de201cc4fd007100f600888a100ce2d1c9068b7716ea) (q (ReplayFast.packedGroup 3 0xc01492231542335c4778b7f152a445404281ab027200d402b801b000d00360048001005a018c54a400b806a0024000802d0eba005c1af89c315462a5454f8aa10dc6013c66b91f90029002601a88a1001600240cb86310002006c059833303562b44571804b01a2003458580710ee2017c02e808d160e09d4001853327320222006c0050192065c0d580090002005c1af80dc80170014450877b02ce002400580030066165c0cb80c9017622443f6400b82ce40dc004877b02ce065c000800f035601b4060814e800300b40004007800e000a000c005013e001403388a1002200040068019002602a4034801f003a) (ReplayFast.packedGroup 0 0x4024803680032284002802d001200040058aa5006a2a8c027800d153e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31708 : (runProg 6 (evenMask 217) (s31708,get4 s31708 0) p31708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h87 h90 h94 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3274,Z7837,(R u1 Z3 1)⟩,⟨Z960,Z4769,Z960,Z960⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5537 u87 87),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 Z2308 45),Z7189,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z175,Z3566,Z175,Z175⟩,⟨Z1067,Z4876,Z1067,Z1067⟩,⟨Z1771,(R Z5773 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7433,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3769,Z360,Z360⟩,⟨(R u56 Z1214 56),Z5029,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1943,(R Z6416 u94 94),Z1943,Z1943⟩,⟨(R u56 Z2796 56),Z7578,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z606,Z4236,Z606,Z606⟩,⟨Z1391,(R Z5329 u87 87),Z1391,Z1391⟩,⟨Z2090,Z6781,Z2090,Z2090⟩,⟨(R u107 Z3042 107),Z7682,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3337,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z995,Z4791,Z995,Z995⟩,⟨Z1586,(R (R Z5610 u90 90) u96 96),Z1586,Z1586⟩,⟨(R u45 Z2334 45),Z7227,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z193,Z3608,Z193,Z193⟩,⟨Z1106,Z4931,Z1106,Z1106⟩,⟨(R u107 Z1819 107),(R Z5994 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R Z7457 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3831,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1255,(R Z5208 u87 87),Z1255,Z1255⟩,⟨Z1996,Z6462,Z1996,Z1996⟩,⟨(R u56 Z2845 56),Z7608,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4404 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1413,(R Z5381 u96 96),Z1413,Z1413⟩,⟨Z2178,Z6812,Z2178,Z2178⟩,⟨(R u124 Z3096 124),Z7728,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,(R Z4821 u87 87),Z1016,Z1016⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5663 u96 96),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2486 u80 80),(R Z7257 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u70 Z285 70),Z3653,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1149,Z4959,Z1149,Z1149⟩,⟨Z1866,Z6196,Z1866,Z1866⟩,⟨(R Z2677 u120 120),Z7483,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z484 u14 14),Z3885,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1315,(R Z5239 u90 90),Z1315,Z1315⟩,⟨Z2041,Z6510,Z2041,Z2041⟩,⟨(R u56 Z2863 56),Z7640,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4555 u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u124 Z1449 124),Z5456,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2228 107),(R Z6850 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7770 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3519,Z139,Z139⟩,⟨Z1032,(R Z4849 u96 96),Z1032,Z1032⟩,⟨(R u16 Z1641 16),Z5720,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7416,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z328,Z3715,Z328,Z328⟩,⟨Z1166,Z4993,Z1166,Z1166⟩,⟨Z1885,Z6334,Z1885,Z1885⟩,⟨Z2731,(R Z7531 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),(R Z4084 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1361,(R Z5271 u96 96),Z1361,Z1361⟩,⟨(R u56 Z2059 56),(R Z6597 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7657 u94 94),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z904,Z4676,Z904,Z904⟩,⟨Z1506,Z5489,Z1506,Z1506⟩,⟨(R u43 Z2246 43),(R Z7073 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3232,(R Z7788 u94 94),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3293 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R Z4774 u96 96),Z982,Z982⟩,⟨Z1574,(R (R Z5546 u87 87) u96 96),Z1574,Z1574⟩,⟨(R u45 Z2312 45),(R Z7193 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z179,Z3575,Z179,Z179⟩,⟨(R (R Z1089 u81 81) u87 87),Z4884,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1775,Z5789,Z1775,Z1775⟩,⟨(R u113 Z2558 113),Z7438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3797,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1219 56),Z5042,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1966 u6 6),Z6428,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2827,Z7587,Z2827,Z2827⟩⟩,⟨⟨(R Z613 u80 80),Z4328,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,(R (R Z5342 u90 90) u96 96),Z1395,Z1395⟩,⟨(R Z2099 u120 120),Z6787,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z3080 124),(R Z7688 u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z4802,Z999,Z999⟩,⟨Z1590,(R Z5617 u90 90),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7234,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3617,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1121 u6 6),(R Z4939 u90 90),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7462,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5212 u96 96),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2018,Z6472,Z2018,Z2018⟩,⟨(R u56 Z2849 56),Z7614,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4452 u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1418,Z5411,Z1418,Z1418⟩,⟨(R Z2203 u110 110),(R Z6820 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z3100 124),(R Z7735 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1020,(R Z4829 u90 90),Z1020,Z1020⟩,⟨Z1627,(R Z5667 u96 96),Z1627,Z1627⟩,⟨(R u49 Z2499 49),(R Z7264 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3672,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1153,(R (R Z4966 u87 87) u90 90),Z1153,Z1153⟩,⟨Z1873,Z6298,Z1873,Z1873⟩,⟨(R u49 Z2694 49),(R Z7492 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3984,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1319,Z5247,Z1319,Z1319⟩,⟨Z2047,Z6540,Z2047,Z2047⟩,⟨Z2893,Z7644,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z786 16),(R Z4564 u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1467,(R Z5465 u96 96),Z1467,Z1467⟩,⟨(R u107 Z2233 107),(R Z6855 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3147 109),(R Z7775 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z159,Z3525,Z159,Z159⟩,⟨Z1036,Z4858,Z1036,Z1036⟩,⟨Z1647,Z5746,Z1647,Z1647⟩,⟨(R u49 Z2525 49),Z7420,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,Z3733,Z335,Z335⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨Z1889,Z6348,Z1889,Z1889⟩,⟨(R u126 Z2768 126),(R Z7536 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4120,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1369,Z5278,Z1369,Z1369⟩,⟨Z2064,Z6630,Z2064,Z2064⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7663,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z908,(R Z4737 u87 87),Z908,Z908⟩,⟨(R Z1513 u94 94),(R (R Z5512 u87 87) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),(R Z7109 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,(R Z7793 u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),Z4783,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1578,(R Z5561 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z7203,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z185,Z3589,Z185,Z185⟩,⟨(R (R Z1094 u81 81) u87 87),Z4921,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1781,Z5818,Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z7447,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z376 u6 6),Z3810,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1239,(R Z5195 u90 90),Z1239,Z1239⟩,⟨Z1975,Z6442,Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7597 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4348,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1400,Z5358,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3087 124),(R Z7699 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨Z1594,(R Z5633 u90 90),Z1594,Z1594⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7240,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u70 Z1127 70),Z4946,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,Z6122,Z1850,Z1850⟩,⟨(R u56 Z2647 56),Z7469,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u81 81),(R (R Z5222 u87 87) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2025,Z6480,Z2025,Z2025⟩,⟨(R u56 Z2853 56),Z7622,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z750,Z4496,Z750,Z750⟩,⟨Z1427,(R (R Z5433 u90 90) u96 96),Z1427,Z1427⟩,⟨(R u43 Z2213 43),Z6827,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3104 124),(R Z7739 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,(R Z4833 u90 90),Z1024,Z1024⟩,⟨(R u16 Z1631 16),(R Z5708 u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2508 113),(R Z7402 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨Z1158,(R Z4974 u87 87),Z1158,Z1158⟩,⟨Z1877,Z6306,Z1877,Z1877⟩,⟨(R u113 Z2712 113),Z7504,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,⟨Z1323,Z5257,Z1323,Z1323⟩,⟨Z2051,(R Z6580 u94 94),Z2051,Z2051⟩,⟨(R u113 Z2934 113),Z7649,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4596,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1473,(R Z5472 u96 96),Z1473,Z1473⟩,⟨(R u107 Z2237 107),Z6866,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3189 126),(R Z7779 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z163,Z3539,Z163,Z163⟩,⟨Z1040,(R Z4862 u96 96),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5756 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7425 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z3759,Z348,Z348⟩,⟨(R u56 Z1205 56),(R Z5015 u96 96),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z1899 45),(R Z6368 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2778 126),Z7570,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z577 16),Z4208,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1381,Z5286,Z1381,Z1381⟩,⟨(R u56 Z2069 56),Z6733,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u43 Z3018 43),Z7673,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z932 u81 81),(R Z4741 u96 96),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1517 u94 94),(R (R Z5516 u87 87) u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7117,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3252,Z7807,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,Z4787,Z991,Z991⟩,⟨Z1582,(R Z5593 u90 90),Z1582,Z1582⟩,⟨(R u109 Z2327 109),(R Z7218 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z189,Z3599,Z189,Z189⟩,⟨Z1099,(R Z4927 u96 96),Z1099,Z1099⟩,⟨(R u43 Z1792 43),Z5976,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R Z7453 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,Z3823,Z385,Z385⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z5201,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u70 Z1982 70),Z6454,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u56 Z2841 56),(R Z7601 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4368,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1408,(R Z5374 u96 96),Z1408,Z1408⟩,⟨Z2155,Z6805,Z2155,Z2155⟩,⟨(R u124 Z3092 124),Z7706,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3418,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1007,(R Z4817 u87 87),Z1007,Z1007⟩,⟨Z1617,(R Z5653 u96 96),Z1617,Z1617⟩,⟨Z2478,(R Z7248 u94 94),Z2478,Z2478⟩⟩,⟨⟨(R u70 Z276 70),Z3639,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1134,Z4954,Z1134,Z1134⟩,⟨Z1858,Z6176,Z1858,Z1858⟩,⟨Z2664,Z7477,Z2664,Z2664⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1311,(R Z5230 u87 87),Z1311,Z1311⟩,⟨Z2032,Z6492,Z2032,Z2032⟩,⟨(R u56 Z2857 56),Z7629,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4532,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1437 u60 60),(R Z5444 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2224 43),Z6842,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),Z7754,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,Z4840,Z1028,Z1028⟩,⟨(R u16 Z1637 16),(R Z5712 u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2513 113),Z7411,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z320,Z3707,Z320,Z320⟩,⟨Z1162,(R Z4984 u90 90),Z1162,Z1162⟩,⟨Z1881,Z6320,Z1881,Z1881⟩,⟨(R u113 Z2719 113),Z7511,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4032,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1327,Z5267,Z1327,Z1327⟩,⟨(R u56 Z2055 56),(R Z6588 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2956,(R Z7653 u94 94),Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4632,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,Z5476,Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6872,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7784 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z167,Z3545,Z167,Z167⟩,⟨Z1057,Z4869,Z1057,Z1057⟩,⟨Z1754,(R Z5763 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7429,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3763,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1209,Z5022,Z1209,Z1209⟩,⟨(R u109 Z1925 109),Z6404,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2790 56),Z7574,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z593,Z4228,Z593,Z593⟩,⟨Z1387,Z5306,Z1387,Z1387⟩,⟨Z2082,Z6747,Z2082,Z2082⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7677,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z941,Z4745,Z941,Z941⟩,⟨Z1530,(R Z5523 u87 87),Z1530,Z1530⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7140 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3263,Z7823,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u56 Z3284 56),Z7843,(R u1 Z4 1)⟩,⟨Z962,(R Z4771 u90 90),Z962,Z962⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5541 u87 87),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2309 45),Z7190,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3569,Z176,Z176⟩,⟨Z1068,Z4877,Z1068,Z1068⟩,⟨Z1772,(R Z5774 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7434,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3773,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1215,Z5030,Z1215,Z1215⟩,⟨Z1955,Z6418,Z1955,Z1955⟩,⟨(R u56 Z2797 56),(R Z7579 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z607,Z4252,Z607,Z607⟩,⟨Z1392,(R (R Z5330 u87 87) u96 96),Z1392,Z1392⟩,⟨Z2093,Z6783,Z2093,Z2093⟩,⟨(R u107 Z3044 107),Z7683,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z996,Z4793,Z996,Z996⟩,⟨Z1587,(R (R Z5611 u90 90) u96 96),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7228,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3610,Z194,Z194⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨(R u107 Z1827 107),Z6005,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7458 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3842,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1258,(R Z5209 u90 90),Z1258,Z1258⟩,⟨Z2003,Z6464,Z2003,Z2003⟩,⟨(R u56 Z2846 56),Z7611,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4432 u90 90) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1414,Z5385,Z1414,Z1414⟩,⟨Z2197,Z6813,Z2197,Z2197⟩,⟨(R u124 Z3097 124),Z7732,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,(R Z4826 u90 90),Z1017,Z1017⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5664 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2490 49),(R Z7259 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3654,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1150,Z4960,Z1150,Z1150⟩,⟨Z1867,(R Z6198 u94 94),Z1867,Z1867⟩,⟨Z2681,Z7484,Z2681,Z2681⟩⟩,⟨⟨(R Z485 u14 14),Z3886,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1316,(R Z5240 u90 90),Z1316,Z1316⟩,⟨Z2043,Z6528,Z2043,Z2043⟩,⟨(R u56 Z2864 56),Z7641,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4556 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u124 Z1459 124),Z5457,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2229 107),(R Z6851 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7772 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,⟨Z1033,Z4850,Z1033,Z1033⟩,⟨(R u16 Z1642 16),Z5724,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,Z7417,Z2522,Z2522⟩⟩,⟨⟨Z330,Z3716,Z330,Z330⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨Z1886,Z6336,Z1886,Z1886⟩,⟨Z2734,(R Z7533 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z554 107),Z4096,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,(R Z5272 u96 96),Z1362,Z1362⟩,⟨Z2060,(R Z6598 u94 94),Z2060,Z2060⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7658 u94 94),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z905,Z4708,Z905,Z905⟩,⟨Z1507,Z5494,Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z7086 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3234,(R Z7790 u94 94),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3296 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z983 u81 81) u87 87),Z4775,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1575,(R (R Z5550 u87 87) u96 96),Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z7194,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z181,Z3579,Z181,Z181⟩,⟨(R (R Z1090 u81 81) u87 87),Z4889,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1778,Z5791,Z1778,Z1778⟩,⟨Z2574,Z7442,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z371 16),Z3799,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1220 56),Z5050,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z1967 u6 6),Z6430,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2830,(R Z7588 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z614 u80 80),(R Z4329 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1397,(R Z5343 u90 90),Z1397,Z1397⟩,⟨(R Z2100 u120 120),Z6788,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z3082 124),Z7693,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,(R Z4803 u96 96),Z1000,Z1000⟩,⟨Z1591,(R Z5620 u90 90),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7236,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3618,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1122,Z4940,Z1122,Z1122⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨Z2626,Z7464,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5216,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2020,Z6474,Z2020,Z2020⟩,⟨(R u56 Z2850 56),Z7618,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4468 u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1419,(R Z5420 u87 87),Z1419,Z1419⟩,⟨(R Z2204 u110 110),Z6823,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 Z3101 124),(R Z7736 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,(R Z4830 u90 90),Z1021,Z1021⟩,⟨(R u16 Z1628 16),(R Z5671 u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),Z7281,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3675,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1154,(R (R Z4969 u87 87) u96 96),Z1154,Z1154⟩,⟨Z1874,Z6300,Z1874,Z1874⟩,⟨(R u49 Z2700 49),Z7501,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3992,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1320,(R Z5248 u96 96),Z1320,Z1320⟩,⟨Z2048,Z6546,Z2048,Z2048⟩,⟨(R u49 Z2898 49),Z7646,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4568 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1468,(R Z5466 u96 96),Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z6857,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3150 109),(R Z7776 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z160,Z3531,Z160,Z160⟩,⟨Z1037,(R Z4859 u96 96),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5753 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z7422,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,Z3735,Z341,Z341⟩,⟨Z1201,(R Z5012 u96 96),Z1201,Z1201⟩,⟨Z1890,Z6350,Z1890,Z1890⟩,⟨(R u126 Z2769 126),(R Z7538 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z565,Z4196,Z565,Z565⟩,⟨Z1374,Z5279,Z1374,Z1374⟩,⟨(R u56 Z2065 56),Z6654,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z2989 126),Z7664,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z922,(R Z4738 u90 90),Z922,Z922⟩,⟨(R Z1514 u94 94),(R (R Z5513 u87 87) u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7110,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3242,(R Z7795 u94 94),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z4784,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1579,(R Z5567 u87 87),Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z7215,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z186,Z3591,Z186,Z186⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z7448,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3813,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1248 u87 87) u96 96),Z5197,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u70 Z1976 70),Z6446,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7598 u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z618,Z4349,Z618,Z618⟩,⟨Z1401,Z5364,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3089 124),(R Z7701 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,Z4812,Z1004,Z1004⟩,⟨Z1610,(R Z5638 u90 90),Z1610,Z1610⟩,⟨Z2435,Z7242,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,Z4947,Z1128,Z1128⟩,⟨Z1851,Z6124,Z1851,Z1851⟩,⟨(R Z2652 u60 60),Z7470,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1308,(R Z5223 u87 87),Z1308,Z1308⟩,⟨Z2026,Z6482,Z2026,Z2026⟩,⟨(R u56 Z2854 56),Z7623,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z764,(R Z4516 u96 96),Z764,Z764⟩,⟨Z1430,(R Z5435 u90 90),Z1430,Z1430⟩,⟨(R u43 Z2214 43),Z6828,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z7740 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R Z4837 u90 90),Z1025,Z1025⟩,⟨Z1632,(R Z5709 u96 96),Z1632,Z1632⟩,⟨(R u113 Z2509 113),Z7405,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z304,Z3684,Z304,Z304⟩,⟨Z1159,(R (R Z4981 u90 90) u96 96),Z1159,Z1159⟩,⟨Z1878,Z6308,Z1878,Z1878⟩,⟨(R u113 Z2713 113),Z7506,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4012 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1324,(R Z5258 u96 96),Z1324,Z1324⟩,⟨(R u56 Z2052 56),(R Z6582 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2937 113),Z7650,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z797 16),Z4604,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1487,Z5473,Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z6869,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3195 126),(R Z7781 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z164,Z3540,Z164,Z164⟩,⟨Z1041,(R Z4863 u96 96),Z1041,Z1041⟩,⟨Z1731,(R Z5760 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z7426,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3760,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1206,(R Z5016 u96 96),Z1206,Z1206⟩,⟨(R u45 Z1904 45),Z6378,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u126 Z2780 126),Z7571,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z579,Z4212,Z579,Z579⟩,⟨Z1382,Z5287,Z1382,Z1382⟩,⟨Z2076,(R Z6739 u94 94),Z2076,Z2076⟩,⟨(R u43 Z3019 43),Z7674,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z4742,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1520,(R (R Z5520 u87 87) u90 90),Z1520,Z1520⟩,⟨(R u107 Z2275 107),Z7125,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3258,Z7819,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,Z4788,Z992,Z992⟩,⟨Z1583,(R Z5603 u90 90),Z1583,Z1583⟩,⟨(R (R u109 Z2328 109) u110 110),Z7221,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z190,Z3601,Z190,Z190⟩,⟨Z1100,Z4928,Z1100,Z1100⟩,⟨Z1807,Z5978,Z1807,Z1807⟩,⟨(R u113 Z2603 113),(R Z7454 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z5202,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u70 Z1985 70),Z6456,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2842 56),(R Z7602 u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4372 u87 87) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1409,(R Z5375 u96 96),Z1409,Z1409⟩,⟨Z2175,Z6806,Z2175,Z2175⟩,⟨(R u124 Z3093 124),Z7710,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3432,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1008,(R Z4818 u87 87),Z1008,Z1008⟩,⟨(R (R Z1619 u87 87) u96 96),Z5654,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7251,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3641,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1137 70),Z4955,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,Z6182,Z1862,Z1862⟩,⟨(R u124 Z2668 124),Z7478,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,⟨Z1312,(R Z5234 u87 87),Z1312,Z1312⟩,⟨Z2034,(R Z6498 u94 94),Z2034,Z2034⟩,⟨(R u56 Z2858 56),Z7633,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z774 u80 80),Z4536,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1439 u60 60),Z5446,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2225 43),Z6843,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3125 45),Z7757,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z4843,Z1029,Z1029⟩,⟨Z1638,(R Z5716 u96 96),Z1638,Z1638⟩,⟨(R u113 Z2515 113),Z7413,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3708,Z321,Z321⟩,⟨Z1163,(R Z4985 u90 90),Z1163,Z1163⟩,⟨Z1882,Z6326,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z7521,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4056,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1328,(R Z5268 u96 96),Z1328,Z1328⟩,⟨Z2056,(R Z6590 u94 94),Z2056,Z2056⟩,⟨Z2966,(R Z7654 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1503,Z5481,Z1503,Z1503⟩,⟨Z2242,Z6873,Z2242,Z2242⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7785 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z172,Z3546,Z172,Z172⟩,⟨Z1063,Z4870,Z1063,Z1063⟩,⟨Z1755,(R Z5767 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨(R u56 Z1210 56),Z5023,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1930 109),Z6406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2791 56),Z7575,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z594,Z4232,Z594,Z594⟩,⟨Z1388,(R Z5317 u96 96),Z1388,Z1388⟩,⟨Z2084,Z6758,Z2084,Z2084⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7678,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z957,Z4746,Z957,Z957⟩,⟨(R Z1540 u14 14),(R Z5531 u87 87),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2299 45),(R Z7141 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3264,Z7828,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3287 u60 60) u62 62),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z4772,Z970,Z970⟩,⟨Z1572,(R (R Z5544 u87 87) u96 96),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z7191,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z177,Z3572,Z177,Z177⟩,⟨Z1076,Z4878,Z1076,Z1076⟩,⟨Z1773,(R Z5778 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2556 113),(R Z7435 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3774,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u56 Z1216 56),Z5031,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1964,Z6422,Z1964,Z1964⟩,⟨Z2807,Z7582,Z2807,Z2807⟩⟩,⟨⟨Z611,Z4256,Z611,Z611⟩,⟨Z1393,(R Z5335 u87 87),Z1393,Z1393⟩,⟨(R Z2096 u120 120),(R Z6784 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3045 107),Z7684,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z4794,Z997,Z997⟩,⟨Z1588,(R (R Z5612 u90 90) u96 96),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7229 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1110,Z4936,Z1110,Z1110⟩,⟨(R u107 Z1828 107),Z6006,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7459 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z398,Z3843,Z398,Z398⟩,⟨Z1267,Z5210,Z1267,Z1267⟩,⟨Z2006,Z6466,Z2006,Z2006⟩,⟨(R u56 Z2847 56),Z7612,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4444 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1415,Z5392,Z1415,Z1415⟩,⟨Z2201,Z6814,Z2201,Z2201⟩,⟨(R u124 Z3098 124),(R Z7733 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨Z1018,(R Z4827 u90 90),Z1018,Z1018⟩,⟨(R Z1624 u87 87),(R Z5665 u96 96),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2491 49),(R Z7261 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3656,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1151,Z4961,Z1151,Z1151⟩,⟨Z1869,(R Z6200 u94 94),Z1869,Z1869⟩,⟨(R u49 Z2682 49),Z7485,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3888,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1317,(R Z5241 u90 90),Z1317,Z1317⟩,⟨Z2044,Z6530,Z2044,Z2044⟩,⟨(R u56 Z2865 56),Z7642,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4560 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1460 u90 90) u96 96),Z5459,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2230 107),(R Z6852 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3143 109),(R Z7773 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z156,Z3522,Z156,Z156⟩,⟨Z1034,Z4853,Z1034,Z1034⟩,⟨(R u16 Z1644 16),Z5727,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2523 49),Z7418,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨Z1169,(R Z5002 u96 96),Z1169,Z1169⟩,⟨Z1887,Z6344,Z1887,Z1887⟩,⟨(R u56 Z2750 56),(R Z7534 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4100,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1365,(R Z5276 u96 96),Z1365,Z1365⟩,⟨(R u56 Z2061 56),(R Z6599 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z2978 126),(R Z7659 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z906,Z4734,Z906,Z906⟩,⟨Z1509,Z5502,Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z7095,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3235,(R Z7791 u94 94),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u124 Z3302 124) 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u81 81) u87 87),Z4778,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1576,(R Z5554 u87 87),Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z7196,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z182,Z3582,Z182,Z182⟩,⟨(R (R Z1091 u81 81) u87 87),Z4893,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1779,Z5797,Z1779,Z1779⟩,⟨Z2575,Z7443,Z2575,Z2575⟩⟩,⟨⟨Z372,Z3800,Z372,Z372⟩,⟨(R u56 Z1221 56),Z5193,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1969 u6 6),Z6434,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2834 u120 120),Z7593,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z615,(R Z4331 u96 96),Z615,Z615⟩,⟨Z1398,(R Z5347 u90 90),Z1398,Z1398⟩,⟨(R Z2101 u120 120),Z6789,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z3083 124),Z7695,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,Z4805,Z1001,Z1001⟩,⟨Z1592,(R Z5625 u90 90),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7238,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3619,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1124 70),Z4941,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1840,Z6014,Z1840,Z1840⟩,⟨Z2628,Z7466,Z2628,Z2628⟩⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,⟨(R (R Z1304 u81 81) u90 90),Z5217,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2021,Z6476,Z2021,Z2021⟩,⟨(R u56 Z2851 56),Z7619,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z724,(R Z4476 u96 96),Z724,Z724⟩,⟨Z1424,(R (R Z5421 u87 87) u96 96),Z1424,Z1424⟩,⟨(R Z2206 u110 110),Z6824,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u124 Z3102 124),(R Z7737 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1022,(R Z4831 u90 90),Z1022,Z1022⟩,⟨Z1629,Z5675,Z1629,Z1629⟩,⟨(R u113 Z2506 113),Z7288,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3680,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1155,(R Z4970 u87 87),Z1155,Z1155⟩,⟨Z1875,Z6302,Z1875,Z1875⟩,⟨Z2705,Z7502,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z503 78),(R Z3996 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1321,Z5249,Z1321,Z1321⟩,⟨Z2049,(R Z6574 u94 94),Z2049,Z2049⟩,⟨(R u49 Z2902 49),Z7647,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4572 u96 96),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1471,(R Z5467 u96 96),Z1471,Z1471⟩,⟨(R u107 Z2235 107),Z6863,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3151 109),(R Z7777 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z161,Z3536,Z161,Z161⟩,⟨Z1038,(R Z4860 u96 96),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5754 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7423,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z344,Z3756,Z344,Z344⟩,⟨Z1202,(R Z5013 u96 96),Z1202,Z1202⟩,⟨(R u45 Z1892 45),Z6354,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,Z7552,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z570 16),(R Z4200 u87 87),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1375,Z5280,Z1375,Z1375⟩,⟨(R u56 Z2066 56),Z6662,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2999,Z7667,Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z4739,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1515 u94 94),(R (R Z5514 u87 87) u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2272 107),Z7114,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3244,(R Z7796 u94 94),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R Z4785 u87 87),Z989,Z989⟩,⟨Z1580,(R Z5580 u87 87),Z1580,Z1580⟩,⟨(R u109 Z2325 109),Z7216,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z187,Z3596,Z187,Z187⟩,⟨Z1096,(R Z4923 u87 87),Z1096,Z1096⟩,⟨Z1784,Z5846,Z1784,Z1784⟩,⟨(R u49 Z2590 49),Z7449,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3817,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z5198 u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u70 Z1979 70),Z6448,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7599 u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4351,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1404,Z5368,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6800,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3090 124),(R Z7703 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3401,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z4813 u87 87) u90 90),Z1005,Z1005⟩,⟨Z1611,(R Z5642 u90 90),Z1611,Z1611⟩,⟨(R u16 Z2455 16),Z7244,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1131 70),(R Z4952 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1853,Z6160,Z1853,Z1853⟩,⟨(R u124 Z2662 124),Z7474,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,(R Z5224 u87 87),Z1309,Z1309⟩,⟨Z2028,Z6486,Z2028,Z2028⟩,⟨(R u56 Z2855 56),Z7627,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z767,Z4524,Z767,Z767⟩,⟨Z1434,(R Z5437 u90 90),Z1434,Z1434⟩,⟨(R u43 Z2222 43),Z6833,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3117 45),Z7742,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,Z4838,Z1026,Z1026⟩,⟨(R u16 Z1633 16),(R Z5710 u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2511 113),Z7406,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3686,Z308,Z308⟩,⟨Z1160,(R Z4982 u90 90),Z1160,Z1160⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z7507,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4024,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1325,Z5259,Z1325,Z1325⟩,⟨Z2053,(R Z6584 u94 94),Z2053,Z2053⟩,⟨Z2942,Z7651,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4624,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1488,Z5474,Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z6870,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7782 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z165,Z3542,Z165,Z165⟩,⟨Z1042,(R Z4867 u96 96),Z1042,Z1042⟩,⟨Z1742,(R Z5761 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2532 49),Z7427,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3761,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1207,(R Z5020 u96 96),Z1207,Z1207⟩,⟨(R u109 Z1918 109),Z6384,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2783 u120 120),Z7572,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4216 u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,Z5293,Z1383,Z1383⟩,⟨Z2079,Z6742,Z2079,Z2079⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7675,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z4743,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1521,(R Z5521 u87 87),Z1521,Z1521⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7127,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3260,Z7820,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R Z4789 u96 96),Z993,Z993⟩,⟨Z1584,(R (R Z5608 u90 90) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z7223,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z191,Z3602,Z191,Z191⟩,⟨Z1102,Z4929,Z1102,Z1102⟩,⟨(R u107 Z1815 107),Z5982,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7455 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z389,Z3829,Z389,Z389⟩,⟨(R (R Z1253 u96 96) u120 120),Z5203,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u70 Z1988 70),(R Z6458 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2843 56),(R Z7603 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4383 u87 87) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1410,(R Z5376 u96 96),Z1410,Z1410⟩,⟨Z2176,(R Z6809 u94 94),Z2176,Z2176⟩,⟨(R u124 Z3094 124),Z7711,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3433,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1009,(R Z4819 u87 87),Z1009,Z1009⟩,⟨(R (R Z1620 u87 87) u96 96),Z5658,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7253,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3649,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1140 70),(R Z4956 u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,Z6186,Z1863,Z1863⟩,⟨(R u124 Z2669 124),Z7479,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,⟨Z1313,(R (R Z5237 u90 90) u96 96),Z1313,Z1313⟩,⟨Z2035,(R Z6500 u94 94),Z2035,Z2035⟩,⟨(R u56 Z2859 56),(R Z7634 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z775 u80 80),Z4552,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1447,Z5449,Z1447,Z1447⟩,⟨(R u107 Z2226 107),Z6847,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7758,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,Z4844,Z1030,Z1030⟩,⟨(R u16 Z1639 16),Z5717,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2516 113),(R Z7414 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z323,Z3712,Z323,Z323⟩,⟨Z1164,(R Z4986 u90 90),Z1164,Z1164⟩,⟨Z1883,Z6328,Z1883,Z1883⟩,⟨(R u113 Z2725 113),(R Z7522 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4068 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1330,(R Z5269 u96 96),Z1330,Z1330⟩,⟨(R u56 Z2057 56),(R Z6594 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7655 u94 94),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨Z1504,Z5483,Z1504,Z1504⟩,⟨(R u43 Z2243 43),Z6874,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7786 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z173,Z3547,Z173,Z173⟩,⟨Z1064,Z4871,Z1064,Z1064⟩,⟨Z1756,(R Z5768 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7431,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3765,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1211 56),Z5024,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1931 109),Z6410,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2792 56),Z7576,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z599,Z4233,Z599,Z599⟩,⟨Z1389,Z5322,Z1389,Z1389⟩,⟨Z2086,Z6779,Z2086,Z2086⟩,⟨(R u107 Z3037 107),Z7679,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z958,Z4750,Z958,Z958⟩,⟨(R Z1541 u62 62),(R (R Z5532 u87 87) u96 96),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2300 45),(R Z7142 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u56 Z3272 56),Z7833,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R u124 Z3291 124) 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,Z4773,Z971,Z971⟩,⟨Z1573,(R (R Z5545 u87 87) u96 96),Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z7192,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3574,Z178,Z178⟩,⟨Z1077,Z4883,Z1077,Z1077⟩,⟨Z1774,(R Z5782 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2557 113),Z7436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,Z3794,Z363,Z363⟩,⟨(R u56 Z1217 56),Z5037,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1965 u6 6),Z6426,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2813,Z7586,Z2813,Z2813⟩⟩,⟨⟨(R Z612 u80 80),(R Z4276 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R Z5339 u87 87),Z1394,Z1394⟩,⟨(R Z2098 u120 120),Z6786,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z3079 124),Z7686,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z4801,Z998,Z998⟩,⟨Z1589,(R (R Z5616 u90 90) u96 96),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7232,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3614,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1113,Z4937,Z1113,Z1113⟩,⟨(R u107 Z1830 107),Z6007,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R Z7460 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3845,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,Z5211,Z1293,Z1293⟩,⟨Z2017,Z6470,Z2017,Z2017⟩,⟨(R u56 Z2848 56),Z7613,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4448 u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1416,Z5402,Z1416,Z1416⟩,⟨(R Z2202 u110 110),Z6819,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3099 124),(R Z7734 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z4828 u90 90) u96 96),Z1019,Z1019⟩,⟨Z1626,(R Z5666 u96 96),Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R Z7263 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3671,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1152,Z4965,Z1152,Z1152⟩,⟨Z1870,Z6296,Z1870,Z1870⟩,⟨(R u49 Z2688 49),Z7488,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3976,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1318,(R Z5242 u90 90),Z1318,Z1318⟩,⟨Z2046,(R Z6536 u94 94),Z2046,Z2046⟩,⟨(R u56 Z2866 56),(R Z7643 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4563 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1466,(R Z5464 u96 96),Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R Z6853 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3145 109),(R Z7774 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z158,Z3524,Z158,Z158⟩,⟨Z1035,Z4854,Z1035,Z1035⟩,⟨(R u16 Z1645 16),Z5733,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2524 49),Z7419,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z333,Z3722,Z333,Z333⟩,⟨Z1172,Z5003,Z1172,Z1172⟩,⟨Z1888,Z6346,Z1888,Z1888⟩,⟨(R Z2759 u62 62),(R Z7535 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4104,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1368,Z5277,Z1368,Z1368⟩,⟨(R u56 Z2063 56),(R Z6600 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7661,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z907,Z4736,Z907,Z907⟩,⟨Z1510,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R Z7098 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3236,(R Z7792 u94 94),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z985 u81 81) u87 87),Z4779,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1577,(R Z5558 u87 87),Z1577,Z1577⟩,⟨(R u109 Z2322 109),Z7200,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z184,Z3585,Z184,Z184⟩,⟨(R Z1093 u81 81),Z4897,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1780,Z5810,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z7444 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3809,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1222,(R Z5194 u87 87),Z1222,Z1222⟩,⟨(R u70 Z1973 70),Z6438,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R (R Z2835 u87 87) u120 120),Z7595,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4332 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1399,(R Z5353 u96 96),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6792,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3085 124),(R Z7697 u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,Z4807,Z1002,Z1002⟩,⟨Z1593,(R Z5627 u90 90),Z1593,Z1593⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7239 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,(R Z4942 u96 96),Z1125,Z1125⟩,⟨Z1849,Z6118,Z1849,Z1849⟩,⟨(R u56 Z2640 56),Z7468,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5221,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2022,Z6478,Z2022,Z2022⟩,⟨(R u56 Z2852 56),Z7621,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4488,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1425,(R Z5426 u87 87),Z1425,Z1425⟩,⟨(R u43 Z2212 43),Z6825,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3103 124),(R Z7738 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z4832 u90 90),Z1023,Z1023⟩,⟨Z1630,Z5701,Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z7399,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3682,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1156,(R Z4973 u87 87),Z1156,Z1156⟩,⟨Z1876,Z6304,Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R Z7503 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4000 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨Z2050,(R Z6578 u94 94),Z2050,Z2050⟩,⟨(R u113 Z2928 113),Z7648,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4588 u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1472,(R Z5468 u96 96),Z1472,Z1472⟩,⟨(R u107 Z2236 107),Z6865,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3186 126),(R Z7778 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨Z162,Z3538,Z162,Z162⟩,⟨Z1039,(R Z4861 u96 96),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5755 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z7424,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3758,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1203,(R Z5014 u96 96),Z1203,Z1203⟩,⟨(R u45 Z1898 45),(R Z6366 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2777 126),(R Z7569 u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4204 u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1377,Z5284,Z1377,Z1377⟩,⟨(R u56 Z2068 56),Z6670,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u43 Z3015 43),Z7669,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z4740,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1516 u94 94),(R (R Z5515 u87 87) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),Z7116,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3246,Z7803,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R Z4786 u90 90),Z990,Z990⟩,⟨Z1581,(R (R Z5588 u90 90) u96 96),Z1581,Z1581⟩,⟨(R u109 Z2326 109),Z7217,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z188,Z3598,Z188,Z188⟩,⟨Z1097,(R Z4924 u90 90),Z1097,Z1097⟩,⟨(R u43 Z1789 43),Z5972,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),Z7451,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3818,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5200,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1981,Z6450,Z1981,Z1981⟩,⟨(R Z2839 u87 87),(R Z7600 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4352,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1407,Z5372,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6801,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3091 124),(R Z7704 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z4816 u87 87) u96 96),Z1006,Z1006⟩,⟨Z1614,(R Z5646 u90 90),Z1614,Z1614⟩,⟨Z2456,Z7246,Z2456,Z2456⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3637,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1133 70),(R Z4953 u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1856,Z6174,Z1856,Z1856⟩,⟨(R u124 Z2663 124),Z7475,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1310,(R (R Z5225 u87 87) u96 96),Z1310,Z1310⟩,⟨Z2029,Z6490,Z2029,Z2029⟩,⟨(R u56 Z2856 56),Z7628,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z772 u80 80),Z4528,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1435 u60 60),(R Z5438 u90 90),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2223 43),(R Z6839 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3119 45),Z7748,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,(R Z4839 u96 96),Z1027,Z1027⟩,⟨Z1636,(R Z5711 u96 96),Z1636,Z1636⟩,⟨(R u113 Z2512 113),Z7410,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3688,Z310,Z310⟩,⟨Z1161,(R Z4983 u90 90),Z1161,Z1161⟩,⟨Z1880,(R Z6316 u94 94),Z1880,Z1880⟩,⟨(R u113 Z2718 113),Z7510,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4028,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1326,Z5263,Z1326,Z1326⟩,⟨Z2054,(R Z6586 u94 94),Z2054,Z2054⟩,⟨Z2946,(R Z7652 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,Z5475,Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6871,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7783 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z166,Z3543,Z166,Z166⟩,⟨Z1044,Z4868,Z1044,Z1044⟩,⟨Z1745,(R Z5762 u96 96),Z1745,Z1745⟩,⟨(R u113 Z2549 113),Z7428,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3762,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1208 56),Z5021,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z1924 109),Z6402,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,Z7573,Z2787,Z2787⟩⟩,⟨⟨Z589,Z4224,Z589,Z589⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨Z2080,Z6746,Z2080,Z2080⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7676,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z936,Z4744,Z936,Z936⟩,⟨Z1524,(R (R Z5522 u87 87) u96 96),Z1524,Z1524⟩,⟨(R u107 Z2277 107),(R Z7139 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3261,Z7822,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,Z4790,Z994,Z994⟩,⟨Z1585,(R (R Z5609 u90 90) u96 96),Z1585,Z1585⟩,⟨(R u45 Z2331 45),Z7225,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z192,Z3606,Z192,Z192⟩,⟨Z1104,Z4930,Z1104,Z1104⟩,⟨(R u107 Z1818 107),Z5984,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7456 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3830,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1254,Z5207,Z1254,Z1254⟩,⟨(R Z1990 u110 110),(R Z6460 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u56 Z2844 56),(R Z7604 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4384 u87 87) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1411,(R Z5377 u96 96),Z1411,Z1411⟩,⟨Z2177,Z6811,Z2177,Z2177⟩,⟨(R u124 Z3095 124),Z7722,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1014,(R Z4820 u87 87),Z1014,Z1014⟩,⟨(R Z1621 u96 96),Z5662,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7255,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3652,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1143 u94 94),Z4958,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1864,Z6190,Z1864,Z1864⟩,⟨(R u124 Z2674 124),Z7480,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z480 u14 14),Z3884,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1314,(R Z5238 u90 90),Z1314,Z1314⟩,⟨Z2038,Z6504,Z2038,Z2038⟩,⟨(R u56 Z2860 56),Z7637,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z776,(R Z4553 u96 96),Z776,Z776⟩,⟨(R u124 Z1448 124),(R Z5454 u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2227 107),(R Z6849 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7764,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z4848,Z1031,Z1031⟩,⟨Z1640,Z5719,Z1640,Z1640⟩,⟨(R u113 Z2518 113),Z7415,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z326,Z3713,Z326,Z326⟩,⟨Z1165,(R Z4992 u96 96),Z1165,Z1165⟩,⟨Z1884,Z6332,Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z7525,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4080,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,(R Z5270 u96 96),Z1360,Z1360⟩,⟨Z2058,(R Z6596 u94 94),Z2058,Z2058⟩,⟨(R Z2971 u62 62),(R Z7656 u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z894,Z4672,Z894,Z894⟩,⟨Z1505,Z5488,Z1505,Z1505⟩,⟨(R u43 Z2244 43),Z7070,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,(R Z7787 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z174,Z3563,Z174,Z174⟩,⟨Z1065,Z4875,Z1065,Z1065⟩,⟨Z1768,(R Z5769 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z7432,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3767,Z359,Z359⟩,⟨Z1212,Z5028,Z1212,Z1212⟩,⟨Z1939,(R Z6414 u94 94),Z1939,Z1939⟩,⟨(R u56 Z2795 56),Z7577,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z605,Z4235,Z605,Z605⟩,⟨Z1390,(R (R Z5327 u87 87) u90 90),Z1390,Z1390⟩,⟨Z2088,Z6780,Z2088,Z2088⟩,⟨(R u107 Z3041 107),Z7681,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z959,Z4768,Z959,Z959⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5533 u87 87),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2307 45),(R Z7144 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u56 Z3273 56),Z7834,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31708 ok31708)
