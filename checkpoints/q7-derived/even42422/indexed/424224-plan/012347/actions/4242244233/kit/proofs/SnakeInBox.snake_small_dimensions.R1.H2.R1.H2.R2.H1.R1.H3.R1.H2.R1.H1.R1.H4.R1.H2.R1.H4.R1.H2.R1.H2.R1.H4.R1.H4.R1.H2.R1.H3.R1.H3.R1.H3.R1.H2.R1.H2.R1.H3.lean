import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32332 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33878625) (lf 7331292567861298) (lf 3589)) (node (lf 25144153739) (lf 26894725192) (lf 25144153739) (lf 25144153739)) (node (lf 54365831) (lf 14041883908140) (lf 54365831) (lf 54365831)) (node (lf 30724709) (lf 14313536366600) (lf 30724709) (lf 30724709))) (node (node (lf 44906123) (lf 212277) (lf 8601232533936208) (lf 44906123)) (node (lf 123537) (lf 14038125811728) (lf 123537) (lf 123537)) (node (lf 106063) (lf 8458294947518536) (lf 106063) (lf 106063)) (node (lf 34019318445) (lf 14312462632972) (lf 34019318445) (lf 34019318445))) (node (node (lf 21242377) (lf 201065) (lf 21242377) (lf 21242377)) (node (lf 95803) (lf 17338547059740) (lf 95803) (lf 95803)) (node (lf 15725791765) (lf 12938077042700) (lf 15725791765) (lf 15725791765)) (node (lf 8813030826419378) (lf 8390117441460238) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 49100427) (lf 23128201244) (lf 49100427) (lf 49100427)) (node (lf 16545335) (lf 17481623703580) (lf 16545335) (lf 16545335)) (node (lf 63003) (lf 15352405205034) (lf 63003) (lf 63003)) (node (lf 16805837373) (lf 14319978842148) (lf 16805837373) (lf 16805837373)))) (node (node (node (lf 83591) (lf 198921) (lf 8601228507404338) (lf 83591)) (node (lf 14641547789) (lf 16521179750484) (lf 14641547789) (lf 14641547789)) (node (lf 14871377054916) (lf 12805208044590) (lf 14871377054916) (lf 14871377054916)) (node (lf 62770887) (lf 12942094390280) (lf 62770887) (lf 62770887))) (node (node (lf 23257750155) (lf 215361) (lf 23257750155) (lf 23257750155)) (node (lf 32664020627) (lf 12527360030744) (lf 32664020627) (lf 32664020627)) (node (lf 8389164252632206) (lf 17482160599116) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409245391) (lf 9018900389843980) (lf 32409245391) (lf 32409245391))) (node (node (lf 76309) (lf 216433) (lf 76309) (lf 76309)) (node (lf 33738816187) (lf 12530312829980) (lf 33738816187) (lf 33738816187)) (node (lf 8599858840176788) (lf 14522663851022) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34021427925) (lf 8597238751192084) (lf 34021427925) (lf 34021427925))) (node (node (lf 7824008685366414) (lf 28505319452) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5733016294024305694) (lf 28485658652) (lf 5733016294024305694) (lf 5733016294024305694)) (node (lf 128667) (lf 14526165583932) (lf 128667) (lf 128667)) (node (lf 34021431997) (lf 12942094390310) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 18098693) (lf 205077) (lf 14318911397948) (lf 18098693)) (node (lf 8468059687) (lf 32263434352) (lf 8468059687) (lf 8468059687)) (node (lf 14651005509) (lf 12531129150516) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 16380497262600) (lf 62248651) (lf 62248651))) (node (node (lf 10615537167) (lf 213327) (lf 10615537167) (lf 10615537167)) (node (lf 15717386773) (lf 8947708622027800) (lf 15717386773) (lf 15717386773)) (node (lf 10891858449) (lf 17349552955488) (lf 10891858449) (lf 10891858449)) (node (lf 8953285932850350) (lf 8317824282959884) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 7471476828873860) (lf 213919) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8809175004828826) (lf 14592710305820) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 126675) (lf 17622155460628) (lf 126675) (lf 126675)) (node (lf 66973415) (lf 9023436949084180) (lf 66973415) (lf 66973415))) (node (node (lf 49689) (lf 16514593382430) (lf 49689) (lf 49689)) (node (lf 32317) (lf 11840987879454) (lf 32317) (lf 32317)) (node (lf 49759) (lf 16385215880254) (lf 49759) (lf 49759)) (node (lf 34560931575) (lf 6697285597029418) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 9293624183622660) (lf 208167) (lf 8388199738548286) (lf 9293624183622660)) (node (lf 62750383) (lf 14587878455312) (lf 62750383) (lf 62750383)) (node (lf 29717011141) (lf 14592981903414) (lf 29717011141) (lf 29717011141)) (node (lf 6561611630829422636) (lf 17624968783880) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 27829026447) (lf 210267) (lf 27829026447) (lf 27829026447)) (node (lf 15986353703) (lf 20432601112) (lf 15986353703) (lf 15986353703)) (node (lf 28105347729) (lf 28371355656) (lf 28105347729) (lf 28105347729)) (node (lf 32409246417) (lf 12938336291854) (lf 32409246417) (lf 32409246417))) (node (node (lf 48049799) (lf 19352552976) (lf 48049799) (lf 48049799)) (node (lf 16013853) (lf 13768878748700) (lf 16013853) (lf 16013853)) (node (lf 25473561) (lf 32804497444) (lf 25473561) (lf 25473561)) (node (lf 32298555) (lf 13080607613988) (lf 32298555) (lf 32298555))) (node (node (lf 13838868007) (lf 24201969716) (lf 13838868007) (lf 13838868007)) (node (lf 27567426181) (lf 14589760677918) (lf 27567426181) (lf 27567426181)) (node (lf 118501) (lf 17623919951980) (lf 118501) (lf 118501)) (node (lf 17347443313) (lf 7331841249937450) (lf 17347443313) (lf 17347443313))))) (node (node (node (node (lf 5639) (lf 67501308) (lf 8597929972496434) (lf 5639)) (node (lf 8245123388097674) (lf 14595952257100) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14112034313) (lf 23116955692) (lf 14112034313) (lf 14112034313)) (node (lf 28625445) (lf 23903881224) (lf 28625445) (lf 28625445))) (node (node (lf 10346568203) (lf 210231) (lf 16799258171496) (lf 10346568203)) (node (lf 7933290003) (lf 16512031178768) (lf 7933290003) (lf 7933290003)) (node (lf 6020121941324106766) (lf 16519547371592) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8882986311850156) (lf 16786373232652) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 54862477) (lf 209257) (lf 54862477) (lf 54862477)) (node (lf 16524801587) (lf 12530044393500) (lf 16524801587) (lf 16524801587)) (node (lf 6128982939130169364) (lf 14526153000972) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 15733664309) (lf 13076581074964) (lf 15733664309) (lf 15733664309))) (node (node (lf 16005645) (lf 24201947164) (lf 16005645) (lf 16005645)) (node (lf 16543279) (lf 16520084232220) (lf 16543279) (lf 16543279)) (node (lf 113355) (lf 16383600024618) (lf 113355) (lf 113355)) (node (lf 6849983638762731580) (lf 16245742149668) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 99979) (lf 208137) (lf 6909218880781372) (lf 99979)) (node (lf 10562741395018764) (lf 32241664035) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 29045658310) (lf 14179591298094) (lf 29045658310) (lf 29045658310)) (node (lf 16270021193) (lf 17615036634120) (lf 16270021193) (lf 16270021193))) (node (node (lf 27552717445) (lf 222127) (lf 27552717445) (lf 27552717445)) (node (lf 8527424074368146) (lf 14176633763864) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 10892384841) (lf 16520352677966) (lf 10892384841) (lf 10892384841)) (node (lf 34288819887) (lf 9019450145661964) (lf 34288819887) (lf 34288819887))) (node (node (lf 4973805503337735172) (lf 203659) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25416259227) (lf 14179586563100) (lf 25416259227) (lf 25416259227)) (node (lf 45591) (lf 28358756372) (lf 45591) (lf 45591)) (node (lf 17350255036596) (lf 12939153143828) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 25443869) (lf 51167260) (lf 25443869) (lf 25443869)) (node (lf 25684696735) (lf 31506460) (lf 25684696735) (lf 25684696735)) (node (lf 25475661) (lf 28369276988) (lf 25475661) (lf 25475661)) (node (lf 9024618900871356) (lf 13081949796390) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 51718789) (lf 212253) (lf 16243057807420) (lf 51718789)) (node (lf 14914706987) (lf 5569595485728784) (lf 14914706987) (lf 14914706987)) (node (lf 14649952781) (lf 14180396604468) (lf 14649952781) (lf 14649952781)) (node (lf 62772907) (lf 14319978842120) (lf 62772907) (lf 62772907))) (node (node (lf 21378702987) (lf 221519) (lf 21378702987) (lf 21378702987)) (node (lf 47539861) (lf 6415533324393496) (lf 47539861) (lf 47539861)) (node (lf 15192072777) (lf 17488603052128) (lf 15192072777) (lf 15192072777)) (node (lf 15195757137) (lf 17611010134028) (lf 15195757137) (lf 15195757137))) (node (node (lf 14430743) (lf 210303) (lf 14430743) (lf 14430743)) (node (lf 16021045) (lf 17341499861020) (lf 16021045) (lf 16021045)) (node (lf 114327) (lf 28369254436) (lf 114327) (lf 114327)) (node (lf 16271600233) (lf 31703714852) (lf 16271600233) (lf 16271600233))) (node (node (lf 22051) (lf 23110637603) (lf 22051) (lf 22051)) (node (lf 42983259196) (lf 12390737405982) (lf 42983259196) (lf 42983259196)) (node (lf 114383) (lf 15352412020804) (lf 114383) (lf 114383)) (node (lf 34560929471) (lf 9019454172193834) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 71179) (lf 204075) (lf 9023992342046782) (lf 71179)) (node (lf 32123999887) (lf 17336668010512) (lf 32123999887) (lf 32123999887)) (node (lf 29717011085) (lf 17479207796790) (lf 29717011085) (lf 29717011085)) (node (lf 6561611630827837484) (lf 8313288797461516) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 7259959083474566) (lf 213345) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 10915272581729302) (lf 11840967949340) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 14390073069712) (lf 29985120264) (lf 14390073069712) (lf 14390073069712)) (node (lf 34557254353) (lf 8386131711779854) (lf 34557254353) (lf 34557254353))) (node (node (lf 40185493) (lf 26212317208) (lf 40185493) (lf 40185493)) (node (lf 16793233949) (lf 24989692956) (lf 16793233949) (lf 16793233949)) (node (lf 56994505) (lf 28369254438) (lf 56994505) (lf 56994505)) (node (lf 66451131) (lf 17616110380068) (lf 66451131) (lf 66451131))) (node (node (lf 10351222038742022) (lf 17343527843892) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 28642216581) (lf 17475986571294) (lf 28642216581) (lf 28642216581)) (node (lf 117411) (lf 11701112543240) (lf 117411) (lf 117411)) (node (lf 17347441249) (lf 8388197054193706) (lf 17347441249) (lf 17347441249))))) (node (node (node (node (lf 4650039322884967428) (lf 197891) (lf 8316592432643122) (lf 4650039322884967428)) (node (lf 8199099941) (lf 27431596108) (lf 8199099941) (lf 8199099941)) (node (lf 14114132489) (lf 17477865631788) (lf 14114132489) (lf 14114132489)) (node (lf 64346853) (lf 27281416) (lf 64346853) (lf 64346853))) (node (node (lf 10342373893) (lf 212283) (lf 9023586199198828) (lf 10342373893)) (node (lf 5516420680164066322) (lf 16512033284112) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105873039) (lf 17344184250440) (lf 28105873039) (lf 28105873039)) (node (lf 17075330639) (lf 6274519346467852) (lf 17075330639) (lf 17075330639))) (node (node (lf 7089683) (lf 209261) (lf 7089683) (lf 7089683)) (node (lf 16524273195) (lf 14179318126620) (lf 16524273195) (lf 16524273195)) (node (lf 32940337813) (lf 16246153205772) (lf 32940337813) (lf 32940337813)) (node (lf 16271059509) (lf 17612083841044) (lf 16271059509) (lf 16271059509))) (node (node (lf 16530959) (lf 25007256604) (lf 16530959) (lf 16530959)) (node (lf 33324591) (lf 14596199980060) (lf 33324591) (lf 33324591)) (node (lf 114379) (lf 14525089216562) (lf 114379) (lf 114379)) (node (lf 34023004861) (lf 31703748644) (lf 34023004861) (lf 34023004861)))) (node (node (node (lf 68101) (lf 206093) (lf 8386962519522364) (lf 68101)) (node (lf 31859235499) (lf 42791008) (lf 31859235499) (lf 31859235499)) (node (lf 54368971) (lf 16516057710638) (lf 54368971) (lf 54368971)) (node (lf 12674634408839240) (lf 16241715602440) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 14038137640068) (lf 206149) (lf 14038137640068) (lf 14038137640068)) (node (lf 8201201173) (lf 20432566296) (lf 8201201173) (lf 8201201173)) (node (lf 13040393801) (lf 17344989556814) (lf 13040393801) (lf 13040393801)) (node (lf 34288291535) (lf 12938079401996) (lf 34288291535) (lf 34288291535))) (node (node (lf 28628560531) (lf 215971) (lf 28628560531) (lf 28628560531)) (node (lf 33738815155) (lf 23385365532) (lf 33738815155) (lf 33738815155)) (node (lf 60951) (lf 14523739169812) (lf 60951) (lf 60951)) (node (lf 17350251358388) (lf 9020275853130772) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 25443857) (lf 51179548) (lf 25443857) (lf 25443857)) (node (lf 34275684015) (lf 17349552955420) (lf 34275684015) (lf 34275684015)) (node (lf 32815701) (lf 16385215355964) (lf 32815701) (lf 32815701)) (node (lf 9024618093459644) (lf 16243057784870) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 10231303) (lf 204069) (lf 8390123615475772) (lf 10231303)) (node (lf 14910508559) (lf 11839088900112) (lf 14910508559) (lf 14910508559)) (node (lf 5984586550283113484) (lf 17341499883572) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 121453) (lf 16383181627400) (lf 121453) (lf 121453))) (node (node (lf 27821153927) (lf 212309) (lf 27821153927) (lf 27821153927)) (node (lf 49638037) (lf 12802248963096) (lf 49638037) (lf 49638037)) (node (lf 6056784125626454032) (lf 17488603052152) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 17343765097) (lf 9023573314296844) (lf 17343765097) (lf 17343765097))) (node (node (lf 40185491) (lf 217471) (lf 40185491) (lf 40185491)) (node (lf 8202775069) (lf 14043220831260) (lf 8202775069) (lf 8202775069)) (node (lf 8670640303869078) (lf 28371355684) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13238136269760600) (lf 13079533868068) (lf 13238136269760600) (lf 13238136269760600))) (node (node (lf 7125355013) (lf 26217607212) (lf 7125355013) (lf 7125355013)) (node (lf 104131) (lf 12803054269470) (lf 104131) (lf 104131)) (node (lf 6345578553394901072) (lf 16246171031632) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 9024756340350174) (lf 12942105933866) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 11279883) (lf 210223) (lf 9021519246172228) (lf 11279883)) (node (lf 45963921) (lf 6415532250651664) (lf 45963921) (lf 45963921)) (node (lf 31863442061) (lf 14593518774330) (lf 31863442061) (lf 31863442061)) (node (lf 34019333805) (lf 6624851241478156) (lf 34019333805) (lf 34019333805))) (node (node (lf 4464141) (lf 220075) (lf 4464141) (lf 4464141)) (node (lf 50163351) (lf 12803044293660) (lf 50163351) (lf 50163351)) (node (lf 43603) (lf 14519710525452) (lf 43603) (lf 43603)) (node (lf 17624595028176) (lf 12938347837454) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 7616011) (lf 20426294808) (lf 7616011) (lf 7616011)) (node (lf 34006726317) (lf 17479744648220) (lf 34006726317) (lf 34006726317)) (node (lf 47699) (lf 31730751526) (lf 47699) (lf 47699)) (node (lf 65922747) (lf 25260226596) (lf 65922747) (lf 65922747))) (node (node (lf 7931188747) (lf 26220216374) (lf 7931188747) (lf 7931188747)) (node (lf 8036632260609156) (lf 8948810818018348) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124651) (lf 14312462620680) (lf 124651) (lf 124651)) (node (lf 33881697) (lf 16790399799338) (lf 33881697) (lf 33881697))))) (node (node (node (node (lf 83589) (lf 206083) (lf 8317829383233586) (lf 83589)) (node (lf 14645746219) (lf 28479367203) (lf 14645746219) (lf 14645746219)) (node (lf 5912387393181747208) (lf 12530323844142) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 29151847) (lf 34393311240) (lf 29151847) (lf 29151847))) (node (node (lf 4830534739116168196) (lf 203071) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 32662973107) (lf 10878086297624) (lf 32662973107) (lf 32662973107)) (node (lf 32132404879) (lf 14595934693452) (lf 32132404879) (lf 32132404879)) (node (lf 6597710796861000782) (lf 11701128811532) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 47000211) (lf 205711) (lf 47000211) (lf 47000211)) (node (lf 5660817894048289818) (lf 23116929052) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 32939281045) (lf 17620542750732) (lf 32939281045) (lf 32939281045)) (node (lf 6705586425683814452) (lf 6626913899537428) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 15277104901262) (lf 27431573532) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062196791) (lf 17344989535260) (lf 17062196791) (lf 17062196791)) (node (lf 128723) (lf 17620552712242) (lf 128723) (lf 128723)) (node (lf 34560400093) (lf 17623895037988) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 5511685) (lf 203023) (lf 8317006091683900) (lf 5511685)) (node (lf 62216845) (lf 33855422531) (lf 62216845) (lf 62216845)) (node (lf 54367883) (lf 16516059815982) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 13494268229640) (lf 29152811) (lf 29152811))) (node (node (lf 14041896524420) (lf 216393) (lf 14041896524420) (lf 14041896524420)) (node (lf 15717393941) (lf 6555171302161432) (lf 15717393941) (lf 15717393941)) (node (lf 13040393745) (lf 17345794850900) (lf 13040393745) (lf 13040393745)) (node (lf 8953355324476590) (lf 9020137340434444) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 28635900549) (lf 199555) (lf 28635900549) (lf 28635900549)) (node (lf 33737762475) (lf 12805997094940) (lf 33737762475) (lf 33737762475)) (node (lf 111303) (lf 28358791188) (lf 111303) (lf 111303)) (node (lf 33353271) (lf 9021512803721236) (lf 33353271) (lf 33353271))) (node (node (lf 14865) (lf 34142485532) (lf 14865) (lf 14865)) (node (lf 17480431529134) (lf 17488603052060) (lf 17480431529134) (lf 17480431529134)) (node (lf 32815645) (lf 17617452580412) (lf 32815645) (lf 32815645)) (node (lf 6886012574028577854) (lf 16245742149670) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 26614504583) (lf 200999) (lf 7331843934292030) (lf 26614504583)) (node (lf 50159275) (lf 12801165244432) (lf 50159275) (lf 50159275)) (node (lf 28105348749) (lf 17341499895860) (lf 28105348749) (lf 28105348749)) (node (lf 16806894125) (lf 16386939738120) (lf 16806894125) (lf 16806894125))) (node (node (lf 23529856651) (lf 221525) (lf 23529856651) (lf 23529856651)) (node (lf 16792832795796) (lf 14176638508056) (lf 16792832795796) (lf 16792832795796)) (node (lf 32401366729) (lf 28364526600) (lf 32401366729) (lf 32401366729)) (node (lf 12956660217206864) (lf 14312731068430) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 41758355) (lf 19344930832) (lf 41758355) (lf 41758355)) (node (lf 16793237021) (lf 16517131430940) (lf 16793237021) (lf 16793237021)) (node (lf 31765077) (lf 58511396) (lf 31765077) (lf 31765077)) (node (lf 33356411) (lf 16378081334308) (lf 33356411) (lf 33356411))) (node (node (lf 10280714512909316) (lf 23396663342) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 5840189336398889988) (lf 8458014432464926) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 58987) (lf 31733897320) (lf 58987) (lf 58987)) (node (lf 9024755801373886) (lf 9020141366966314) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 53287563) (lf 199987) (lf 16245742162000) (lf 53287563)) (node (lf 63266449) (lf 12526297312272) (lf 63266449) (lf 63266449)) (node (lf 8317833031813260) (lf 17479744667706) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34020383405) (lf 12250870466572) (lf 34020383405) (lf 34020383405))) (node (node (lf 21242383) (lf 202083) (lf 21242383) (lf 21242383)) (node (lf 48065177) (lf 14589757504540) (lf 48065177) (lf 48065177)) (node (lf 124627) (lf 15347297047564) (lf 124627) (lf 124627)) (node (lf 65923827) (lf 7331837491841038) (lf 65923827) (lf 65923827))) (node (node (lf 41760403) (lf 21215591452) (lf 41760403) (lf 41760403)) (node (lf 33872508084) (lf 26868748316) (lf 33872508084) (lf 33872508084)) (node (lf 63059) (lf 14525355555882) (lf 63059) (lf 63059)) (node (lf 17346914925) (lf 17617452562468) (lf 17346914925) (lf 17346914925))) (node (node (lf 5372023466279846922) (lf 14183106911304) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54366919) (lf 8878854390179884) (lf 54366919) (lf 54366919)) (node (lf 100003) (lf 12938336279560) (lf 100003) (lf 100003)) (node (lf 33880689) (lf 9023439901874218) (lf 33880689) (lf 33880689)))))) (node (node (node (node (node (lf 5637) (lf 33874529) (lf 12943179675698) (lf 5637)) (node (lf 31590276779) (lf 17344202864712) (lf 31590276779) (lf 31590276779)) (node (lf 60657287) (lf 14591639726124) (lf 60657287) (lf 60657287)) (node (lf 27576901) (lf 16237689055240) (lf 27576901) (lf 27576901))) (node (node (lf 53302923) (lf 214325) (lf 9023445002147920) (lf 53302923)) (node (lf 32257955984) (lf 8458287431325712) (lf 32257955984) (lf 32257955984)) (node (lf 10892381711) (lf 14183080959048) (lf 10892381711) (lf 10892381711)) (node (lf 8882986311862476) (lf 18817763340) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 38084237) (lf 202089) (lf 38084237) (lf 38084237)) (node (lf 8471737907) (lf 17475986537500) (lf 8471737907) (lf 8471737907)) (node (lf 6128983214411523140) (lf 15349712975884) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 125557) (lf 11702186297364) (lf 125557) (lf 125557))) (node (node (lf 12803069781130) (lf 26217568284) (lf 12803069781130) (lf 12803069781130)) (node (lf 16545327) (lf 14183613110300) (lf 16545327) (lf 16545327)) (node (lf 6237280849675981850) (lf 28364558378) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6849983639570143292) (lf 16244131530788) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 99975) (lf 200969) (lf 9023440975616050) (lf 99975)) (node (lf 14645746189) (lf 28505337940) (lf 14645746189) (lf 14645746189)) (node (lf 14871377054916) (lf 13767274434606) (lf 14871377054916) (lf 14871377054916)) (node (lf 33080069830) (lf 14316489167880) (lf 33080069830) (lf 33080069830))) (node (node (lf 27552717451) (lf 217409) (lf 27552717451) (lf 27552717451)) (node (lf 6556824359486610) (lf 12802238986264) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 8389164252630158) (lf 14596203128910) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288819943) (lf 6626912825795596) (lf 34288819943) (lf 34288819943))) (node (node (lf 11422413333) (lf 218023) (lf 11422413333) (lf 11422413333)) (node (lf 25416263339) (lf 12805191785500) (lf 25416263339) (lf 25416263339)) (node (lf 8600133718083732) (lf 15349981936654) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34021427893) (lf 9019451219403796) (lf 34021427893) (lf 34021427893))) (node (node (lf 8141337) (lf 25183772) (lf 8141337) (lf 8141337)) (node (lf 25684700847) (lf 17345794844700) (lf 25684700847) (lf 25684700847)) (node (lf 8811378329097370) (lf 15350799304764) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34021423805) (lf 16790399767590) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 18106885) (lf 206101) (lf 8317830725410876) (lf 18106885)) (node (lf 6319525391) (lf 17349571573872) (lf 6319525391) (lf 6319525391)) (node (lf 10891856397) (lf 12806007059508) (lf 10891856397) (lf 10891856397)) (node (lf 62248619) (lf 16792815695880) (lf 62248619) (lf 62248619))) (node (node (lf 4865508142411944966) (lf 215375) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 10840916898629652) (lf 6556133374842904) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 15192072781) (lf 17486992433248) (lf 15192072781) (lf 15192072781)) (node (lf 123505) (lf 8388193027661836) (lf 123505) (lf 123505))) (node (node (lf 14592727393412) (lf 215421) (lf 14592727393412) (lf 14592727393412)) (node (lf 8809037429298330) (lf 24184383516) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108183) (lf 28364526628) (lf 108183) (lf 108183)) (node (lf 66973367) (lf 9023986704902164) (lf 66973367) (lf 66973367))) (node (node (lf 49681) (lf 17339227109406) (lf 49681) (lf 49681)) (node (lf 33848893) (lf 6415534129699870) (lf 33848893) (lf 33848893)) (node (lf 48719) (lf 16797532743742) (lf 48719) (lf 48719)) (node (lf 34560931567) (lf 7330604299346986) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 9293625257364484) (lf 197931) (lf 8599305972654142) (lf 9293625257364484)) (node (lf 62742159) (lf 19352533008) (lf 62742159) (lf 62742159)) (node (lf 31864494789) (lf 16517131452470) (lf 31864494789) (lf 31864494789)) (node (lf 6561189211801688108) (lf 9776965622796) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 6132957785691270) (lf 212315) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 10911423350197270) (lf 17337741787160) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 32401365649) (lf 27939086344) (lf 32401365649) (lf 32401365649)) (node (lf 63299309) (lf 6626363338413070) (lf 63299309) (lf 63299309))) (node (node (lf 78361) (lf 26210254864) (lf 78361) (lf 78361)) (node (lf 32799277) (lf 14043757704220) (lf 32799277) (lf 32799277)) (node (lf 31765065) (lf 34415116324) (lf 31765065) (lf 31765065)) (node (lf 66976507) (lf 14317562913828) (lf 66976507) (lf 66976507))) (node (node (lf 10347922430116870) (lf 26219692084) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 30791799493) (lf 16513910226974) (lf 30791799493) (lf 30791799493)) (node (lf 120549) (lf 17624990548084) (lf 120549) (lf 120549)) (node (lf 17347443297) (lf 9020691122784298) (lf 17347443297) (lf 17347443297))))) (node (node (node (node (lf 34311) (lf 34560669936) (lf 9020142440708146) (lf 34311)) (node (lf 8245948021818506) (lf 14595960645708) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14114132549) (lf 17340426141740) (lf 14114132549) (lf 14114132549)) (node (lf 30722629) (lf 25248679944) (lf 30722629) (lf 30722629))) (node (node (lf 6047408653) (lf 213303) (lf 17623895038056) (lf 6047408653)) (node (lf 15449482771) (lf 19358859280) (lf 15449482771) (lf 15449482771)) (node (lf 6020685853485732878) (lf 26875052104) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8882779749193900) (lf 17611010099212) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 27955371148) (lf 200045) (lf 27955371148) (lf 27955371148)) (node (lf 8202769947) (lf 12804923349020) (lf 8202769947) (lf 8202769947)) (node (lf 29719112389) (lf 14527763619852) (lf 29719112389) (lf 29719112389)) (node (lf 16808995413) (lf 14313536374804) (lf 16808995413) (lf 16808995413))) (node (node (lf 8194894349) (lf 26219669532) (lf 8194894349) (lf 8194894349)) (node (lf 16543263) (lf 27411912732) (lf 16543263) (lf 16543263)) (node (lf 128733) (lf 16795916888106) (lf 128733) (lf 128733)) (node (lf 34560407285) (lf 16383181627428) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 83603) (lf 198925) (lf 7331431348993084) (lf 83603)) (node (lf 49633963) (lf 32241664067) (lf 49633963) (lf 49633963)) (node (lf 29045658308) (lf 14591908161582) (lf 29045658308) (lf 29045658308)) (node (lf 6489413298765219912) (lf 12943168136200) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 27560059533) (lf 198981) (lf 27560059533) (lf 27560059533)) (node (lf 8527424342803602) (lf 14588952197144) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393805) (lf 27680358478) (lf 13040393805) (lf 13040393805)) (node (lf 32409231023) (lf 6697968765270028) (lf 32409231023) (lf 32409231023))) (node (node (lf 4974933052512019460) (lf 211321) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 33738290859) (lf 14591904996380) (lf 33738290859) (lf 33738290859)) (node (lf 42567) (lf 29969369108) (lf 42567) (lf 42567)) (node (lf 17350255028404) (lf 8316450967156756) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 15897) (lf 32255041564) (lf 15897) (lf 15897)) (node (lf 34275686063) (lf 33855422492) (lf 34275686063) (lf 34275686063)) (node (lf 32817757) (lf 29979889724) (lf 32817757) (lf 32817757)) (node (lf 9024618900863164) (lf 13494268229670) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 26345543813) (lf 198949) (lf 16380497285180) (lf 26345543813)) (node (lf 14910510607) (lf 6343651677450256) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113540) (lf 14592713467956) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65918635) (lf 16793889441800) (lf 65918635) (lf 65918635))) (node (node (lf 27821153931) (lf 203089) (lf 27821153931) (lf 27821153931)) (node (lf 64318131) (lf 11977615236120) (lf 64318131) (lf 64318131)) (node (lf 13040390673) (lf 17349552959600) (lf 13040390673) (lf 13040390673)) (node (lf 17343766121) (lf 8390117173024780) (lf 17343766121) (lf 17343766121))) (node (node (lf 14429715) (lf 211867) (lf 14429715) (lf 14429715)) (node (lf 16021037) (lf 17478939338780) (lf 16021037) (lf 16021037)) (node (lf 126663) (lf 29979867172) (lf 126663) (lf 126663)) (node (lf 17345866345) (lf 34393312292) (lf 17345866345) (lf 17345866345))) (node (node (lf 26147) (lf 23128227884) (lf 26147) (lf 26147)) (node (lf 35395) (lf 6556821374921758) (lf 35395) (lf 35395)) (node (lf 130783) (lf 28371374148) (lf 130783) (lf 130783)) (node (lf 34560925375) (lf 6697972791801898) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 3938827) (lf 207147) (lf 14319985139780) (lf 3938827)) (node (lf 32128196239) (lf 17474107488272) (lf 32128196239) (lf 32128196239)) (node (lf 31864494733) (lf 13768885047354) (lf 31864494733) (lf 31864494733)) (node (lf 34020383467) (lf 8383657542163468) (lf 34020383467) (lf 34020383467))) (node (node (lf 7259959083209862) (lf 215393) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 50163379) (lf 11978407427100) (lf 50163379) (lf 50163379)) (node (lf 16520780028048) (lf 55365640) (lf 16520780028048) (lf 16520780028048)) (node (lf 67494637) (lf 6697969033705486) (lf 67494637) (lf 67494637))) (node (node (lf 56963733) (lf 12528862129176) (lf 56963733) (lf 56963733)) (node (lf 5696916990821685276) (lf 16517668303900) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 56994457) (lf 29979867174) (lf 56994457) (lf 56994457)) (node (lf 66975475) (lf 13081949796388) (lf 66975475) (lf 66975475))) (node (node (lf 5299825684776764422) (lf 13768365740086) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8036632798268098) (lf 8953344424468510) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120551) (lf 12250870454280) (lf 120551) (lf 120551)) (node (lf 33881721) (lf 8599303288299562) (lf 33881721) (lf 33881721))))) (node (node (node (node (lf 69253) (lf 199939) (lf 8598067411450930) (lf 69253)) (node (lf 6051088909) (lf 17482178690124) (lf 6051088909) (lf 6051088909)) (node (lf 14116229641) (lf 7471479764576302) (lf 14116229641) (lf 14116229641)) (node (lf 62245573) (lf 31703713800) (lf 62245573) (lf 62245573))) (node (node (lf 10346568197) (lf 215355) (lf 9023998516062316) (lf 10346568197)) (node (lf 5516420955041973266) (lf 8882973800718352) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32132931215) (lf 8954174695340104) (lf 32132931215) (lf 32132931215)) (node (lf 17075330607) (lf 6626363069977612) (lf 17075330607) (lf 17075330607))) (node (node (lf 4938833749578622995) (lf 197999) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5658706694147429402) (lf 14591636559900) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 32941386437) (lf 16247763818508) (lf 32941386437) (lf 32941386437)) (node (lf 16807930421) (lf 6626364143719444) (lf 16807930421) (lf 16807930421))) (node (node (lf 21381328527) (lf 26221245468) (lf 21381328527) (lf 21381328527)) (node (lf 33324575) (lf 27674057756) (lf 33324575) (lf 33324575)) (node (lf 128735) (lf 15349991373874) (lf 128735) (lf 128735)) (node (lf 34560404205) (lf 34393346084) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 3412485) (lf 208141) (lf 9020281221839932) (lf 3412485)) (node (lf 31855040141) (lf 31506499) (lf 31855040141) (lf 31855040141)) (node (lf 61709003) (lf 23385391150) (lf 61709003) (lf 61709003)) (node (lf 120427) (lf 16379155080200) (lf 120427) (lf 120427))) (node (node (lf 7189451020506244) (lf 209221) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 15719492147) (lf 17337741752344) (lf 15719492147) (lf 15719492147)) (node (lf 15187877449) (lf 17482429034574) (lf 15187877449) (lf 15187877449)) (node (lf 34288291503) (lf 8316449893414924) (lf 34288291503) (lf 34288291503))) (node (node (lf 24333593221) (lf 217465) (lf 24333593221) (lf 24333593221)) (node (lf 25684694683) (lf 17340694551580) (lf 25684694683) (lf 25684694683)) (node (lf 6165082517612825622) (lf 14525081352212) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780467) (lf 8317000722974740) (lf 31780467) (lf 31780467))) (node (node (lf 49695) (lf 33865660444) (lf 49695) (lf 49695)) (node (lf 34275683999) (lf 17486992433180) (lf 34275683999) (lf 34275683999)) (node (lf 24422941) (lf 16797532219452) (lf 24422941) (lf 24422941)) (node (lf 130687) (lf 16380497262630) (lf 130687) (lf 130687)))) (node (node (node (lf 10235399) (lf 207141) (lf 9023442317793340) (lf 10235399)) (node (lf 14914706959) (lf 11976528377872) (lf 14914706959) (lf 14914706959)) (node (lf 5984586550283110412) (lf 17478939361332) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 15195231821) (lf 16795500060680) (lf 15195231821) (lf 15195231821))) (node (node (lf 23529857679) (lf 214357) (lf 23529857679) (lf 23529857679)) (node (lf 64322229) (lf 13764321644568) (lf 64322229) (lf 64322229)) (node (lf 28105874121) (lf 28356646920) (lf 28105874121) (lf 28105874121)) (node (lf 15195230801) (lf 9023985631160332) (lf 15195230801) (lf 15195230801))) (node (node (lf 41759383) (lf 219519) (lf 41759383) (lf 41759383)) (node (lf 16793237045) (lf 14180660309020) (lf 16793237045) (lf 16793237045)) (node (lf 111193) (lf 28374507556) (lf 111193) (lf 111193)) (node (lf 13238136269754456) (lf 14316489167908) (lf 13238136269754456) (lf 13238136269754456))) (node (node (lf 13569907237) (lf 13770113454126) (lf 13569907237) (lf 13569907237)) (node (lf 100933) (lf 8949633572697118) (lf 100933) (lf 100933)) (node (lf 52837) (lf 16247781644368) (lf 52837) (lf 52837)) (node (lf 9024756340350142) (lf 8316453919946794) (lf 9024756340350142) (lf 9024756340350142)))) (node (node (node (lf 37558923) (lf 216367) (lf 17618526326852) (lf 37558923)) (node (lf 63266477) (lf 6556269740055568) (lf 63266477) (lf 63266477)) (node (lf 31867640461) (lf 16517668323386) (lf 31867640461) (lf 31867640461)) (node (lf 34020383461) (lf 8313701114325004) (lf 34020383461) (lf 34020383461))) (node (node (lf 10876100109) (lf 221537) (lf 10876100109) (lf 10876100109)) (node (lf 64847543) (lf 13765120637980) (lf 64847543) (lf 64847543)) (node (lf 42515) (lf 28356659212) (lf 42515) (lf 42515)) (node (lf 124531) (lf 8316450161850382) (lf 124531) (lf 124531))) (node (node (lf 15481371) (lf 26212352024) (lf 15481371) (lf 15481371)) (node (lf 34006723245) (lf 14045636759580) (lf 34006723245) (lf 34006723245)) (node (lf 47691) (lf 14523744937002) (lf 47691) (lf 47691)) (node (lf 65918651) (lf 16243057784868) (lf 65918651) (lf 65918651))) (node (node (lf 14376787499) (lf 25007276090) (lf 14376787499) (lf 14376787499)) (node (lf 8036632797480068) (lf 7471479496140844) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120515) (lf 16236615309320) (lf 120515) (lf 120515)) (node (lf 17346916961) (lf 17615036665898) (lf 17346916961) (lf 17346916961))))) (node (node (node (node (lf 99973) (lf 207763) (lf 8599304362041394) (lf 99973)) (node (lf 14641550861) (lf 28479367235) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877871624) (lf 12530330135598) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577895) (lf 25248680968) (lf 27577895) (lf 27577895))) (node (node (lf 4830535838627795972) (lf 209815) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25146254995) (lf 11840162641944) (lf 25146254995) (lf 25146254995)) (node (lf 32132402831) (lf 16520084242508) (lf 32132402831) (lf 32132402831)) (node (lf 6597710796861000750) (lf 8315212942824460) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 47001235) (lf 209263) (lf 47001235) (lf 47001235)) (node (lf 25685227187) (lf 17340426115100) (lf 25685227187) (lf 25685227187)) (node (lf 8600134121530564) (lf 17622153363468) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6705727163172169780) (lf 6697282644239380) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 15281266963606) (lf 27691621404) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062196783) (lf 17482429013020) (lf 17062196783) (lf 17062196783)) (node (lf 108187) (lf 17622163324978) (lf 108187) (lf 108187)) (node (lf 34560400061) (lf 17624163474468) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 9705989) (lf 206095) (lf 8387374836385852) (lf 9705989)) (node (lf 31859235469) (lf 33874049120) (lf 31859235469) (lf 31859235469)) (node (lf 8247326714725514) (lf 17340694589486) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28087851) (lf 14318905096200) (lf 28087851) (lf 28087851))) (node (node (lf 73231) (lf 218441) (lf 73231) (lf 73231)) (node (lf 8201194005) (lf 10878103600152) (lf 8201194005) (lf 8201194005)) (node (lf 15187877393) (lf 17483234328660) (lf 15187877393) (lf 15187877393)) (node (lf 8460704723606702) (lf 8316587332369420) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 12389946041476) (lf 201607) (lf 12389946041476) (lf 12389946041476)) (node (lf 6697975103968410) (lf 13768073439260) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 126681) (lf 16246155302932) (lf 126681) (lf 126681)) (node (lf 31247927) (lf 16237689098260) (lf 31247927) (lf 31247927))) (node (node (lf 25442833) (lf 14044987168798) (lf 25442833) (lf 25442833)) (node (lf 17480431529118) (lf 7048715393062942) (lf 17480431529118) (lf 17480431529118)) (node (lf 58043085) (lf 17622165946428) (lf 58043085) (lf 58043085)) (node (lf 6886012574026480702) (lf 16383181627430) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 9804456457) (lf 202023) (lf 9020693807138878) (lf 9804456457)) (node (lf 45962895) (lf 13763241588752) (lf 45962895) (lf 45962895)) (node (lf 31863445189) (lf 12806275494966) (lf 31863445189) (lf 31863445189)) (node (lf 15195216429) (lf 16799258171400) (lf 15195216429) (lf 15195216429))) (node (node (lf 27824823947) (lf 210263) (lf 27824823947) (lf 27824823947)) (node (lf 93751) (lf 8458425944022040) (lf 93751) (lf 93751)) (node (lf 28105872017) (lf 28369254408) (lf 28105872017) (lf 28105872017)) (node (lf 12956660217204816) (lf 16236883757070) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 48049811) (lf 26210220048) (lf 48049811) (lf 48049811)) (node (lf 16017965) (lf 24459111452) (lf 16017965) (lf 16017965)) (node (lf 23374361) (lf 31730751524) (lf 23374361) (lf 23374361)) (node (lf 32831035) (lf 16790399767588) (lf 32831035) (lf 32831035))) (node (node (lf 10280715586651140) (lf 26218119214) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 5840189336935760900) (lf 14040004859934) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 54851) (lf 16799283079276) (lf 54851) (lf 54851)) (node (lf 8989227831901374) (lf 7331428933073962) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 40705675) (lf 205107) (lf 16383181639760) (lf 40705675)) (node (lf 88721) (lf 12801175221264) (lf 88721) (lf 88721)) (node (lf 8318658068976780) (lf 17342305202234) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32408705709) (lf 12938067855372) (lf 32408705709) (lf 32408705709))) (node (node (lf 4463113) (lf 207203) (lf 4463113) (lf 4463113)) (node (lf 93849) (lf 21231582236) (lf 93849) (lf 93849)) (node (lf 108179) (lf 14523737072652) (lf 108179) (lf 108179)) (node (lf 64349875) (lf 14312737382414) (lf 64349875) (lf 64349875))) (node (node (lf 41760395) (lf 21918923804) (lf 41760395) (lf 41760395)) (node (lf 33872508076) (lf 16519547359260) (lf 33872508076) (lf 33872508076)) (node (lf 42523) (lf 15349989276714) (lf 42523) (lf 42523)) (node (lf 17346914877) (lf 14319173532708) (lf 17346914877) (lf 17346914877))) (node (node (lf 5372024290913567754) (lf 14595423774792) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 60658375) (lf 12530055408684) (lf 60658375) (lf 60658375)) (node (lf 8530729332999330) (lf 14312731057160) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 33880673) (lf 9023577340828714) (lf 33880673) (lf 33880673)))))) (node (node (node (node (node (lf 9733) (lf 34560932593) (lf 8316454993688626) (lf 9733)) (node (lf 6556273527833738) (lf 17481641819208) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8106588688450694) (lf 14591646017580) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27576869) (lf 17612083832840) (lf 27576869) (lf 27576869))) (node (node (lf 72205) (lf 219445) (lf 9023582441102416) (lf 72205)) (node (lf 91699) (lf 14175564766224) (lf 91699) (lf 91699)) (node (lf 14919441935) (lf 8458432386473032) (lf 14919441935) (lf 14919441935)) (node (lf 8882986311862444) (lf 16236615321612) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 28089589389) (lf 204137) (lf 28089589389) (lf 28089589389)) (node (lf 8471737899) (lf 11980286482460) (lf 8471737899) (lf 8471737899)) (node (lf 6128138514200037396) (lf 14525347691532) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16271074901) (lf 12251944208404) (lf 16271074901) (lf 16271074901))) (node (node (lf 7612941) (lf 23396637724) (lf 7612941) (lf 7612941)) (node (lf 16545311) (lf 14595931543580) (lf 16545311) (lf 16545311)) (node (lf 114397) (lf 16246161070122) (lf 114397) (lf 114397)) (node (lf 6849983639570135100) (lf 17618526308388) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 75403) (lf 201993) (lf 9023578414570546) (lf 75403)) (node (lf 10559440846080012) (lf 17345813477460) (lf 10559440846080012) (lf 10559440846080012)) (node (lf 27970079940) (lf 14042152343598) (lf 27970079940) (lf 27970079940)) (node (lf 16270021223) (lf 16240641856520) (lf 16270021223) (lf 16270021223))) (node (node (lf 27560057483) (lf 219457) (lf 27560057483) (lf 27560057483)) (node (lf 8527424343074466) (lf 13764315330584) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8389164117101710) (lf 8458845508642894) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409243343) (lf 8315762698642444) (lf 32409243343) (lf 32409243343))) (node (node (lf 7121152517) (lf 219505) (lf 7121152517) (lf 7121152517)) (node (lf 25416263323) (lf 13767268129820) (lf 25416263323) (lf 25416263323)) (node (lf 45639) (lf 16247764342798) (lf 45639) (lf 45639)) (node (lf 34021419701) (lf 6697969839011860) (lf 34021419701) (lf 34021419701))) (node (node (lf 8141329) (lf 42778652) (lf 8141329) (lf 8141329)) (node (lf 25684700831) (lf 17483234322460) (lf 25684700831) (lf 25684700831)) (node (lf 113245) (lf 14527776202812) (lf 113245) (lf 113245)) (node (lf 34019326653) (lf 12943168136230) (lf 34019326653) (lf 34019326653)))) (node (node (node (lf 39131781) (lf 206107) (lf 8388199470112828) (lf 39131781)) (node (lf 14910510631) (lf 33874049144) (lf 14910510631) (lf 14910510631)) (node (lf 14651005453) (lf 12806013350964) (lf 14651005453) (lf 14651005453)) (node (lf 65920747) (lf 17617452562440) (lf 65920747) (lf 65920747))) (node (node (lf 4866634042318787590) (lf 216399) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 10844766129644564) (lf 11840176281624) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 13040392721) (lf 33855434848) (lf 13040392721) (lf 13040392721)) (node (lf 15195757161) (lf 9021511729979404) (lf 15195757161) (lf 15195757161))) (node (node (lf 14592728181380) (lf 219517) (lf 14592728181380) (lf 14592728181380)) (node (lf 8809174868251802) (lf 16516862994460) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114375) (lf 29975139364) (lf 114375) (lf 114375)) (node (lf 64868023) (lf 25248680996) (lf 64868023) (lf 64868023))) (node (node (lf 18979) (lf 17343522076702) (lf 18979) (lf 18979)) (node (lf 66111) (lf 6556271619103774) (lf 66111) (lf 66111)) (node (lf 65119) (lf 17622166470718) (lf 65119) (lf 65119)) (node (lf 34560931519) (lf 12254911161386) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 9293625259201030) (lf 199979) (lf 9021518440865854) (lf 9293625259201030)) (node (lf 25681548943) (lf 16512031143952) (lf 25681548943) (lf 25681548943)) (node (lf 28105345677) (lf 24459132982) (lf 28105345677) (lf 28105345677)) (node (lf 6561611630829410348) (lf 5991120222297100) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 7259957204161670) (lf 207763) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 10915272581735462) (lf 17475181264920) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 32401363601) (lf 28374507528) (lf 32401363601) (lf 32401363601)) (node (lf 67494639) (lf 8315213211259918) (lf 67494639) (lf 67494639))) (node (node (lf 3361483273) (lf 16514589712400) (lf 3361483273) (lf 3361483273)) (node (lf 32799261) (lf 14181197181980) (lf 32799261) (lf 32799261)) (node (lf 23368217) (lf 34418262052) (lf 23368217) (lf 23368217)) (node (lf 66451187) (lf 16241715602468) (lf 66451187) (lf 66451187))) (node (node (lf 10351222040579618) (lf 16518894116916) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 28641168005) (lf 21237907486) (lf 28641168005) (lf 28641168005)) (node (lf 124645) (lf 17624993693812) (lf 124645) (lf 124645)) (node (lf 33881725) (lf 14316495478826) (lf 33881725) (lf 33881725))))) (node (node (node (node (lf 34315) (lf 67501296) (lf 6909217538604082) (lf 34315)) (node (lf 8245948290253962) (lf 27431583820) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 10890807817) (lf 17477865619500) (lf 10890807817) (lf 10890807817)) (node (lf 30722597) (lf 26324518920) (lf 30722597) (lf 30722597))) (node (node (lf 10346570253) (lf 214327) (lf 17624163474536) (lf 10346570253)) (node (lf 5514450355327091730) (lf 17336668045328) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6020685853485730830) (lf 17344184238152) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8882986310277292) (lf 12938067856396) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 75283) (lf 203117) (lf 75283) (lf 75283)) (node (lf 16524801579) (lf 13766999693340) (lf 16524801579) (lf 16524801579)) (node (lf 32940337861) (lf 15352397340684) (lf 32940337861) (lf 32940337861)) (node (lf 16808995381) (lf 16237689063444) (lf 16808995381) (lf 16808995381))) (node (node (lf 5119330265992800268) (lf 24470383644) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 33324599) (lf 17344721098780) (lf 33324599) (lf 33324599)) (node (lf 113307) (lf 17620550615082) (lf 113307) (lf 113307)) (node (lf 34560407277) (lf 16795500060708) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 99987) (lf 199949) (lf 13081960807484) (lf 99987)) (node (lf 45438605) (lf 32263430240) (lf 45438605) (lf 45438605)) (node (lf 104011) (lf 8458841213675566) (lf 104011) (lf 104011)) (node (lf 12674635349150820) (lf 14317562913800) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 27560057477) (lf 200005) (lf 27560057477) (lf 27560057477)) (node (lf 92725) (lf 20426274840) (lf 92725) (lf 92725)) (node (lf 15187877453) (lf 17344989544526) (lf 15187877453) (lf 15187877453)) (node (lf 34288293583) (lf 6909074999375884) (lf 34288293583) (lf 34288293583))) (node (node (lf 4974933053048890372) (lf 213369) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25684698795) (lf 23379074076) (lf 25684698795) (lf 25684698795)) (node (lf 60999) (lf 28358757396) (lf 60999) (lf 60999)) (node (lf 16868812368052) (lf 8597925945964564) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 25443865) (lf 32263430172) (lf 25443865) (lf 25443865)) (node (lf 34275686047) (lf 34124382236) (lf 34275686047) (lf 34275686047)) (node (lf 25475613) (lf 16246165788732) (lf 25475613) (lf 25475613)) (node (lf 9024618898766012) (lf 14318905096230) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 3936775) (lf 199973) (lf 16792815718460) (lf 3936775)) (node (lf 8468057615) (lf 10464712994832) (lf 8468057615) (lf 8468057615)) (node (lf 5984022775292528652) (lf 16516863017012) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 61707947) (lf 27944591368) (lf 61707947) (lf 61707947))) (node (node (lf 21378702983) (lf 206161) (lf 21378702983) (lf 21378702983)) (node (lf 32932981427) (lf 12389932099608) (lf 32932981427) (lf 32932981427)) (node (lf 15187874321) (lf 17486992437360) (lf 15187874321) (lf 15187874321)) (node (lf 15195755089) (lf 8601223407130636) (lf 15195755089) (lf 15195755089))) (node (node (lf 14433815) (lf 213375) (lf 14433815) (lf 14433815)) (node (lf 16021021) (lf 12806265531420) (lf 16021021) (lf 16021021)) (node (lf 102039) (lf 28369779748) (lf 102039) (lf 102039)) (node (lf 6777925770117435480) (lf 12254897001508) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 87715) (lf 23110649388) (lf 87715) (lf 87715)) (node (lf 101059) (lf 12528176360478) (lf 101059) (lf 101059)) (node (lf 114335) (lf 16246167885892) (lf 114335) (lf 114335)) (node (lf 34291441343) (lf 6909079025907754) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 7084555) (lf 208171) (lf 8317831799152708) (lf 7084555)) (node (lf 16380782793870) (lf 10877029858320) (lf 16380782793870) (lf 16380782793870)) (node (lf 31867640517) (lf 14043762956346) (lf 31867640517) (lf 31867640517)) (node (lf 32408721101) (lf 9016976244481036) (lf 32408721101) (lf 32408721101))) (node (node (lf 74257) (lf 217441) (lf 74257) (lf 74257)) (node (lf 48064151) (lf 12390725860380) (lf 48064151) (lf 48064151)) (node (lf 16520780026000) (lf 31730751496) (lf 16520780026000) (lf 16520780026000)) (node (lf 63298257) (lf 6909075267811342) (lf 63298257) (lf 63298257))) (node (node (lf 29031214228) (lf 20426278424) (lf 29031214228) (lf 29031214228)) (node (lf 25416264365) (lf 24995984412) (lf 25416264365) (lf 25416264365)) (node (lf 56988313) (lf 28374507558) (lf 56988313) (lf 56988313)) (node (lf 66975467) (lf 13494268229668) (lf 66975467) (lf 66975467))) (node (node (lf 87595) (lf 14044993460278) (lf 87595) (lf 87595)) (node (lf 7473132551373956) (lf 6345167264046124) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124647) (lf 12938067843080) (lf 124647) (lf 124647)) (node (lf 17347437153) (lf 9021515756511274) (lf 17347437153) (lf 17347437153))))) (node (node (node (node (lf 71301) (lf 201607) (lf 7331842323679282) (lf 71301)) (node (lf 14641550885) (lf 27691630670) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877872708) (lf 12392884889646) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342725) (lf 31972673544) (lf 64342725) (lf 64342725))) (node (node (lf 10346576397) (lf 220475) (lf 9023998784497774) (lf 10346576397)) (node (lf 25146780339) (lf 8953342545420304) (lf 25146780339) (lf 25146780339)) (node (lf 32132404935) (lf 14183617829964) (lf 32132404935) (lf 32132404935)) (node (lf 15195741743) (lf 6696731814679564) (lf 15195741743) (lf 15195741743))) (node (node (lf 39660179) (lf 201071) (lf 39660179) (lf 39660179)) (node (lf 5660817894048293930) (lf 23110637596) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 29718055573) (lf 16383592160268) (lf 29718055573) (lf 29718055573)) (node (lf 15729994293) (lf 8315214016566292) (lf 15729994293) (lf 15729994293))) (node (node (lf 25677346447) (lf 26886311964) (lf 25677346447) (lf 25677346447)) (node (lf 8471211567) (lf 16520352668700) (lf 8471211567) (lf 8471211567)) (node (lf 114331) (lf 16246163167282) (lf 114331) (lf 114331)) (node (lf 34560404189) (lf 16386939738148) (lf 34560404189) (lf 34560404189)))) (node (node (node (lf 9703941) (lf 197903) (lf 7331843665856572) (lf 9703941)) (node (lf 49633933) (lf 51179616) (lf 49633933) (lf 49633933)) (node (lf 53843595) (lf 17340694577198) (lf 53843595) (lf 53843595)) (node (lf 29153899) (lf 16791473513480) (lf 29153899) (lf 29153899))) (node (node (lf 14041896524426) (lf 211273) (lf 14041896524426) (lf 14041896524426)) (node (lf 7126927893) (lf 17475181230104) (lf 7126927893) (lf 7126927893)) (node (lf 10892382737) (lf 16521157984340) (lf 10892382737) (lf 10892382737)) (node (lf 34288279215) (lf 8386818638116876) (lf 34288279215) (lf 34288279215))) (node (node (lf 28628560517) (lf 219513) (lf 28628560517) (lf 28628560517)) (node (lf 33738815147) (lf 17478134029340) (lf 33738815147) (lf 33738815147)) (node (lf 111315) (lf 15349983509524) (lf 111315) (lf 111315)) (node (lf 33354359) (lf 14313542688788) (lf 33354359) (lf 33354359))) (node (node (lf 14873) (lf 33874049052) (lf 14873) (lf 14873)) (node (lf 34275679903) (lf 33855434780) (lf 34275679903) (lf 34275679903)) (node (lf 32815693) (lf 17617452574268) (lf 32815693) (lf 32815693)) (node (lf 17347436095) (lf 17617452562470) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 39657095) (lf 208165) (lf 9023579756747836) (lf 39657095)) (node (lf 10633247847109670) (lf 12388846811152) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 28105348805) (lf 16516865122356) (lf 28105348805) (lf 28105348805)) (node (lf 15195228749) (lf 17620136927240) (lf 15195228749) (lf 15195228749))) (node (node (lf 27824824975) (lf 217429) (lf 27824824975) (lf 27824824975)) (node (lf 64318101) (lf 8458013627158552) (lf 64318101) (lf 64318101)) (node (lf 32401366733) (lf 55330824) (lf 32401366733) (lf 32401366733)) (node (lf 17343765073) (lf 11701380990990) (lf 17343765073) (lf 17343765073))) (node (node (lf 40185479) (lf 221567) (lf 40185479) (lf 40185479)) (node (lf 8202770973) (lf 14592978742300) (lf 8202770973) (lf 8202770973)) (node (lf 25473621) (lf 29985120292) (lf 25473621) (lf 25473621)) (node (lf 13238136269230168) (lf 22844298276) (lf 13238136269230168) (lf 13238136269230168))) (node (node (lf 10277415978025988) (lf 14044991363118) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 11428729413) (lf 7261745772531742) (lf 11428729413) (lf 11428729413)) (node (lf 54885) (lf 16383609986128) (lf 54885) (lf 54885)) (node (lf 9024756340341950) (lf 8386822664648746) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 40704651) (lf 220463) (lf 8601230923323460) (lf 40704651)) (node (lf 89745) (lf 11976541494288) (lf 89745) (lf 89745)) (node (lf 8318658068976836) (lf 24996003898) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408718029) (lf 9017388561344524) (lf 32408718029) (lf 32408718029))) (node (node (lf 4464137) (lf 197987) (lf 4464137) (lf 4464137)) (node (lf 16930540709014) (lf 14039999593500) (lf 16930540709014) (lf 16930540709014)) (node (lf 109267) (lf 29967271948) (lf 109267) (lf 109267)) (node (lf 30729779) (lf 8386818906552334) (lf 30729779) (lf 30729779))) (node (node (lf 15482395) (lf 16518886776856) (lf 15482395) (lf 15482395)) (node (lf 25416001708) (lf 14183076237340) (lf 25416001708) (lf 25416001708)) (node (lf 63069) (lf 14525087119402) (lf 63069) (lf 63069)) (node (lf 8954181570909370) (lf 16380497262628) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 5370334616419582986) (lf 26221264954) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 20746823) (lf 12392616454188) (lf 20746823) (lf 20746823)) (node (lf 120483) (lf 16786373220360) (lf 120483) (lf 120483)) (node (lf 33880697) (lf 8390121199556650) (lf 33880697) (lf 33880697))))) (node (node (node (node (lf 71303) (lf 209815) (lf 9021516830253106) (lf 71303)) (node (lf 8199096845) (lf 28505325652) (lf 8199096845) (lf 8199096845)) (node (lf 28104298181) (lf 12805201753134) (lf 28104298181) (lf 28104298181)) (node (lf 29150759) (lf 27938278408) (lf 29150759) (lf 29150759))) (node (node (lf 4830535840238408708) (lf 211265) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 32664021683) (lf 11977602119704) (lf 32664021683) (lf 32664021683)) (node (lf 8389164252632262) (lf 27411923020) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597218146260130862) (lf 8385581687526412) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 47003283) (lf 211313) (lf 47003283) (lf 47003283)) (node (lf 25685227179) (lf 17477865592860) (lf 25685227179) (lf 25685227179)) (node (lf 7755433910044820) (lf 28357183502) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34021435093) (lf 7330601346556948) (lf 34021435093) (lf 34021435093))) (node (node (lf 15281266963598) (lf 27700010012) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062194735) (lf 28479367196) (lf 17062194735) (lf 17062194735)) (node (lf 128715) (lf 13081955302460) (lf 128715) (lf 128715)) (node (lf 34560391869) (lf 17624968783908) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 18094597) (lf 212243) (lf 8598481070491708) (lf 18094597)) (node (lf 16243074880652) (lf 34134096992) (lf 16243074880652) (lf 16243074880652)) (node (lf 105037) (lf 17478134067246) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 25260226568) (lf 62773995) (lf 62773995))) (node (node (lf 10615529999) (lf 212301) (lf 10615529999) (lf 10615529999)) (node (lf 15719492133) (lf 10878109891608) (lf 15719492133) (lf 15719492133)) (node (lf 13040392777) (lf 8953351672225876) (lf 13040392777) (lf 13040392777)) (node (lf 8953355324464302) (lf 7331837223405580) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 14588969297028) (lf 211325) (lf 14588969297028) (lf 14588969297028)) (node (lf 8809175004832938) (lf 14042952394780) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 111255) (lf 16247765915668) (lf 111255) (lf 111255)) (node (lf 66973427) (lf 17612083875860) (lf 66973427) (lf 66973427))) (node (node (lf 49693) (lf 21918957598) (lf 49693) (lf 49693)) (node (lf 17480431525022) (lf 11840981587998) (lf 17480431525022) (lf 17480431525022)) (node (lf 66435797) (lf 15352410447934) (lf 66435797) (lf 66435797)) (node (lf 6886012573489609790) (lf 17624968783910) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 9290325648739332) (lf 204071) (lf 14319179833406) (lf 9290325648739332)) (node (lf 62742187) (lf 14038120544272) (lf 62742187) (lf 62742187)) (node (lf 27567950477) (lf 12806281786422) (lf 27567950477) (lf 27567950477)) (node (lf 16805829165) (lf 17623895037960) (lf 16805829165) (lf 16805829165))) (node (node (lf 23529856647) (lf 214359) (lf 23529856647) (lf 23529856647)) (node (lf 8470160935) (lf 14588955371544) (lf 8470160935) (lf 8470160935)) (node (lf 32401366673) (lf 29979867144) (lf 32401366673) (lf 32401366673)) (node (lf 12956660216680528) (lf 16374323234830) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 41758343) (lf 19352536592) (lf 41758343) (lf 41758343)) (node (lf 16017949) (lf 17341768297500) (lf 16017949) (lf 16017949)) (node (lf 25473609) (lf 31733897252) (lf 25473609) (lf 25473609)) (node (lf 33355323) (lf 17615036634148) (lf 33355323) (lf 33355323))) (node (node (lf 5263726381305709572) (lf 23396675630) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 28642218693) (lf 14177443814430) (lf 28642218693) (lf 28642218693)) (node (lf 58947) (lf 16799286225004) (lf 58947) (lf 58947)) (node (lf 131713) (lf 8316591358901290) (lf 131713) (lf 131713)))) (node (node (node (lf 44899979) (lf 207155) (lf 17620136939600) (lf 44899979)) (node (lf 123565) (lf 8949631693648912) (lf 123565) (lf 123565)) (node (lf 8318657665534092) (lf 7262026287585352) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34019330765) (lf 13075507333132) (lf 34019330765) (lf 34019330765))) (node (node (lf 10876099081) (lf 209251) (lf 10876099081) (lf 10876099081)) (node (lf 92825) (lf 16513910193180) (lf 92825) (lf 92825)) (node (lf 109141) (lf 12938073896972) (lf 109141) (lf 109141)) (node (lf 64874163) (lf 8317824551395342) (lf 64874163) (lf 64874163))) (node (node (lf 49102491) (lf 21223980060) (lf 49102491) (lf 49102491)) (node (lf 33872505004) (lf 26875039772) (lf 33872505004) (lf 33872505004)) (node (lf 63051) (lf 14526160865322) (lf 63051) (lf 63051)) (node (lf 17346910781) (lf 16243326221348) (lf 17346910781) (lf 17346910781))) (node (node (lf 5372024291182003210) (lf 26894712904) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 52792967) (lf 12804933317676) (lf 52792967) (lf 52792967)) (node (lf 117349) (lf 16236883745800) (lf 117349) (lf 117349)) (node (lf 17345864289) (lf 9023989657692202) (lf 17345864289) (lf 17345864289)))))) (node (node (node (node (node (lf 34309) (lf 34560669936) (lf 8386823738390578) (lf 34309)) (node (lf 8245948290520738) (lf 14183643782220) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 102985) (lf 16515789275180) (lf 102985) (lf 102985)) (node (lf 28625477) (lf 22828042248) (lf 28625477) (lf 28625477))) (node (node (lf 10342373899) (lf 220469) (lf 9023994757965904) (lf 10342373899)) (node (lf 7933291059) (lf 14587881629712) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853485732934) (lf 14595397822536) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8460567284127916) (lf 16374054799372) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 54862479) (lf 207209) (lf 54862479) (lf 54862479)) (node (lf 8202774043) (lf 12392604915740) (lf 8202774043) (lf 8202774043)) (node (lf 6128983214411523092) (lf 15349981412364) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271074869) (lf 12939141597204) (lf 16271074869) (lf 16271074869))) (node (node (lf 16005653) (lf 26218093596) (lf 16005653) (lf 16005653)) (node (lf 33324603) (lf 27405621276) (lf 33324603) (lf 33324603)) (node (lf 113363) (lf 16247771682858) (lf 113363) (lf 113363)) (node (lf 6849983639568037948) (lf 27944591396) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 83595) (lf 206089) (lf 9023990731434034) (lf 83595)) (node (lf 10562741395018788) (lf 17483252431956) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 29043821764) (lf 7473266470984750) (lf 29043821764) (lf 29043821764)) (node (lf 16270021221) (lf 16790399767560) (lf 16270021221) (lf 16270021221))) (node (node (lf 23257750149) (lf 220481) (lf 23257750149) (lf 23257750149)) (node (lf 8527149196461202) (lf 14039194286104) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 107089) (lf 8951426721556558) (lf 107089) (lf 107089)) (node (lf 34288819919) (lf 8386131443344396) (lf 34288819919) (lf 34288819919))) (node (node (lf 11422415381) (lf 205173) (lf 11422415381) (lf 11422415381)) (node (lf 33738290867) (lf 14042147085340) (lf 33738290867) (lf 33738290867)) (node (lf 61017) (lf 17622153887758) (lf 61017) (lf 61017)) (node (lf 17350255036628) (lf 7331288541329428) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 15901) (lf 25200156) (lf 15901) (lf 15901)) (node (lf 34275686071) (lf 32241664028) (lf 34275686071) (lf 34275686071)) (node (lf 25475669) (lf 15352409923644) (lf 25475669) (lf 25475669)) (node (lf 9024618900871388) (lf 17616110380070) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 51714693) (lf 211229) (lf 9021518172430396) (lf 51714693)) (node (lf 8468059663) (lf 10464695169040) (lf 8468059663) (lf 8468059663)) (node (lf 12502469133) (lf 8879267780785204) (lf 12502469133) (lf 12502469133)) (node (lf 62772939) (lf 14319173532680) (lf 62772939) (lf 62772939))) (node (node (lf 4866635141830415366) (lf 218447) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 49638067) (lf 11840182573080) (lf 49638067) (lf 49638067)) (node (lf 15187876369) (lf 34124394592) (lf 15187876369) (lf 15187876369)) (node (lf 17343766125) (lf 16236615356428) (lf 17343766125) (lf 17343766125))) (node (node (lf 77335) (lf 221565) (lf 77335) (lf 77335)) (node (lf 96829) (lf 24190674972) (lf 96829) (lf 96829)) (node (lf 126687) (lf 28366627876) (lf 126687) (lf 126687)) (node (lf 17487962426550) (lf 27938278436) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 20003) (lf 13770112929836) (lf 20003) (lf 20003)) (node (lf 66109) (lf 11978420542494) (lf 66109) (lf 66109)) (node (lf 48671) (lf 14527778299972) (lf 48671) (lf 48671)) (node (lf 34560929519) (lf 8315766725174314) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 9293625259201028) (lf 203051) (lf 9023442586228798) (lf 9293625259201028)) (node (lf 32128196267) (lf 19358824464) (lf 32128196267) (lf 32128196267)) (node (lf 31867642573) (lf 17341768319030) (lf 31867642573) (lf 31867642573)) (node (lf 6561611424266754092) (lf 6624438924614668) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 7259959083474570) (lf 211297) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 10915272581735446) (lf 8953343619162136) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 16520780028104) (lf 27942232072) (lf 16520780028104) (lf 16520780028104)) (node (lf 63299281) (lf 6626913094231054) (lf 63299281) (lf 63299281))) (node (node (lf 6564361) (lf 21917349912) (lf 6564361) (lf 6564361)) (node (lf 8201198109) (lf 14593515615260) (lf 8201198109) (lf 8201198109)) (node (lf 31765017) (lf 28364526630) (lf 31765017) (lf 31765017)) (node (lf 66451179) (lf 16791473513508) (lf 66451179) (lf 66451179))) (node (node (lf 10351220965000198) (lf 26219704372) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 30791801541) (lf 17338547093534) (lf 30791801541) (lf 30791801541)) (node (lf 117443) (lf 18799925256) (lf 117443) (lf 117443)) (node (lf 17347441265) (lf 8317828309491754) (lf 17347441265) (lf 17347441265))))) (node (node (node (node (lf 34323) (lf 67500272) (lf 7331430006815794) (lf 34323)) (node (lf 88621) (lf 16520106008652) (lf 88621) (lf 88621)) (node (lf 14112033289) (lf 17340426154028) (lf 14112033289) (lf 14112033289)) (node (lf 26511909) (lf 27938277384) (lf 26511909) (lf 26511909))) (node (node (lf 6047406597) (lf 210235) (lf 17624968783976) (lf 6047406597)) (node (lf 5516420955310679586) (lf 17474107523088) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6020685853350202382) (lf 17481623715912) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 14312462633996) (lf 122479) (lf 122479))) (node (node (lf 13380115) (lf 207213) (lf 13380115) (lf 13380115)) (node (lf 8471209515) (lf 14041878648860) (lf 8471209515) (lf 8471209515)) (node (lf 29181184661) (lf 28356694028) (lf 29181184661) (lf 29181184661)) (node (lf 16271067701) (lf 16787446974484) (lf 16271067701) (lf 16271067701))) (node (node (lf 81439) (lf 26220194844) (lf 81439) (lf 81439)) (node (lf 16539167) (lf 17482160576540) (lf 16539167) (lf 16539167)) (node (lf 114387) (lf 17622161227818) (lf 114387) (lf 114387)) (node (lf 34560407229) (lf 17620136927268) (lf 34560407229) (lf 34560407229)))) (node (node (node (lf 6836920372497540) (lf 203021) (lf 8316593774820412) (lf 6836920372497540)) (node (lf 62216875) (lf 31506467) (lf 62216875) (lf 62216875)) (node (lf 20748875) (lf 8951422426589230) (lf 20748875) (lf 20748875)) (node (lf 12674084653025352) (lf 23918044168) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 11839114384516) (lf 202053) (lf 11839114384516) (lf 11839114384516)) (node (lf 8201201189) (lf 16513104885784) (lf 8201201189) (lf 8201201189)) (node (lf 10892384785) (lf 17482429022286) (lf 10892384785) (lf 10892384785)) (node (lf 34288293551) (lf 7331287467587596) (lf 34288293551) (lf 34288293551))) (node (node (lf 24333593235) (lf 214393) (lf 24333593235) (lf 24333593235)) (node (lf 25684698779) (lf 16516057685020) (lf 25684698779) (lf 25684698779)) (node (lf 36375) (lf 14522665423892) (lf 36375) (lf 36375)) (node (lf 8883330578753716) (lf 9020138414176276) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 15889) (lf 42790940) (lf 15889) (lf 15889)) (node (lf 25683648159) (lf 32243769372) (lf 25683648159) (lf 25683648159)) (node (lf 24422989) (lf 16247776401468) (lf 24422989) (lf 24422989)) (node (lf 8918858818762940) (lf 25260226598) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 10228231) (lf 202021) (lf 17617452585020) (lf 10228231)) (node (lf 14914706983) (lf 10877012555792) (lf 14914706983) (lf 14914706983)) (node (lf 5984585725245949964) (lf 24190697524) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 8812479994762410) (lf 16245742149640) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23526186631) (lf 211285) (lf 23526186631) (lf 23526186631)) (node (lf 32930883221) (lf 12527371054104) (lf 32930883221) (lf 32930883221)) (node (lf 15192072721) (lf 8954180064049264) (lf 15192072721) (lf 15192072721)) (node (lf 17343766097) (lf 9023435875342348) (lf 17343766097) (lf 17343766097))) (node (node (lf 14429703) (lf 215423) (lf 14429703) (lf 14429703)) (node (lf 32799291) (lf 13768341875740) (lf 32799291) (lf 32799291)) (node (lf 126615) (lf 29980392484) (lf 126615) (lf 126615)) (node (lf 13238136269760616) (lf 12942094390308) (lf 13238136269760616) (lf 13238136269760616))) (node (node (lf 91811) (lf 26217594924) (lf 91811) (lf 91811)) (node (lf 102083) (lf 8949358694788126) (lf 102083) (lf 102083)) (node (lf 33866321) (lf 28374519888) (lf 33866321) (lf 33866321)) (node (lf 34290392767) (lf 7331291494119466) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 11278859) (lf 212269) (lf 8599306777960516) (lf 11278859)) (node (lf 89773) (lf 11839102539792) (lf 89773) (lf 89773)) (node (lf 29715958413) (lf 14181201910842) (lf 29715958413) (lf 29715958413)) (node (lf 34019333837) (lf 5991532539160588) (lf 34019333837) (lf 34019333837))) (node (node (lf 2285640201) (lf 218465) (lf 2285640201) (lf 2285640201)) (node (lf 64843443) (lf 12528165338140) (lf 64843443) (lf 64843443)) (node (lf 16520779501712) (lf 31733897224) (lf 16520779501712) (lf 16520779501712)) (node (lf 67494609) (lf 7331287736023054) (lf 67494609) (lf 67494609))) (node (node (lf 79387) (lf 21917384728) (lf 79387) (lf 79387)) (node (lf 34006726325) (lf 17342305170460) (lf 34006726325) (lf 34006726325)) (node (lf 29180924056) (lf 55365670) (lf 29180924056) (lf 29180924056)) (node (lf 66975419) (lf 14318905096228) (lf 66975419) (lf 66975419))) (node (node (lf 7931189803) (lf 14594749278262) (lf 7931189803) (lf 7931189803)) (node (lf 8036082504795268) (lf 11980299590700) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118467) (lf 13487825754120) (lf 118467) (lf 118467)) (node (lf 33881713) (lf 16240641888298) (lf 33881713) (lf 33881713))))) (node (node (node (node (lf 75397) (lf 203659) (lf 8317004749506610) (lf 75397)) (node (lf 8199099917) (lf 27700019278) (lf 8199099917) (lf 8199099917)) (node (lf 5911824443228325896) (lf 6556823522405422) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32811109060) (lf 32779552776) (lf 32811109060) (lf 32811109060))) (node (node (lf 4829408839209325572) (lf 203069) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 24609384083) (lf 17336668057616) (lf 24609384083) (lf 24609384083)) (node (lf 27836386959) (lf 8458432923343948) (lf 27836386959) (lf 27836386959)) (node (lf 17074789935) (lf 7330050516997132) (lf 17074789935) (lf 17074789935))) (node (node (lf 40708755) (lf 203119) (lf 40708755) (lf 40708755)) (node (lf 5660817894048293914) (lf 16515789248540) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 32941386389) (lf 16795909023756) (lf 32941386389) (lf 32941386389)) (node (lf 6705727369736931380) (lf 9018901463585812) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 25677344399) (lf 26894700572) (lf 25677344399) (lf 25677344399)) (node (lf 8471211551) (lf 27680349212) (lf 8471211551) (lf 8471211551)) (node (lf 108235) (lf 16247773780018) (lf 108235) (lf 108235)) (node (lf 34560404157) (lf 16799258171428) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 18092549) (lf 200975) (lf 13494277670972) (lf 18092549)) (node (lf 62225069) (lf 33865660512) (lf 62225069) (lf 62225069)) (node (lf 61710027) (lf 17478134054958) (lf 61710027) (lf 61710027)) (node (lf 28628523) (lf 17616110380040) (lf 28628523) (lf 28628523))) (node (node (lf 14041895736452) (lf 214345) (lf 14041895736452) (lf 14041895736452)) (node (lf 15717393957) (lf 6062590089247768) (lf 15717393957) (lf 15717393957)) (node (lf 15192072783) (lf 28485664852) (lf 15192072783) (lf 15192072783)) (node (lf 8953355324476622) (lf 8597924872222732) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 28635902613) (lf 221561) (lf 28635902613) (lf 28635902613)) (node (lf 25145726619) (lf 12531118139420) (lf 25145726619) (lf 25145726619)) (node (lf 114393) (lf 14527765717012) (lf 114393) (lf 114393)) (node (lf 31780407) (lf 8599300335509524) (lf 31780407) (lf 31780407))) (node (node (lf 25442841) (lf 34134096924) (lf 25442841) (lf 25442841)) (node (lf 13150432353438) (lf 34124394524) (lf 13150432353438) (lf 13150432353438)) (node (lf 24418845) (lf 17620555333692) (lf 24418845) (lf 24418845)) (node (lf 6886012574028586078) (lf 14319978842150) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 52240007) (lf 197927) (lf 9023992073611324) (lf 52240007)) (node (lf 10633247847109646) (lf 12526286288912) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 31864494795) (lf 8882978632556596) (lf 31864494795) (lf 31864494795)) (node (lf 16806894157) (lf 34393346056) (lf 16806894157) (lf 16806894157))) (node (node (lf 27829019279) (lf 218453) (lf 27829019279) (lf 27829019279)) (node (lf 32932981397) (lf 14039199553560) (lf 32932981397) (lf 32932981397)) (node (lf 28105874065) (lf 58476552) (lf 28105874065) (lf 28105874065)) (node (lf 17343763025) (lf 12938336290830) (lf 17343763025) (lf 17343763025))) (node (node (lf 48050839) (lf 21915252752) (lf 48050839) (lf 48050839)) (node (lf 16793237037) (lf 24452819996) (lf 16793237037) (lf 16793237037)) (node (lf 23374409) (lf 55365668) (lf 23374409) (lf 23374409)) (node (lf 128635) (lf 16240641856548) (lf 128635) (lf 128635))) (node (node (lf 10280715588487714) (lf 14594747181102) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 5840188786643076100) (lf 13765126950942) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 54887) (lf 17620560576592) (lf 54887) (lf 54887)) (node (lf 9024756338244798) (lf 8597928898754602) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 44898955) (lf 197939) (lf 9023993147353156) (lf 44898955)) (node (lf 123567) (lf 12388858357776) (lf 123567) (lf 123567)) (node (lf 7754883078391948) (lf 17342305189946) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34020383437) (lf 11701112555532) (lf 34020383437) (lf 34020383437))) (node (node (lf 10876100105) (lf 200035) (lf 10876100105) (lf 10876100105)) (node (lf 93877) (lf 14177439071260) (lf 93877) (lf 93877)) (node (lf 108227) (lf 14522663326732) (lf 108227) (lf 108227)) (node (lf 64875251) (lf 9020137608869902) (lf 64875251) (lf 64875251))) (node (node (lf 5082103138604557322) (lf 17343520503832) (lf 5082103138604557322) (lf 5082103138604557322)) (node (lf 17342724139180) (lf 14595394670620) (lf 17342724139180) (lf 17342724139180)) (node (lf 47643) (lf 15349720840234) (lf 47643) (lf 47643)) (node (lf 129661) (lf 16792815695908) (lf 129661) (lf 129661))) (node (node (lf 5372024291182269986) (lf 14045667956808) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 20745735) (lf 12392622745644) (lf 20745735) (lf 20745735)) (node (lf 124611) (lf 17611010086920) (lf 124611) (lf 124611)) (node (lf 17346912865) (lf 8601227433662506) (lf 17346912865) (lf 17346912865))))) (node (node (node (node (lf 75399) (lf 220075) (lf 16241715630130) (lf 75399)) (node (lf 14645746213) (lf 16521171361876) (lf 14645746213) (lf 14645746213)) (node (lf 29180138181) (lf 8457054507267118) (lf 29180138181) (lf 29180138181)) (node (lf 64872167) (lf 12254897001480) (lf 64872167) (lf 64872167))) (node (node (lf 4830535840239196676) (lf 213313) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 25146779283) (lf 12389920552984) (lf 25146779283) (lf 25146779283)) (node (lf 7825252091006094) (lf 17344721109068) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819947) (lf 8596687921632268) (lf 34288819947) (lf 34288819947))) (node (node (lf 7400970914441363) (lf 215409) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25685227163) (lf 12392873352220) (lf 25685227163) (lf 25685227163)) (node (lf 8600134121530516) (lf 29967796238) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34021435061) (lf 8315763772384276) (lf 34021435061) (lf 34021435061))) (node (node (lf 15281266961550) (lf 28496930844) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062190623) (lf 16521157978140) (lf 17062190623) (lf 17062190623)) (node (lf 104091) (lf 15349993995324) (lf 104091) (lf 104091)) (node (lf 34021432029) (lf 12254897001510) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 9710085) (lf 202005) (lf 9020693538703420) (lf 9710085)) (node (lf 89647) (lf 34142485600) (lf 89647) (lf 89647)) (node (lf 14649955853) (lf 6556824327711796) (lf 14649955853) (lf 14649955853)) (node (lf 65919723) (lf 16243057784840) (lf 65919723) (lf 65919723))) (node (node (lf 10615528971) (lf 210255) (lf 10615528971) (lf 10615528971)) (node (lf 15719492117) (lf 8877339877325848) (lf 15719492117) (lf 15719492117)) (node (lf 15187876425) (lf 32243769440) (lf 15187876425) (lf 15187876425)) (node (lf 8953355323415726) (lf 14312468946956) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 14592728181394) (lf 212349) (lf 14592728181394) (lf 14592728181394)) (node (lf 8809175004832922) (lf 14180391872540) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 108231) (lf 17620544847892) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 8601224480872468) (lf 64874167) (lf 64874167))) (node (node (lf 12817) (lf 26213924894) (lf 12817) (lf 12817)) (node (lf 17480430476446) (lf 8456090287101982) (lf 17480430476446) (lf 17480430476446)) (node (lf 66435789) (lf 16247776925758) (lf 66435789) (lf 66435789)) (node (lf 6885977045520137278) (lf 6626916852327466) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 4758336132710927364) (lf 207143) (lf 8317830993846334) (lf 4758336132710927364)) (node (lf 50159247) (lf 14175560022032) (lf 50159247) (lf 50159247)) (node (lf 31863445133) (lf 8949636793922614) (lf 31863445133) (lf 31863445133)) (node (lf 6561611630829422668) (lf 17624163474440) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 27824823943) (lf 218455) (lf 27824823943) (lf 27824823943)) (node (lf 7395364375) (lf 16513104920600) (lf 7395364375) (lf 7395364375)) (node (lf 32401365705) (lf 29980392456) (lf 32401365705) (lf 32401365705)) (node (lf 34557255405) (lf 17611278534670) (lf 34557255405) (lf 34557255405))) (node (node (lf 48053911) (lf 21915287568) (lf 48053911) (lf 48053911)) (node (lf 32799285) (lf 17479207775260) (lf 32799285) (lf 32799285)) (node (lf 31769177) (lf 31999188004) (lf 31769177) (lf 31769177)) (node (lf 32302651) (lf 12943168136228) (lf 32302651) (lf 32302651))) (node (node (lf 7394315783) (lf 14594748753972) (lf 7394315783) (lf 7394315783)) (node (lf 30789702341) (lf 8458426749328414) (lf 30789702341) (lf 30789702341)) (node (lf 6381115388755739682) (lf 17623916806252) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17347443321) (lf 9020278805920810) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 53288587) (lf 211253) (lf 8390126299830352) (lf 53288587)) (node (lf 63265425) (lf 7191375148781584) (lf 63265425) (lf 63265425)) (node (lf 8318658068973708) (lf 14045642004552) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34019330733) (lf 13487825766412) (lf 34019330733) (lf 34019330733))) (node (node (lf 21242381) (lf 199017) (lf 21242381) (lf 21242381)) (node (lf 47802520) (lf 21237873692) (lf 47802520) (lf 47802520)) (node (lf 15727897109) (lf 14525079255052) (lf 15727897109) (lf 15727897109)) (node (lf 65922739) (lf 8388193296097294) (lf 65922739) (lf 65922739))) (node (node (lf 49100435) (lf 26213891100) (lf 49100435) (lf 49100435)) (node (lf 97855) (lf 17344184225820) (lf 97855) (lf 97855)) (node (lf 38427) (lf 14527771484202) (lf 38427) (lf 38427)) (node (lf 16807942717) (lf 17617720998948) (lf 16807942717) (lf 16807942717))) (node (node (lf 25144679083) (lf 16519569137736) (lf 25144679083) (lf 25144679083)) (node (lf 60661447) (lf 13767005999148) (lf 60661447) (lf 60661447)) (node (lf 28627557) (lf 17611278523400) (lf 28627557) (lf 28627557)) (node (lf 33878641) (lf 6697973865543730) (lf 33878641) (lf 33878641)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67489fa2809c921869c460c38615186c45a886a1c22f18c961f988de2d146172809c92707838a306807e0ee909e494912e48686163099c9a7278efe85986d689e8da21829ca272a9c8e130a221185ca0272489fa016802e7078c1a1f9a22e21e9c9e3bf853331b8ccd005c0166f8401b21e87e5005c592700858e71d83160299c1e0e285967298c1a156807e0ee90a248c90824279252417909a49d9202425927247a839e17b9c9a70e855630d802e016821a09689fa2809c920058bc631987e61f8887a203813a318801a3828bbd005ca0272489fa30d8316707838a306807e0ee909e494905e4269276480909649c90ae8a7813a21e87e61f68bc2309880e7278c623238c5e3bf8e0a72a8d8600540a7707838a1659ca6306855a1649c0201f83ba4279252417921a1639c760e78bca2f68be22fb8de637f8e327269c3a3a59caa84ca29a72780a63bb8d06342887a11784728a440a70e7855a1649c021639c761659ca62f28bda2f88bee3798dfe7269c3a38c8e9672aa29a7279c1e0e28c1a01f83ba4279252486a13230d85324289232493912e417909649c90c642b850a38da27e6f883161b5a29e04e887a343845e1379c46186860a1859c8e02987721228f96728629f707838a034801203783ce711847e106627f280a27d8a6dc1e0e28c1a01f83ba4279252486a13230d90a248c924e426927648099ca6748efe38d89fa2809c928a680166f8808e1f9887a2378cce84d8c6e711a21b1168415005dc1e0e2807e0ee909e494921a89e9ca230d912e417909649c91ea42b83161b5a21a00580122ef8ca604e621b30d9c1e0e288560f3870211fa21a723629b3178cd2203887a1f5627b362a27984cdc1e3068d863728dd684c62971fe805d38ccde62f88bca707838a306807e0ee90a248c924e42792524178e2e38c8eee3bd8efe2809caa7279c923758d06342887a238845e8a4dbe271183168a3c0de04e628b3bd9ca984cdca27278efe89e59cf31ca131671c58e7078c1a7298df67078bfa3049c9e3d08e5131dca323964c173089c1e018808601f80767249c026f8879a28c8c1527fc38a306857a0eb40a7707838a01f83aa42892324938c1a67399c68a283f22eb8bb231d83ca0f38e2e38d80a639b89fe1738b064459282471628b707838a004a2870f3a28330d9c9989fdc92023a22d89ecc6a330627743190ae0fb83ea2eb80120f36267724a26388987e540ac0de7079c8e0e2902a0fc83ea31b860a8989c9d40ad09670780760e283aa70e90ca40a90b24259c1e01d9c8e8999c9e89ccc1270662671569c1e0e2a2667298c227068ba60f285b616e9c5a0e78df673f8e5215286e286d626f2b48aa1899e266707626b0248a320a1626715ea26311b9c75897c09286452074949205896cc7a34262570c082fe01762530e490ae43183ce00483f1416d276416624f433902e86e624b31c9ca1408d02200862470bf867d890d026008623f37d9ca588ec25288dc2c617f432f0cb81c588ccc962d14f233d28f2284d622f27e8a02724a22b1e68c1723887e51edc7963058a021ed622723688b62d150ef49c90ed888cf961dc4f632ce88f53d4cf522c58f61887c79a1f9621b3e58d71885d232493503b40e9221884d27242b620f87883f540bd02e42d620b2ef903a47e49371e780ae24d8c4220261bf86f9c45881cc6e0fb620331f8c822d161ff31e8d7187ec04a100855187dd0b287cd27643261ef087851987ac0de0fe8c6631c8c6e7289c9e371a1e73d08d09346c482711847e127849a34650873e5901940dd03642161e349c90c5877d0b223fd27643c48f323f8b1223c61db2b68851418d1ca41861d7417915f494915d874cdf615461cf486a1cb494909d871cc1201f83b9870cc9a041841586fc64671d4d1b6fd9ca203e8c921044d133448bc634661bb0e480a212183cd074cc263d341cf073803a07461b77079c7615d9c0186cc09e30d83cd725c79602187b61eb9c962058a027005c97729881672561af0418b4586ad25e4989141869d26645cd24645c61a32e4a179867c0ee116815d683cc9235d5a0b6829a0e2a8619b32584113b8cee63b88bf5857e15e0d0a1970bd805d215cc360f4484b2158a7221261931e68a3230a87e5863cf924064c8f3008e963184c8b3238c8a2d1618b47491a34a091a1861d282474518f21c894940fd03e46361832e487f221889a624f617f3b483fe1b8868185ec7f225161773b78fad85cc86223a4d7f324841935ecd7e2f58d7985bce861de616b0b986a218b467b3268b4519dc67a2d08675859cc6e330616330c8c7234e615f0ac82f20d0615b3378cfa2fd615785596d21a59629855c69a1b097f9854cce233f8bf5853c2fa0cd614b1c0a14714385cd850c50e1a4858984fcd9a364a09155ed57a5f28356570557b0e0836655e613b2e08b86655613703a80f22d161330e4849218283ed73fc2321535c1b0e283b16f7dc1a01d806a6f75c1b73f8066706612f0228161) (ReplayFast.packedGroup 6 0x31f8dfe19386723b486621539c767119c8e156859216584227009ca601f8c1a0ee9096429927247290c645899ce7288dc638d84726f889fe00683e938ddc1e7298c1a3428d12309887a7249c9672643170968016180839e707838a67299d20c5887a88988e67249be2307808627f8fa638d831271d858e191863611b854e1be9c462f68be237e8f4a3cd8cee2d18faa49388620768d6e04d9ca24158c72883582747291613e9dc1e109843a86f4e37707838a04e8e3641749ff03480de0359c466fd845e321878712d84110c5c25a0058602707838a0c5841e11b845e11c9c761a09c466f88076037878627fa23a0fd8c6631c9ca2726a236427925244b8fa647c97e30c486d547cc39e707855a15ea23e1534fa73bb8d062f08c2235c9ca63e5a28927fdc1e01d90ce494909e47c47871179c4611c9be20379c1e01d841e86d4317005839e70799ca6748316191865a3219c7672389fe10480ee03e81066f89bf62d1843a1e18dd63719caa728a1761298f6a5f8478771d8d123cc878527fc0161919c76321865a096839e707838a11f84ba12d9c3a7289bf630e80a227f8d0e2f28bfa309854e724855a02183b60f38d17884909527fdc8e37587871e19ca90c5c25a005839e70799ca711831600a89fe108842671d9be21638636023808a1539c8e7249c022f28be237d801a3458d0e7298f4a1608a0205a8a4613c982527fc3160189c460058602707838a27f9c761a08fa670e91f2425909e49c9252431905e88e8506076a2761219bf60819be2037831204b623b707838a11f84c289283ed47ce2367264fa7707838a3719c9a728a23631c909649c90c60fb848a70e49ff09680160e7858e18d854e7238bca2f88dfa0068d163438f363719caa3e99ca23da84ee5f84317711825a005839e70799ca674831627f858e18d854e7238bca2f88dfa0068d163438f4a3cd8f223718b4672a8fa66f89ca203f8f6a10984da5f849ff0c580d27118016180839e707838a71d842227f8d123719c9a7288c0a31c8c320fd90ce494909e47ca236003807e2ef9c02379859273f62377078e0b3029c1927fc0167119c760c586023829be288d831671d80161a08e0a27f524f707838a141847e72683ea302902927fdbe27119c1e71d84220c489fe14184be6fd81e252849ff6f88312707807603499ca67481da085812e03f905e2d192523cf909e27f9ca5382d9ca674a1363cc878e72a4317711831605b9be10c5dc1e4939c761088016180838a01d80de0c58e0a344431770780764939c76108825a00586020e799ca6748eee88da23a3438be22f98c821538b4616485962de9c0272983160c3962588ec25a00586020e79c1e0e28bca2fe854e15685920ee9c02427830e494912e1b562370379c1e01d9c76108a1b70e28e0b3719ca23828c725f6d02a0fd524f0968016180839e707838a16386361539c8e2f28be23438d863758dc67269caa728816e3da8c3231c84926f88d3610992360fb9136436425b0059c1e67299d2012802e08e825a107924e71d86461939c46109842a6f8907e727524f107801670799ca674843a108843e6f89c46727867241fc16e239c8be2398b45382dc1e150cc0a726425b7078232700807e005854214d823a086805a00b86020e299ca674924e71da1b65f69c9e0c38e0a7298c223948eee3b486d644b9252427907e0ee825a30789fa8994e0b707807e0e28c1a38257db08c924e86d9c0271d801614d821a88d9c1e0e2a1c64289232420807e0c38251493dc1e08c9c0201f801614d86020e299c619186367119c8e00686161609ca638c9c9e881902b4338e37494909e0ec4e3311b861b3d086f9185dc1e0e283ba4259272431a2060fb83ea7278c72038846e7289bf613197d90c5d9ca67489fa2809c92309a261006c48270e40170e79c1e0e28016186902a15285462f28bee3798df600b82327299c02306807e16083ba42790a24949232486924e0c59c761ba86f2115846e3bb9c467278e3631b89fa2808cce0069c910c5dc1e005839e40a854a37d9ca615182327008582186838a306807e0ee90a248c908208e821a38c85fe0c582c66f88616095502b1868016707838a1759c8e70ea22e1ba846a115846e6f89c46727848231b80de40aa1e20fc622f175a223723878271d621b08ca133022827538cc61a005839e707838a152854637d821a08c9ca67008c1a01f8582382c3ba4289232420a239346cc36318461b005839e707841e14b9c46108861914bc41e14b861b1ba9c7514bdc1e10e843e14b9be1005c39e707858e71d801610e842210f9be2711852f72780a703b8c86886401770785967298c1a1649c0201f858e71d855a0e7838a0ee909649c90ae43180a6005852e15585b61759c8e70e861a711845a03ba21a1028d1a32484b67289bf630e8c8f02883d5186c48218283ee0fa8bae00483d514bdc1e0e28c1a156807e0ee90a248c90820e7821a08e852e185830e0964617016802e01299ca)) (q (ReplayFast.packedGroup 6 0x70e85ba2eb8bb6319847e707838a31c8c6a7119c9e0e684b61178c166fd80a20f590b249d90260f28602181841671d80d2008821e70085ae11843cb11f9c1e0e29c3a2eb8016716800672385ba31c9c4612d9bf602883d642c927643c8c6a727845e2ec851e156855e1869c750f1c1e204c400f003a28270e400f0019c8e11f80167169c1e0e283ca72783ee728800e47e913643090da27f83c50fbc006723847e0059c5a707838a12e84c67119c3a6fd89fe16e80a2433902e0f5400f0f29c9e0019c8e11f80167169c1e0e2800e49d909a43290f227f9c4612d9bf670e80a216e83d642d925244c922e0fb9caa11d86021819c763cb84561bd44770059c5a0019c8e70e85ba707838a146841e10f9c763cb847687b9c0216b86f9146c01671680067239c3a16e84b66fd847e707851a1579c762158f660c88741146c38a146800a0ee49ff0e2861e10aa205003c3ca7278006723847e48a800e72a83ef3da8d8e34d400f726922a0f29c9e11f9c1e0e28d8a34d8f662159c760fb800e021807e2ef9c927008de630a85aa31d48573cb90110f2c3ca70e46633da8d9634d447715686f90f2c00672380167168c227268c160fb9c7611b8f4211d9c46187847e707838a16e83ca42b90b249c927642590ca0eda1ea0fe856a6f880d20389c026fd808a14fc20605744770019c8e11f80167169c1e0e284b612e8c866fd9c3a7288d0a02885ba3618dd62159caa42d8f6a494922e34d43ef0019c8e0059c5a707838a15783ee1089c4612d9bf670e80a216e885634583b50fbc0167169c1e1578006723860611f838a0ee909649c90ae43183ee0f1dc4670e84b616e8c8e6fd43ab0f580120fe425b11d8259001dc3a11f80167169c1e0e284b2711853e7278c1231b842a0ea866214389fe49490ce0fc800600483b234583c527fc38a42790b60ec80020f14663707842a304838a881a2764339272494909642d83b2000a28514fc66271d84b2711847e707838a14f860212f84c26fd9ca20388c7230ea24e0fe466312c9c460059c5a707855e10883a914fc0167169c1e27f83aa156856e7298f421bc43ab12c9c4670783aa19890966fd9272135853e72849ff12c9c460059c5a707838a10784be1309bf67288c7230ea1ba42b90b249c927642591ee27f8ba67298c1a37a83b60038bbd2e9cf421bd49ff0059c5a707855a15b86ee3d09ca5118c4623d086ed0eadc1e0e283aa0eb8062021807e01d8c123069c927009be27279ca6238a1911f9c1022d1417312c8c86103416b05a802a05c47873bb86f1193c39e193453f31c853d1b5cc7212580e20fc466302884860e286d60f38ba62eb83ae19886151b5c38a42b90b249c927642590ca0eb8baa185464f08c859e874461703884860fc453f1228c3a894431703e87850c3dc1e108838a67383ea72880e21319bf5006cbae0f54017005a22e00640170069c3a1759c8e005853e14a86020e79c1e0e299ca67499c6191864e1929c46120830e0c59c9e31ba20643390da494913642792221859be211a86d61f9808a1be816e0a18b7a84d47e7707838a700807e0ec46d711a887a3338eee1be4617707838a7239c3a120a206433925242780760ec4317707838a67299d211b83161859be201d89fe40a83e9185c8e609643177079c0238c807e7298582185430f00685d672380161919c4614a9c1e107842a72786fa3cd878a72a425b022816e3c886f9006c0167078316727801a10f842a86f401b0c59c9e707825a38d9ca63068016180838a0069be201d830e71d86467118c6e03797d90c3dc1e0069be201d8316727825a38d9ca63068016180838a47c8efe0ee909e494912e5f8401b0c59c9e707825a38d9ca63068016180838a006846a1169c7671191f23bf8c6e1f983ba425909e49c9252431921a44b83f633386d603480e221e9bf60818162022830e70047e70c59c9e006845a7118c6e0968e36729846a71d91f27078c1a00586020e280060fd90ce494909e0eb401b0c59c9e0968e3672980160e79c1e67299d20068062021807e7249c021e6859273f8bca37f8fa671d91f23bf97f23d78b7e2de87e53e9c59219286fa0a18b7a197cb4684d8fa5006c25a38d9ca60e79c1e67299d2197801a15691f2160854e71d9c0237f808a0a182761be82d62de8b4684d8a363e9c8ba05b401b707825a38d9ca630680160e283ba0069c46191865a888401b4279252486909649c90c60c59c9e707825a38d9ca63068016180838a31ba2060fd847e00680e27239bf618d820671d85063bf8d86859465f0c59c9e707825a38d9ca63068016180838a192866e1979c767119c8e47c8c6e00683ba0fb866387890950c5dc1e0968e367298c1a00586020e286620c58302192866e0be865e71d9c4672391f2108801a3e983ba425927243199ce0fa9ca203780e26f89bf611c8206131815e00981c53e9dc1e018808601d9c926f888e211c816d38dc39e1658df615346630968016180839e707838a) (ReplayFast.packedGroup 6 0x48c90812efd2722ef502349c9021470d272489506b49c90692efd1ea2ef51bf47d8bbd46ed1ee2ef4b074708b05422d1c62c14a6746e8a6541ed1be29942ef42282ed089d07a089631b30d83d30e383d1671cb826716317196840e2f8840a01285518c4c59637d8236176854d44ccad22dd91318c3c2a60cd4f7b2e28f7928dcb7a28d629b2b6a28585ec9b285e50db3b1a2991edc39e436408302087b51b5c3921b543170e68315874c39e874619b0e6a19985dcb9685d518f2e4918d35fc39a35f47d71e687d51f8c79a1f8423f27d823d102c39a1024a4727a8a4528ec9ea28e4a4327a8a4121dc7a221d47db1e687d91f7c79a1f7493f2e4893d202c79e202441b0e68419103c39a10344170e68415104c39a10449432e4894124ecb9224e49472e48945252cb922524fb72e58fb53e8cb963e84faf2e58fad154c39e15445570e78555153c39e15345470e78545152c39e1525cff0e79cfd0cfcb9a0cf43332e683310cdcb9a0cd4fab2e58fa93eccb963ec62371d2a235380ce7a38040a70e680a5870c39a870630b0a882d90d0cb9a0d063071fc89b6214489721788958c0c86223d62ff2ec805d8bec1a68bdc2fa1d4833b2e68339729dca63a862f32d58eb239aa2e528dc9ea3908a35427ce4238e90ad335ccd67264bb32e6909d1b4ce262788b721b48f0a0938bb18bbc192066805d8b9cabe3f9a2e58bace6e3a862e787b8f098b8e1aa1e462df2648db58b6d14e1e462d73b38eca2fd62d32c68b423d7516f498916d8b3cce63358bf58a1c2a60b6617b355a1794a4c34e8a1522348892918b2cec61daa2998b1ce3e39190ad8b0cea6495a2bf4a58b8a4a48f71448ceba2e2873239c8f71215c85644862bb3ae873270062b72e58d4e3e88fae2a58e861db81ae48a51df2e687f226d91dd8acce6e3a95be32b59be10fbcb9a1d983ed8abcb9a35381aa3e88a9648a617b2e6a1798aac152017617b070a179282c9e2282503336e925e498923d008c02247290316f8ce4a6f84a3f27a8b7a28f44632e584618a9ca9a0b65247491926546bd1e246b517f4a5917d14aced21b785298a8cb8a39aa2a140ac39a40a62a33498db63de8fa648e629b2e5a2998a7c9e22ac824e3888b66283513327a9131148c9ea148627f0dea27d8a6d00a3548fad491cdb6490d24649062932df8cee3d3628b2df8f4d28dc7c628d452f1d68b9614b62870de97798a0cb9a14b614f2e6a14d89fc36a5625be327a8b7a6f862772df8f5943ad15243a626726ca1a1898d2a2439d246439625333b8b7e3d7624b27a9be187bcea249fe1ee49f623f305913d88ee1b63a862372e682be0be834188bcb7a3d762232188b45883c2620176207354901d87bd28249661eb3ad8e1a879c6a63c24ba72e68ba5118c74e11861df24981cd86fcad646961b74689259864ce223a8618739a89fd85ac5ce445c62e445a1474a09121444d2964444d5f3579c99729cfa64955ca31fa91b74a591b62995c9b39e8e822fd4a3f2b58a3d453d1524535c974a8918b4919189724ccee27188f5723ce4a2de8f55716ce1a3a85c3b39ba145700c50e85a5bf72e6875a8535be309b8a3d674cac6673cc523a959c72ae89922e857f306aa1815f8c9f22d157db84d805d493ceca3d5522b26e8945446d26244652234a59221181c6064a4522344e879147eceda3b58bf5380c9f23b58e0147ccb963b7875a3ed51df06a893d469c9ea2dd8a3d458c9ea28f51331ee8a3544bc9ae21888ed43dc9ea28d50f347891dd436c23215150d33478db5432c50e80550c73578d662fd50bb3ad869e3c250b71439ffd14ac52a19f50af34f8d462fd509f0bd81920cc509347791e2452502b3218411409d1ce3e9d2964a44f233b48e332df8cee3d645431b28541379cb8a39c871a3dc4c8f39c871a27f4c771fc8851305d28249f4bb34a18bb22834bb74698f0a49892852ecd2624694ba71d282be85349ff2e28eb23f285423dc927e215d2824a64787861927d1d0d282424461f47791e249a46074a59139150cfca3ac8f0914bc2a685343b302183b1148cb761ee8a39146c0c242b927241044773248d71118cede0fbce863ea43cb3008e9631643ab2f88bea08e85510c3c08a05b401b022a13605740170ff86f9003d0ee425400b1568785001c006723847e0059c5a707838a0039ca615b8c1a37a801a180861e1819c4671d839a12d84ba6fd9c3a72880a216e8c3a0f590ae42c927249d909643c8522002821e0ee9c02168852d006dc3a0c39c460059c5a0039ca637a9c1e15b8006723847e0e285ba14790f648c90ba434801a6fd84c67288c7230e83a9006c0e2028801a0fe430f0059c5a0039ca637a9c1e15b8006723847e0e284b612e9bf670e9ca216e80a230e851e87783d5003dc1e0c38542003430f0019c8e11f80167169c1e0e28c662eb9c3a16e83ca72884ba13183ee7119bf6727861e02880e23088dc60f590b249d90ca0fa830e107a1e671d43cb0059c5a0019c8e))) (q (q (ReplayFast.packedGroup 6 0x95ccc9212e841195bc03205741d32de8e4207490f57a1c56e7a1461f1878ea595ad82a0f79885959cc9210365635a396da14396b5957d89e63a850e632655b32484ba1035f8f7e3a55a10a8426752655b7b2843673c5f8f7e39e9a1109d2180ce0327e1842a7b165570128285954e1368cb815d953c08a0a1654b00c80367264b6f2db812a0c665470dd953d950cb7a3398e423d3653f3eb8fb23a091f994ecb522e865372d489862e865332d4897a2e841b706f81b6017652f02380e6058652b2f78be635d65272f18d75427cf5a4278f55948cc22394651f1528dfe37e8fa9946ce5230a8a39945c026058651321c805d943c9462508a9a2cf8341148cad2148650b3208875941cad2214632f022808e28e4f7f34b87ea217a32e3df62ef933a2ed427cec6335909d8bbe2ee940e4ce0cf833a0aea19593fdc9a3ec64fb03981c9357cfaa3578fad93dcc5e93cd1c642a64ef3aea2bd93acb3a23a64e70be8339938ca7a2a6884d937c9c221264db20081a224f64d79338545934cbe2396646739aa465933c2f20ac8335932e4021eb64c75d58fbe5d661c70bca1c53a8cea249f8f11930cb7e92fcd023d664bb388a4b78a7824e1a8850e44264b3317a4af030a2bb413920d215e2ba215912192ac92627564a72178915924ccf23d663233b4867d78dcb3a3eb51170aea3211cbc50e1cb9116924594f1579e35617d94e34a985d928c1a60cf507b41e8ea5728cb86728649f33c8f51926ceb632b8f0d924c29a92464972f88d0d924c72e70e648f3f98b5687b51af39b91ad922ceda3ed6487283910b4428589920e1ca417647f272884987bce1a87b647b2f68e59485cc52485646f2afa46d91dc09288764733de90262e8646f2ac8ace56e57d72d38a0d573d5ce0d697d591ac50e53c64673f4a4618afe2be2e864632d3a389917ce222d7a389916dbc23bf9bc9915c7aa2825ca73ac9ca63dc64533a8861f1878ba1634ce6a39b98d1913c46640a51af2ac8e162d8a389442d1ae44261ef87ba1e9912c7f226c8851911ce463d4644333ba1718afe2be473428b2df8cee23a427f0a2802e09f643f3858ea190ecd263de643721881c2252643324989d91b4ceb21b4642f3ae87363dc642b37d8e59909c0ee104642326a8941907c7a22d1641b3538939905c86223e64132a783418d9c7368d9640f47e8fa114ac2fa14a640b39a8ea1879ceb687964073b7867d900d16642a4d633588d5a2fd63ff30987dd8fec2f606d83318fdc1760cc507b41e92698fccc2a1f5528f18b912b44a928d8fbc86a23e63eb37c8e518f9c0e605763e33b78fb58f7c7f224e63db0aa82d98f5d1ca45b8e998f4c4d26834cd73398cd58f3ca762a782d98f2c08e1f663c72cf88f58f0c08e30a87e18efc5fa1ba63bb1fa92618c9cb4e2aa897a1eaa3258edc1a201763b31f88c2623d41b306c81ba01763af3b486de3d7617326aa1718b9ce728b963ab46291d98e9c7f227563a331e8d0d8e7c7a638190f58e6ca9625263971d983358e4ccee26f88ea8e3cb3a3d7638b88e8a0d8e1c08e1f7638303981658dfca9e0cd637b2ce88f98ddce861d98fb58dcc75a8dbcede3ea636b8b58b458d9cd263dd63632988ea18d7c08a057635b2be8f6d8d5cbf621b8d4224e51eb31a8bfe3178cc647a92018d4c6722d1634f0be83418d2c04a09d63473b78b45408d0224256343322893221d633f1fc893d8cec86a23b63373088d098ccc8662d142b70b082b5862e18a281632f725890d8cad11270e632728291a24748ba140fd03e49263230ac805d8c7ce6a8b9ceb23dc62b72cf89498abc3320be87718a8ccae36c627b30a87dd890c17608561fb2188939398cd2a2464e573988bca39561c70ac823d184c6122c1615f3b18fad673cffa67351bf00891bd4a0cad24584e9b4a08e994a5cec63ea5283296882949dcd4e49ccec63e8509f4278fa1498c85e243525f02487dd494c86224f473b349873a3de523722b8b4548cc7f221042b70ad805d48acb568b952278aba2b5485cfce8a852132e6a15d198cc3219851f72e492290eccc1e0ec45432dc8541478cbfe89e41730e68171185c38e1855153013a1f9149c38a871451f0e5851d0fcc39614943cf0e383cd0f5c38e0f543930e483f10fac3920fa43f70e483f50fec3920fe47af1e587ad1ecc7961ec4a132788a110ebc38a0eb43bb0e283b9244cb862444a0f2788a0d281c9e22814ba32e08ba13dccb8a3dc4f772e28f753dbcb8a3db4f7f2e28f7d247cb86247491b2e18919243cb8624349172e189150edc38a0ed512b4549129443d152443507b478907945dd1e245d504b494904946ed27646e51ef49da241456d276456509b49d909947ad2764854a674988a65472d26249751074989105422d28242242274a0822545ed28245e51034a09101437d2824374b074a58b05447d29644750e34a590e144dd13648d51c744d9211459d13645942ef47282ed466d1ca46650774729075413d1ca4135083) (ReplayFast.packedGroup 6 0x4b9836a4d454270da92e5502d42650287aa5134873065887224f57d32aa8ba15e7c98e8a8523326c92313c4ca321f8462b1d5a36d189c62a2c086253c1cf062ba8f11409cba24098f75573c03a05755b70238c2688a55836c084226d3557b2e7955955ccc920c5556f9969a0667a843e6894ef76f09b7610f9ac90fcc0ee913435b0e7839a1a143470e3a1b1003c6122e584ea140901a0d183f218086de989800d0d1c5ee2e68b961df85fa0fc835a2ca8b262c2867e1a0859603b8f569138ef60d1478b93c8c59003c00e1689aca01f9a811ddc03205b43f32e68b960fc877655b878a6cf556f0d6a63e2e5878a1e39b8a4068dd655c9af603b956e102557398f9b7e10ca67155bc4ea18450fb03b84091ddc7761e2d79e17c8b961e290fa0d9872657250fb2e58b9a55c870e560478b2e58b9a0e083565e8870e5f4477798f8b962e6878a43e877617c956d43ec78a169858e168855a6a79a6a6c99b8601f821e30683ba428908298f855a2e692920948382405c3565de478b168835a98f8b922a48a6e1e29a9e69a99be184820608482da6919b7a0b390166df842a6bd80ee956840a6e084f2364890a56d50171e2835a66f85a269a86120b382126de8a6e2a482da2e58b9a4059b8a2e7957a3f595c91e2cb9a2e583f317b87750d6e63e2c98b962e68b0a99da67a16986120fc835a1e286f63d39036667877940ddb0e6a7478b0fca67a99d8b961b7a6264049b8a6b2863a9a0435b99e90161e29aca0d686de989435b99e878a67a85a2695830a4059aca0fc9a9e1848b962e6877a1dd84f217c957a3ff83591e2e67a405861298f878a40d8c8613a840d40dc3f2184a6762e58b9a9a090361de877613c85f255e8ffe3f595cd40dca8a2a38a9229b9a0a1099af51e2e67a40583f299d86de1e2863a989a6811e2e6266e243f399e85a2169858e99d855a2e6878a9919aca6a09b366f29a369a0830a01c821e37a84429939bc2180a5f60fc9a4e43e832240d95f60e08251993c6fe993a679991e67a1bfa6461b7a64f995979d6c3ca8a2a38a9229ba64e68259f36c399f210a9a256c3c4261109b0d6a2d9ea6a284366ae50173cd90159a0db1e1099a3599fc36a0de957599ee67a1848b962e685ee13a85021df901a6cf878a6dd667b99d8b961e3a67e67a9a3610fa67a689667f2e5a65a10e9aca99ecdd6406667798fa67155be67655b83825de66770d5836656266732e6929299bd5d20d9962999acdea0fc400f15685a216385a66b29a826cd9bca37a821e30683f200383b5996e65a110843a6d7666741380b9998c0c241390a5997cbd6343665b6a584466ae664f1109b7d667c4f2406557f0d595d1405cb9637590150d4d99e3f899810d1e64e2e683465f3836e55f43470d18352571664b0d595f5989cb96989a64a3fd8fca663660b3d5a60a3d766572a38a92994c58e17a645b9168efb3be978d916c34e916435b2e695fa557835a5d3664f2e69566580835a5d5664b2e5a6266688fe266266472e59011916c366596616331a8cc56d9c90a8584efb0de95d53bdcef66d99b763bc9b5d3bde45a3be8ef66ee6643077809a02e6637345a611184cb9a98d460f183861198fcb9a13da6375e9a63698ec37a0dc94d998dd7a62e698bf57d838652757a70d7834e0d994c538bcc1a37a8e2d5e7cb9a5e787261c6870e5e5579f2e58b9a5e998be1c2979d5e9cb962e687021c597a598ce48204b662f0c88185983c09e983451f37a851d98ac3720e195f5664d0063f78ff266443d302783d1989cb963f5a6234008fea664661f2e59019986cc3231766170768161984c0a2128a60d007c3f2007a209983cc3a0f3660b33c9019981c0a230d83cd980c0fa35f65ff31785cb47190c1171c5ca29885c5875c07a1eba1d604c65fb01a9c1997dcc86117831597ccc12979a5ef8738cc597acc32302a4f6979c076706592f4599051505cd2e3dd49131fa896224454135059412017590b37d854d640d90a640896264b58fb26198f9978c95a25998fd63ec96e26498f9642c95625e9909352cd4a1ff8939977cb7621889aa33a87ce23a631f3efa31d8dacb7e8da65db2ae89622e865d72aea5d32d58ba18d9ceba8d965cf2b18c528f565cb4a892a646290f22438a4a2e865c72b5826a0b665c32ae89928af55cf573998596fd35a314932d96ed24247665b72de8b7e88765b300c804e2df816d96bcc2630a8f5196acc929095e9b20387ad748cb7e33e8f5973cdcf27a69f7e10e9d217a6c4221099d4573cde9a7af842e73c65a79699ede1099d5d969c42e1089d01968df9e74b843a7a96577968a576749842a73d657710da575968dd667b984267e95d3774d842e10e9ead74ddd361089d09967c206084893d966c02a0128279962cabe261a5897f9dfe61089f25965d46a31493f9964e58e96493fe26193ed964c99225e941d963d45a4fe896650b658b3fea451961dd721099fb1960cc7a107a57f3718d0d95ec3de7e565771109e9d)) (q (ReplayFast.packedGroup 6 0x8b8429b5e986be0a68e1a4078e5682b84f61be429b5e981a20d383665c3a7c29ef8ad61af83660d38b8e5ab974e39b87160a6a7ce8b899d29f167cf2dd894e26b89c25c9a7ce5bc67d32b18c521fa89e241e67cf2b18c521fa8eaa41e92862bc8ae23c267cb8b88e9d9f1d6f21ee88499f0c5f69efc3560d9834e55667bb0d9834e5c367b72d890b99ecc71e1e461ab86a99d19ebe2562d167ab219840632763eb3958b3a2c5a3ea1f38c2223a67a72d5a4532afa4519e2c6ba5b767833888e9d9d0ce8617a6363294a361068cf060d9834e06896d25d5870a1a78eb62daa64788f8f09068c1a23c1c34e0d99685068c3669e086be2da8e1a991831e0d398be9e296ae1c58f065d3a7429e941972728d4e86887f206581a221187ca01767a713f96293c1c6be3868cae3c1675b294a7599e0c3669e067a324d8aa13aacc522b191ca3aaa79f29699d19e6c35655667971e988499e4c24299e678f32b974d9e2c34e5d684621d38e86407a787372a3e19e0c34e5d561e7879a7799dfc6921e4677b2ac8b5e28167773a1874e8f8677330987d53a6cac63a6522740292259dbe2e28ac623f88f87919dac60696567672da90b99cbce4638f8bf5898e26212b51ab45fa72d3a6ca0646a91a245c925a3a667633b7a6c21a08c9a21d675f3b88b459d6d1ca8d845db1768aa19d5cbc235d62971e7a2959cae2d69ca675330988418e7d05a4114eab472916e3aaa39e20a674f3a187623ed531f217931d9d2c34602785199d1ce4638f90c5881cfaa8818fb59d0ccba3c1673f39091619cece4233f8f5d9cdce423398f5d9ccc9b686864933b1900a924672f25681829ac672b3d68f5638ea151879d18a46a528f4a3a1e59c9cbce2fb8e513a3cbde2fb8e8e9aa5b272f7879e2f987a26c9638b2aca3899c8daca6a0856a6cd671f96b87d59c6c2321544bd32f48bea3434def37b8e522f08e8d925c1061064bcb2f2a495229cc86105489f2278ae6229671708c859215349232488b459c4cefe845670f2f18be2394670b2f18be239366e7116a6e59c1ca6e2d167033088c2629166ff2ac8ac664366fb217895634ba5ca3de66f71fe88519bccc8610366ef2b4a4499bac95694e66e703b81658edc1968ed66e320089499b7cec63d666db06b894189bcb921fca26d9b5cabe2d48e22862647f1e9a47d9b1e6c649e66d31cda2bd8e9c84e8e988499b3cc2691d48731fc8871862c97a1eaa18a2e866cb250894a1fc89dd9b1cfa68c766c32e58ede86b8681934cbc693466bf3888a0d9aec3de18c66b71c18d2a1e48db649091453c2c6be3868f093c1c79288f8f0540fcd2a9ac903e36c66b334aa4a59abc02600a81c540cd0323a94cab15485e9329ccaa32991b9772dde676d842277266ab1e789ee2a866a732d8db19a7e69e25596e99a8d2b60e19351053d2fe0d99351050c142053805d8c2cad6098a3099a7c95225e97259a6d34a0d992f562fd7a662f419f067a6859a5dda615b9d519a4c53608f668f29a8a860b6423f0a8823d9a2c2aa02c62a729ca2a59a1c7fa02c462b1d5862a881a3e199ecada0b666772aca19199cc98e261895a542665b4a6a14618b531f2788b5e42240cf4cf934201740cb4c7931a017400303280020334e9f3a78a4e3aa66574958fa693b5c97348938b3de9c9692953874e1938a017623b2b18b5e1ea8e2288e664f1d4a14d989c97e989664739a872627f633f26da33d989cb5e1eaa62598fcec63ea8d5e29d81d1989cace6748c524969266468917228282ce20d65f33a18e7a153645f2b3824691765e31c387025af65a70af875e0cf65a306b8d6a25165971a587912e2cb8a3e991b62bc8f71915cb5e915658b0df95770e094c5524d4920d78366526549355d8386524649b110a5f1919cabe91963932daa4991cbc2ea1cb59cf2ae99cd88acb1288a59bf2dfa391640cc8666f58fb63e9901944c96e978473b39c87390acc2b20cc49e72b3a2b1089c9e608964ef3f5a4ed5f4cb4e5f44f1330a8f118e5c2be8e5452b1d285290ecc38a0ec4173117817193ccdfa2f88bda35d8dfe3ed4a372b48a3593bceba1c38f7114ec53a3804f7339a8f71913c946250880294463436718992476924236e51fb3a08e7a47e90ae3eb626f27aa26d88ee23a28162a325887ea243622b03fa34186cc2fa2e68ed22df8b456e2c2fa0cc5b871a7a4994f4c79a1e78ad221053bf6e193be38593d16e1ce2238694496cbdb2e6ae856e6ee4bb73898bb56e0caaa2d88e163f98bb72ed8a0d6dece168475b4f1e68bee2f38ad628e90f609b8e516cfce6a93b5b2735c89496c3cb423d65b032d4a5896bde5965165a472729a4569ac79a1e78ada2135a57969a5a1241c90646d5a4f95d843e74d59eb1998b45503ce8667a428b26a82894fcd40e255897a4fc540f50389624fb428b1e687a20a25a471e6879e2b68845689c9ba682c7a21e7a41933cccf21b98f51667d00666759eb0ab8aa166fc45e343599f2fd8ffe51a544f) (ReplayFast.packedGroup 6 0xfd587761d8ff63fa986561dd876400986978ce6360ed477f8ab877d787cfe69e95e0b5f2837a57f58bf400861d068cfea06857a75e9a63a62f5d377829d3678c857a1579e41782de0a7879eee15c9ebd787c56215f9ecd782de0a78385667875e3374d9e3215b9e5974dc58215d856a8045cef95d9d36111843273b6957306858201f83b5435c18e41d90d5a54cc0a0ed40130f380120e4694f0afa8dea52cb420d069472b6a296211579f3f0979da0dc3121e442ab0aa819a0cc633b2b68b761ee8522270a83621182628a581468ce5c972569c95526c37a0dc949914cc42a14c65470dc837a53b5497566a546525646b53da46a53b6943a50a94678885627b4694715d855e79169437bc9e5e15aa015a4fdc8a207a07da4ec7f621341670138032059459f1679cfd666d99a3f79006663599b65f8fe266669373f58ffe4009985a4cc5461ed82360b6692f08b83052d6cb4e2d48b5a5c2692b3f98fd25dc648f39ba48da48cfe6a48461f2af861da49c0fa1066923386a7a5281c75a0bea36e85d8a9e55c8341095c2560948b66281592f301881e000992e1eb691f4a191ca90f691b03e8409a45c9f627a8285a44cdf6152690f3b1900a0fb690b026806607780c1a41cbfe30d88223698c5da40cc060d187ae45690b1892cad689240972b48095a3fcc9610568fba2e9b31946c1a688d635b45f8fa68d651a72b58b7694691a5071c93a250880207168f7325840da3cce723f8a2bda3bcb7a3b18f4da3ac22e09d68e727a89f239768e31c8a439a37ce863ed635b2468916296a359a36ca9a0cc68d70a9833da34cede3e868cf20787ad0fac0e20fa68cb02a80ae2a882d617f46cf09386ce73849ff29389fda21cc9a104648f2afa48d649cff664959a33fd99a19bfc04201381c59acc95a9ac658b0daa5896e1cff26e1622b2cfa2295f5caaa5f565c32aaa885925cabe9bf64572aba4558f6cada8f642b30bc82b10e5cc9a925401f0e5801d954c9ea9544f7f3f6a5c1254c9523df64632aca4618f5cac68f55b872da9b858e6e39a3ec4c9f2198c9d54acfe24019529a1ae0c282f8d8a82e61fb2188ed20d68cee26aa1fa33a8f5e30aa869210c7f621059273f89925668cfe266868c71d5a3e12edcb562aa8bb5a30c7a21e688f9a2fceb23c368bb27d89f2153689b35aa899a2dc7fe24f68b386084c6a1c66e3218a6e187ecee6350829b2e4886226a829a87e66bf2afa6bd387ce1e46f42c326d82c121cc9b621c473f1cfa31d87acb5687a641f27ba41da2bcd4e90868ab3108d75a29db4a1089afda28deba7cc8436745689f33b89be23a689b06ba89726ba8932188941a23cd023d7688b388a2e99afcb4e9af638f23c88f628ca38da21cb4e28167f73ad8cb29fd688321889aa23d6423218a4219d7c9ea2e4886226a8d4a9d762232e4a2215f8c7d228e4ceb2e4886226a8d4a85c8cea33697e1a1fca9602c687b31787aea1dd15a480687321889a68f7686f1d58d5da1acb9235297e19d7e5de9d757e32fd8ee25f8641b21889aa906686726ea419724cb7e7246863314a341a10e8424a6685f3b1a74d5f6ca860aa97d9a16c7fe2a868571b38b6d919ce2291966fb2d4a6f9097c2a209782d9a14cec64028e318b1cec6402a81a8b18fa1489cec6489684f84d816d950cec6402a54247e684b381a40947ed1fa3ea6847218a4d9a10e14618c621f309a21d968cad68f68a3a1f4805d46ac7aa5064f070d391aa1408f060d9974e17e85f65ab8e6e1c599d249b914e13da5a21e44f130248f1160bc71660b683f5aa87aa5a8683b44d90c18b7cc528b762c339aa2c19eccb7e0558d029f16693097a69146ac34e0d9a7bea0985f65ab8e6e17e968613a965a46a973a99d926e453a7b213da5a146ad65a140974e2b684f6968a4de8c1a7b25c3972646a9139a0dcada09a8095a0cc34e5bc460f18385cda0bce3213f86e9a0ac4c69d368270d383665bc65a35a186b658a42c31fca5a1067c2c206768230e7839a19d679b38ea7994a0cb7a4a0622f392a22da07e2921698e31a06d00a3b1a2919e1c4be3ed4d5706b8d5647d61a720aa1a6674474f3a1874e9e184618d1c86a0c0a345a05cb92218a5de3528ee22d1a813936a255a03e30a017680b3098c2243d6807022827941ecace39b9079494c9ae49468031428589441d10644967ff34a84ad398c7ea39867fb1f488ed9fdc6ae3c367f33758d119e5e79628267ef2b6a7eb27088519f9c5fa55641a39ef85fa06867e331495499f7c4960fe67db01a83b59a4c2fe9a463b38ec88ed8f2c8ca8f267d738590b99f3ce861d8a20560bc71e60b67c721889ae23d643f2aca43d9f0c71e1c59641879c7aa879a3b9025c7ca8cb80958eec9528ee679b431a74d937c7ba9374f070d9a799068cf060d9834e06897552e3c96636d429b29f8b45068c1a29f08e1a0d9834e5ce96ae2ac87162e3a2e9068d7a6068834e0d9970e0a689c69f08e1a5ab87162e3a2ea2b1a7c52e3c6be)))) (q (q (q (ReplayFast.packedGroup 6 0x6939ceda84c70ea846a1f0de80cda86c37a4dc6a170de92d1a84ceba3488f754d0c37a4d06a0f0e09475907c3824d4542f3b4a41d4ced33a50b67b7305a7b54cec37a4ce641f2e682fa9074a432b58a41a82cb9a0afa6a9a81cb322c98aa1a80cc6a3048cc2873a5f9a7fc4561025b0f2c69b0d988c4f25e959a361b870663c4c9b98899a26634a8f2a38a82326840a1948b45a7ecb7a43d69f73a19019000c2022088001a7cc26e1486517039a51693e69ef592964e1ea9655a7ac12a04694a53efcfbe72969e7381a4519d7cb7e888491b24696398d6d6168be9609608c9925f4491b246871a1c89612a6a9609246e75e335962a246a9aa2e9960a585a3664aa914e0e0953617ca77e583491b608961224684ea0a993024c18cd65828772349833e8bb817606aa5c6588962625ba359246ccd68be960a1ce8d264a8918a0e09536a58817606a962225b891a2458a4a2be8ae6a3c69e3488a365a77c96e348a359a35c5f61dc68cf17e9535724cb3a2d0a97272468030cc8b3e477675f140962d9d5cc528b066671b78f21947c85221287c28a564b7019a665918c99a1c89215290c26e29064433888e6e918581739ca6f958dd6360de98158a7c76a859c1a6a35612f13185055e0c2a69934d1734583455dfcc7a9d5a3a15ddd77e5e08c525dd602712da9191a8ce221a8467b19e8689806cb7e9104a0f2d88a0d167cdf61675f83444a149442c0e684b46a38a786a209391092abc06ea334a0f2ab8a0d608c38254d581f02487d9563cb769d7558b0b582d22a85293449911a17151b3014805a0c1a41d443c88a92650b71c090b5405cf5a1698f4d335d0163ee9292608a4b66048ffe33585fa5624cd73b18faa3a197f660390da5f787124e5939e950980633591fa6048fae3bb97ea388958e58a824e1ae834e8a7977a46c82fa281910ea008689563d81260197ea3888bfa5fda51e5fea5661439f82808a0268598c2a4869ec2806a1ca0ec52934a498123fa98154a4cff660750173ee9822a78981e3b1929217d83ee405a9de56352934a485fa5629002563836e58c52934a4a4b7400837a58c5293a78981e6088fba5fa98124e793965fd8ffe60392921d697faa799806388a4b658a69e71ba909f2de8ec642752934a49629a78cff63fa9811607d816400981d562d58a0da9629405d0024059589608e9e2608900260669e33f58fe260469df0d59781a76c6361638549a75c63e19088e5a74c486028a1baa73c18641d90bd95fcc7a95f41c707181cd61cd00261c69cb41280b9435c2122328169197c08e19743fb43583f9a71cc3231791fe884848a0d169c32b590f5a6fcdde40765ff30d881e01b8c0ea40834632da5fd99ac21e99a453f039853d172cc361724c573008e9631567f33cda7f1a6ed4aa38694d1a6dc1b248466bb1a5a6b9900cc1e1eca4020ec69b33ff8f05a6be3962d0a375a6ac1a696969a73ae8f758d6e35a5f4491f2be891da68e2da47949133f48abe258a9a2244917e46291ce4a88ba22ba8f71a68cabe39a8afa2b9a2bd729ce1639a9ca595dcb7e340a5758e6c2fa2d1635319ba35178dde368e6409709c8095a67c7528d358c72de8b455acd8c65ac467719d86820bf9909631c37a63166fb3f887229be699b2cf8b1a27087c205488ed94bc8ca94b69972498d79a33cc06a3369930be8ede1d68681004cc3a31c848a004698f884a1e286e8bae185698b7e89f5e1219de17dddfd21219f75172c3ce1728c59a61cfd639a8f79a60c81e7c05bdf01b9bdda5fcb761ee88e9a5ee0aa7ec848a7da675b1da81c23ed8b3a2d0894a2a68341861cb62385a185068ceee068638b3f194d58cae8ba73f8dfe2d161ef388a38985ae1c232187e6105601331ba01160bc39e0e68689154c9f215457970a983314f3ceb638686be1438e6e4f38aee3c2a1ee49e8a528ca53cf39b862e85aa75a449528f389928d4efd3be4f3578b03f81c95e1d82e5e297961c197855e2c7021c49789503cb96503582f1c2982d9c2c89287563379c2a3359f6cc0a15a83b5511cc1a9f653cf51193ce3899489a2acaa2322a8a95f6c2a25f669773778505248c32a248613fa5da13e8208d8a8216977822a096369a0a1a5cc2060cc696f0bd83319c4c16a2dfa135911e7128474ce7339a445350cd428f7696b01a83d23459c19a59cc12110a5e5a58c2a66e2653b45f8fa64988a5a3db47871e1a539996c50e99691211aac2e61aaa6b9a57ccd637192711abceb61aba6b91acceb61ac82e618b550f0be950da56c3ee9e9cb428e5491f296891d8cce3322fd550f1d4a17d530d50e0de94c14a3ceb614386a64a3635b8d691cd9dae76a448663b181912198de0a67bc842a7ec64139048fb595dced21b88f598abc14a056805d893c2be0cd46ef3b78ec61bb601389386157bbe70229191622388ad28e144d73e584d635e5ecf220881a1eb5e5b1078d0d268cd9224289a1659d966400995d666e936666452710f8525790c0de0fdcc6e) (ReplayFast.packedGroup 6 0x513cb2e88a544b041a885510da0a0b2543b68982c90a2c28a0b254272dda5a1508c5f609f41976898195507cb129d8541b2dea38d504c28a87e503f256903d2e2ce6a2e2540f3fea861502cfea71654070c0a6c13c2cfea3c254032aca8894ffcb7ea2753fb2dea7354fdc2a6971a2ed4fccc1e93283b14fbc08e56d88e2941a3fd166c59a192823a87453eb15a85727ce53e32dd97e14f7cb9a2d18a860cd53cb0e6802a01480fa94053bf39c8f7d4eacc1297e53432a18b454cec4d2980480b20388094bae7be99f95320e095f54b9cd6a9d64f831da8d6a0709e369d68f829044e8f35a82a61da81c29d68342360ca968ad4d6f3b1900a3eb4bdf83ea106362a1090b2c2ca2a9c31e0d3814d27bcf065e942cb2f7944e35b93420b282a62f78b9aa8b933a1e889ee51f8e6a3f58ba65e0a2823a393b61bf8aa62b58ada4f68d2e50e93fa4a89ca646294768ee92e935bd34214b82cb2f782ca4fa4bdf4d082ca4b98bde4ea8b9a2fc82a62b58ba63a34bef2de942d2f7cd6e4ea93a6a8b933a00d8be62fb805a0148bde2f380464f29012393aa1a0de936a0338e164ef847e34b8d8284a53bf29e93bd4f6cd2e1c88f794f2c7a227ba1b235b93aaa86aa42a8b8e6a4cea6fa29e837a4efe64e4c34d6f4ea8b9a0de8ba63a382a635b53ab4ea9bf62a7a37247c8dca40753af1d682fa8df86294eac7a227ba1b2a90875a93993a64ceaa2e2afa6ea473917e25581769298d1e4dfd37e47c53a7400aa2d4e3e3724dfca9e6fd53772d38e2291453434bf837a4df53171c8a185150ce163fa8e6aa478541323c6ca32352eb86c9419424d09294d52e70de932546cc9562d48a4e2968ba28ea92613dbcb52217a5ca94e8f6e4738a4e2e851ab43ca53543dce6a2af8eba3f4a6d142ee91e9f54e93255a9e50b2c2ca3a4837a69a8d6d3a4c2ca4d49a6a509482f20baa39290c372530482f0dea6a11e6cfdea8442cba8baa3629082ca20b8b7a1e68e922b59be228e90f60908e0642e91aa3a7837a96f51ab00d805a0148046495925a3e9910293b837a4dc9316503a14203250bb29082ca2de879a3a48ad643d8e0628e82426f8aa3620b9af64f190ba5038e9e4f8925a440a1413a4cbf25134d6f0e092d12fcc382a85482f2f98bee2fc8bde2f3999e20b94810b2ea36a8b82ca3ff882f40094590b2ea3646ca592273aa2e925933a2e1879a35b93fe516944250787ea27897d22d3a3261eaa18a9b591ce475a0d63a493ca45b91b620b82ca17e92e935bea3646ca5922738a42a8ba4964ce8d6e3b192e63478d2aa91879a314a0d646a934294d87aa47593ae472a74e4bb93dd4d0c036016805201194124ea97d29d391d64f691ca4bbce6e67352e74b9a592273a4964ce879a4bb8c52835a0f63e58f8e82e870a1c091aa4d093764f6aa0a17d8add4d0e5368eaa3b946ad1aa50e52ef96489ce4fe93f64fb97d2473917e4bb933a92986022f980522f7841a4e98d767dd52ef4fe93f65f491da490a6a6137938d4b9e592273933a83e9af631493f64fb97d247692424b9a6a6842938e137a5294b9e0fa2f98bce34a8d8a4e9a1061378d0d35be592273933a1e68be62f78d6e406a10a8388d2250251b346c934250e51b3a91aa36290aa2e46c93522d392e64d690022df879a1e88c524bb93a323e821223a52ef328a3414b9cb7e1e680361e88052276aa2946cca422dfaa36180933a2f98bee2fc8bde2f3869a0de9af6963945a66790ba2e58ec646c83720da92c64b982a69ad93b61daa4a142ecbee2fc8bce2f98bde516999e4ce947e35b901a348a119290ea2e2fb8bf22f38be62f7933aa8d901e29092ee6678e4e42e9af651d9b7a50e50bb2fb8bf22f38be62f7933aa8d901e29092ee6678e4e1e690ba501944a314a0e68478a024ef9e7a168a09e1a6936942ed33aa8d901e29092ee25ba4962fb8bf22f38be62f7999e00d805a01480462d58ba24748c1642e8e16a8752ef4ff94825169486510896240097d2385a7b64744a434ce879a4bb93fe520945a52189624008eb62d5a5d64748c1642e8f0a38193ca29083824ba52ef4ce879a1e88be62fb8bf22f78bce66792ee51a9402522896e9758eb61a78b564748c166e18f0e9fd942232893a22dda8c223a815627652ef2fb8bf22f38be62f7999e1e693f21a69b4e2ddaa3e4bb837a6bd92e6827a726a9585a61688a454bbea0e4bb5b4f2fb8bf22f38be62f7999e273a59283e837a6bd53f32fb8bf22f38be62f7999e6d38b764d4a5be4fc89ce83e5b4f9079b4e4b467271568e1a9c9a11e0e09af5a95c3824f1507b0a49079a94df3276784267fc6a4f1c3a185a92c1a65e56a474cb837a4fe6a37a8d837a140aa360e192b5a90c37a4cc66bb1c1a6b9a8fcb766d36a3b4b183724d4540f27b879e2b5940da8dd3520dc85024b16a3313f8cd5a8bd46a0de936133dc9be33da97da53c766a536a2b23b88ea340815da89c766a88c2be0cf694b1d983ee0afa94973bcaaa8625a4f)) (q (ReplayFast.packedGroup 6 0xba90025d542eb3b18ede59986f20ba548713f94d151cc38653442eb3b18ede5b787063ab879244e911e51ca0661d98f9a5809f6a82a82ea122863151ccec62d08f8a89396020d78f0653454473b18b421d885f655983568939601508c2be0698341482c6929e251e31b2869e59c455327d8551405c71a3bcd2228b94c57315a0d66e84e9717e92e938bcb322a08fa2326407301d80726944deb27a8a7e29a88529dc4c572219b99163e876317421f0879a850ebcc0a30d8c5d020d0a66098081087d9b26c18c5608783ae37a421f6c18c5666c806a16390aa4718c0a0878e966bf8e2e6c48c323178d8a6c2847237a4e9731599b201a858e42a91c608781fa67b84726c2a9066b34e2f6c18c5666c8e2e07a9a4138bcdce6c18c5607699b292a8e2e37ac1f667b4c5766c806a16390a64139062087841e3bc9afe3159b123a58dce66c880e0eb99ee37a887a04d80d6690820e90c4deb66c881e6be83ae20389ea2a18a6a6079a5e0b682ce88a4c5766c806a302858e429904e42a91c63bc9afe40e821e1078c323a58dea6c291e23628eeea6f8c553bcc8223a5c0c20279acd38bc21e107887a23293f26be4deb27a880e2079afa231a771315db1a2cc89f227a8b0e31783ca203881e6c59afa30aa3f23938e5a2319015163c21e1079c1a3029b050ebc9ea87e421f315821e30699b201a9b0638b94220ed90aa4718e966b39b0666c821e306806a0eb94220ed9096884834611f90a6413809e3158b362a185060768dea03080ba67b880e208858e6bf820e0cc83565dd4e97361a2c537ac1da084a2b6030458f110843a6c28f366ba43af3159b061638e964829afe3bc90126c28c563729b1231a8da638b821e3068f660eba11e6ba8dea42590aa47091c634c896231743af08789ea58d97e60eb8efe6ba520b3158dde3bcd01e3154e973a58c55163cc561638e97375901d38bcc366b34deba55a96669799ee2efc5a287d458f6c2821e1638efe6ba8c566c18c1a0e28b3227c89ea2a0901e4048dca6c48fb631a8c323509ae615b8dea3a58bbe4258e2d3a5d466385943538bc21e306a18a0ed458f6c29b0658da11e51c9aea087963611099ee60298a21639ae61689a5e01f8dea3158c1a0e2901e3729b1231a8c322ef9096a544c576c68ef23268ef25ff9aea6c6821e3818b322cb89f227a8a7e2c38eee3d394463618dc68a48dda6c49afe24e9b0630c8e965218f6a6bc8d426b98e2e885920a315880e205a7726be54876599942255998d511cef26669b193bcd7fe6ba9b1a0878c1a3818b3227c8a822c38faa3509ae615b8ef23bb8f4e8ee83b66c190a23a5a21638b4ef308797fe6ba89f22cc8a823ea8d426b9856e6c68ef266c98aa51185a24259a5e43b94853bcc21e1408b322a08fa23ea84c26c68a7e29a85063718dce6c29afe6c199b22148ef23a588226484d172079b25087db16087a0ba6ba8d1637597ff1e39b19345db1690085aa087a0ba6ba89ea345a3366c68cd610e97fe67b63373c9a335345e402156821e8ee850611f9b0666c9ace345a951900db160878c228f2c9f227a8e5982ec5a682e421f6c5821e8479aea6c2844267b85a687d97fe2a18a6a0b694995ffcb362a18a6a561e972094c2da4ba421f6c29b165ff85a616a9aea697807e14990a24209b1616985aa1659ae62cc8b361a19a5e0879aea8f2855a094869a17e95858f2c38285557ff6c28c1227c89ea3968c2a6be80866c18a7e29a9c1a42999b22139ace413881e02797fe0e080c5602c55a160a1f6697542327a855a15b85826b99a5e508a8b95f9ce2638698090ebcc1a27a83ae42590ee5f9a3ca1639ae58f2c9ea5f985a26978eee521d4865fbc6021bd57e75fb8e165f963bb27a808601d9afa56d99ed8ecc1ea030638f3718c7a35d62c73178dde8adc8226bf622b67b9a6a6909a5e0c281f6000948e0839afd87ec80e20788226bea3ca6bf61f7022a91582ecf4282e61eb2cb89ea2c3a3b21f6618b01a99b185be11e6ad84326a1611f10f84226c2611b29aa705457c1ee220915d83dcc3a984a83a34e418f98490be41d818d838cc3201a882293d9c19835c8926e360bb308a8e535ccbc22f18d716e6c88a6e645e717885e6a8158b36488ff66454c772b68c7562bca963e7893924bcb9229f892e2d14c9b3268fe23f58fca66258ab62b98aa3fc98b162bcffe3fa98ad7dde16e1db439331c848a983a1f60e459eb19a99e9465c06607e80c1457da0a206915e46589a17b3dd6a7ba8442828549b962949a55683865235e3720593f14edc2fa901530f4ed837a4c35cef2079c9d729c81e1ec5c5b373a4a96decedea1b5b4f402a95d4f3cfea4f35b2701ba90164bc06e64b54132df94116bdc28a8b153f302193f169ac0669905a27021a401682cc0e7b34e2f15b8e2d5f8cfe687a4533304853154ccfdea38548b2d49ced521c57299a548311ba7f1350c5d6a76420b082a52d149c576149486f21b8d4149dd00a49d545b6c982c9) (ReplayFast.packedGroup 6 0x223cdf6350435752483820d594d9135c75a4ed43bb362a16101ecc0e01e87ad0c2cd8a47a41d703e81c901ccfb63728fa9002caa2140888e002820608380720ee8206669820e02499e20b381d637a9a226699a162149a1e369882256a41d708199a602499e20b3820e68587c26878822552837a5694073081820e07582d9002c88e2a8820e081800a01c81d702483b901cc2da01c8b0e081820e2cb88f697d821e037887a07681d666a842604d905e8728e0a67541d72c382060838b2e23d81da0ee807297d821e037887a1f081d6027830a01c80de69b9a5269c842620881368e791950c2c2ce0c28132a72905d075da5a6b69ade0b3830a2089549002c88e1408aa208382060ee802600a80920b6800a075820e37a84d52fed55a261955d135c20e2fe90560b3830a54d84e20838b364ba833606a955a557831226190066ea84d66eb505769d888a69b4bfb672888a6764313557953a34a9551075c2da2cb841e04a831208784b697d9572809893a07591f2406999a63b431310d842663f9aa666a9ab669494820b3957a6b1400b2a88206223820e0ee80920b6802a140800a4ba81a64128bfa0c48426087504b5c3838255343132cd92ea0c283120cd9a6618ea9fd2fec30a694400b002820e27a88521f58bc613d8315002c20608383ba01881da08780de04d905687880090eec85287a400b076820e0878dea081990603783ba66a99da01d81364179066872903a00243bb076821e08382066418dea037806604d905e419a1ca412903a0ee9aa62148bfa6ab43bb07689ea00283ba6b84bfb20898a90eec09e0309c1a2038bfa1f5400b0fd8c1214c860200283b9641cdea11e98020de961d63fc42610b9a9163bdbbe1109ac5633cbc2997488f0838aa263f99ca6e382062cb8b0e23b884622399226204c5764d837a5c4439303784260e4488f0838aa263f99ca6e3850263b82062cb8b0e23b884605d89eaa818c562249912223992265084c66339846641977e40f846e1e39b49650cb2e24e9baa6418d2234a991e9e19845648c81e6e7488f223889208399ca648881e401a341648d9220d9837a57959230838b360cd81aa06990060de9bae1359baa5ba8d2a592591364499221ea837a5bd59230de973d644d9121ea996963fcaa214082060838b2e2c388ee21198aa63f99c22089b9563fc81a20599d563bc2060838b2e2c388ee2119a166699a1220698ab62098aa644a51264198cf06aa8325eb58ab63e898606a83665ec588363f837a5b9587f2e58b9235e58732df88f5607c0669d257e7081a4f95f2d7ca6188ffe619432f2dda22102ac0aa0cb57cb4019871576cb7e23b529376281f672a4fef7f39d821099f111e1cfee1e14ed73b58eda431a4fd3e6e3e6009a4f91e1c9861e1a3913e2c02a8d24f870a982aa8bf4eaf13d8cd51c5e39617f42eb3b182ea1c596920de98a11c5cb424a48f861c58f8a8c347173b78ec61bc82ea4788eae1c58f863e695da5f2837a58f57cb3e192922d0876a8c355db60a9886620876a1c0a0653e6cff63fa989d3e1c2ea394ce5257696851c5d2923ab8ede0ba91e23b186f25f287163948b428c382a63b78f9a3e1847e3b68b425f947173b18ede1bc82ea4788eae3e697ca3e1847e4a48eda2d0968657682a61c597e73e28332a49a9791c5d2920ba96861c595db0d995d95f2cfea3fd82ea62752933ab85fd3e6c7061c4987d3abcb428e582ea3ab968e06895d93abc2ea394c37a0d397911cbd5da0de97911c2c47e1cb42eb0ba86be3b18ede1bc8b425f2a3961c28fea38685fe2d08ed63b68ec63b78b168c382a63e2876a0cca0aea498e563949fb227e8ad630aa80a7bca07e829a09e10aa93e689470b3b18ede1bc82ea1c297ca3ab8ed62d0a39615286be9589ffe3e2a0163fd97513abcede3b58b428e5854a1af8eda3ab837a5f985fe8c38f9a1da986663a98ca9579c02803872e4a457e71af8b723ab981d5f2c70a0ba86be3ab97ca2dc97e6607cfea99157e75f291270d391255f2c2ea3b797e65f295e15f9c70a0ba97e6602d7525ffc1a257d57e71af8ff60d995fe88f97e15f2c1a25b6470b2d0870a8e597ca4ba57cf3fd8fea65f560b585870658257cb17d8709449c37a5f2470b1bf82ea1af8ec63b786f23b58b42152870a44990b617fa30e577837a5e65127449870a3b797a3578837a5e851271bf8b420cd82a617f47172d0a30d1c2cede1c5870a0d396993e1cf9a3e1a0650bac2ea0d39125511c4861259f65449d1260ba8ec60de97cd449c2ea4498ec63b7837a63b51270ba837a0ba8ede3b58b428e5854a3b1920a1bc912614398cd449cb428e58ec66338eda3b18ede3ab87027009ffe4498f9a1da911a80385c661a872f128848a773a9267df42eb3b78ec648286f23b58b425b782ea15296ba1c0850e7ff8f8a805872e58094465d557774479139511c3822e78386559a002534820e5e5472f3b18ede5b7920a3ab872e5da42eb3b1976a3b18ede511920a))) (q (q (ReplayFast.packedGroup 6 0x63286ba09386b24658b668a7852e619983663a82e62938e06524993a048a856043981213f997d048e55e63a908e44786260f784f6604410f61082ea1ac928e3ee919614b8b6644186ba0fb98ca09398ea2938e06524993a38a8e120b9a55e8a79836619945e51989e20c6a856048810e6048f4e05d81aa84e99569ac885e46091864229102851911a3b08c1a1718a6239d83be0894f4f0a983322c68f5611b8f4d524cb7e63886ea3d5528f0dca1660de919614ba29e44186b2619949265fa90e4a35493465a29e619852e63a870644186ba0a986b261082ea4a387668dd833e678817606a99565249af664ea6b28b69191524d8ea1baa57a604528f63a87060b9945e51986ba09398422d9949295787925dd8a4e44e913e3b08ebe38a9112447874244085c630686260c685860f083be29883e201d822708991bd441d8420de989d1acc6b20dca1651ace1ea1ac91263a198420ba876601c46b34499842465a29e14b983656a928e63d837a957989e662996e44186b14a3d19614ba29e60d98422d9837a63a98ca627998a0b9928d87ad1265f3901e27e9842395919614b95aa1bca0ae0de989e389998986dc5f2465618b353a2655f3d7ce665900666258f763a8ff663d61670de951562ec6e6930453b38f8539610c5fa465583760d98ba1c498415f3cff25f361638dc9f763a09a0d852ce861d9a7a601c61434e38dca4df611f309884960dc7061c09835835c76a82ea4ce0b29a2582ec76a4b981c22a7833d72ace861d98fb13b6cfae3b6a925508dcaa47c4fb33ec94223ed5f8349c8ce27265f771d6a175763e37272ac75a2a7a34d6ebc75a0be86896eac2ba9a151970de91954dec37a0d39379678cd7e4ce99e16e8c8b22348b45431cd6a0b290c560fc70260f596f0938e26162596b873853160fc71260f4a4f143a14292190fe2948a4e7e0594b7d78da27d8590f1ea9d59638cd028a258c306aa895494c1aa494584f34aa2a150dcb1a8c35433402938d290ca420de9969290ca42387c37a65b4a430de9432290424b30685c61898ebe3b082960a7a36209283c20f88e1d50ccffe6e898c265298560d397c21c48e6e0db9432a58852e06a901a65d8d7a61395324aa8206453a83676854333ff98c20d397c21c48e6e50d9432638869a1e4913a44f9142444911e1d0910247299d2643a29a0908c1a17e9895306c69a0b98712143a14a700858685085c618982960a78aea3af8ec230683c20f8831a01d91bd6e8c5f60db5b9f39a95316e6c19a02c594b0db834e6528a4165ec2a6a67594b0de8ffe5f0a29e859978265d86fe63895bb93b869a48854233b1901d067c2be50881a6067a99a484436f0db836a56e585f32d9635616cc522b1a2c1613d85e616994a349984d617d85e65e585b34b8d226165b979b289d5697c9aa806a5ae69746af0b98b721ab521726692155ddc7021a4850e5dd87913c3cabe4018b563ad869e1e4913e450914a30591ca43c8f0e3a98da62e857775dd862d6bdcd021d982a6055a3960cf8b3e6bd5b1b8e58b4240783ed6bdc20e61c51fb1d98e866c6512b93381b20cf46af9fd912a1ab50afa1486e6a068e3e3918ec62e5828a33b8b7e6bd91fa42b8a827269f762198c9e2d182f61025b4b1ca86a96c9c36657c5b1b8c38b4201c473b3f68739659c6e26595b17181873964cc94a0b2588f051a2a90dbc36e0de95555c2d70a0de9931354cd521da8fad5e2d78a6239ee21119d05623c43e1109d615e2dd8e7c8843a824492f02b8a7e2d1892e5e256932e6854e151a8ba37fa399482c6be48251e347896921a6988d4c4d3c20de93116c4e4da2189ae961edb124008fe261e5b1361b8fd66195b0b35391f56c1c3824b351f706a89ba25091f62cfa8d96bfd8c6953461f39b861d6bec9ea8cba84d6b0da526a385726b05af301a9ae56bac02600e816d6b9c09e30da4b16b8ced21a15a5b1e89a596b7c79e1e8893a0b25adb59695f6060972514dc5368915acfa3f8f596a1c0ee1055a6f2de8eca38e8f55696c79e69682c91ddc04e1dd531f2e1931d697cb3a352a2d5631c04a00b816d32ac9ea6314bdb2f68e8a32a5a5b26e893d690c03e0098285689c1b2940489f25f87aa2275a130b9873567bc40aa4699e304083311cdceba0f78736a10a42d291cb7a29155db072a4fa21a95d9676ccee05a507f00b823a41f59d7012802e05759cb00aa555670c54a1518be2012841566ccb0a2c98f4d359cd663a0a8c5669cb422c6a4bd659ced2650cb7ea2359232afa2e9644cada8c1590705489ae06a821563bd00a33c58ab1c6a8f1622cede1a255ab56a86ba1a496d956ad68e1a69889524d8ca0de96b50d5d4920df835555eca9629d884d520d5f6a6c974d501c412512840e0c08b45284ce2299da1b628453b708ba92e1b7828547ad1ea4ed9ea210d9cf94edc44210a9d2947add767be84267ee5197570836a5d4430f84d830d419c40e5018411415c37a0e194a137accfa23e4b0f2dea73d) (ReplayFast.packedGroup 6 0x6bd988a460837a047876a52681a60438ffe1b092de56795a217f8e6e1c082e6965913a44f914244490de47299d256982c256ca0d60ce833e2c6a99a0a3809656b85ce0db931e1888129047c10e3ff86c2526837a4b892da56795a25658e6e1c082e60f786ae96595c644e913e45090e2444911e45f874243791024729b4a189824a6748aea2be8ec23af851256695a60a7811e56c812a06aa18256b412b04a9b15047c10e3ff8e6e67495a64b692e234a84aa12b83c205f811e292a46e2438e4a44c895a56b411f0438e6e3ff86c265b8ea631391be882811e42a831aa5584490a7c3be0a7588b0de98896c5ccb6114588b6689af65728e76043959e39b875a0be8ffe1b0999256587121e4913a4449bf64dfa4e60a39572173850a6225af70de95be682c50252659a3664a27d517ce6a3f5a9864f6945d664c4f6526424b04387061a68e6e1439c3a0929c01174d01e4e392e90a7c29e174598f488a31d65be2e28ba4b672d9824e87b553354c872248850bb2188e8a8da4f6f2558f6d2a3e19a2a34b632d890b9570ceba570541f2cf941d64edade91359333b9a7a9482cbc291e51e348291e10eecbfe0ee4deb2df8de9457c06e45759173019ca5150c54204358eb0839c5951acb6251a544336694413efcab23ef537b4dea699632cede6eb489301a8e0901ec89201e589f01b9a094f8cad64f8486f26c886d513cb2251358673518d3e35382ca2fd57db131820e87741972b481952a3ca8e10450bb3fa90b95f3ca925f649232e48921570c732996541f2cb941d096e1f609654e74a399a151acfea9f55463038a9d1510c4966d94247091a1ed0c2cc320c253cf7d29dce128a00d16bc7024f345a7169a249148c52216b913139fca9639fa355465c90a128a0f544ac7021c494e5357d1caa1247571da8d5d005cede1d5988a005867d449e5c644a50ff24d833d043c37a0dc810d427ccee26f8f4ea5f410f54585020434e8b2e48e8aa164f4f21a85221ee89be098a9452fbc2fa3b7875a60b8bee950458b6d38dda5104123402909d043c10e29083720de9196449951651a94622b582a62eca5c64fd86fe04898665708fba666878e5f3a95a14b9be22de8ec663a989e8a1a55e0908262017819a63290fe1628e063d58f4e1ba58cb44786260f78ead570c37a65f81226199196518946a0438a420dc951644993f61bf98ca66399162e985f257098e9645d3f60a9a5c62ec877e066a80d632c37a0489866465946251a810e290837254591260a98bb24fd86fe9718ad614b876663a869a1e4913a444911e632990e8a1a55e1eda01613d86e9643c2a663dcad609bc26e0b658cb63298ea1bf8ad6518946a40790866f8a28695782621ed8626171805e12284860669dd1048d196449837a0dc951665f9782a6aa29e63a98ca048998d63cc79e1e899313b5c76a98f4d5f3b58d5d638cfdea7841231c68fde04858bb3b8867a2fd58878eda7314f8c26a4f84b8f34a8b8d323cb723234c8b4018ff654943ab0ea8c89610cee28cc5813098826a06c4b6f34b91b29be49536938cd5215c93e0b246d363c986e0f798191aae202342452b29e8331048c69a293410f0de9126048989e610852a63a870e1b4998a3ae82e609395aa043837246595162158fba66684f2619895264e8b6e44786aaa8c4b6f4238b6ea8c49530a99c92a0b48570dc9516048989e610852a63a870e3ae8856632a9aa619988665f89524a6a1461aa84fe6045887610812214a98ea1c395c356aa9e114ac37a449810e14a999a0dc8502545452b048989e043998e14a87221ae83724658ba654598ca44b8e7244699551b2cb7e0a6452b0de986644987528a09195048c37a04842672c68b42982412304891266109886619872209986ca662869a63a8ed21b09812043852a6328e720da95c2a58912e13f8176655901a666997e62e9c9664e588709986ca66286c2604869a63a950e449426786d8265254d4163dd9956181cd1e47d42670de9842043946a51898ca39c871a0dc919644995160a986063ee8c9a666988663a8eba13c987a1dca30e8bb833e2d0826699e81aa6459956a07895264e5887181810e6668c9a3ee919644982a60dc95162ec946251aa6921b782fa13fa6660aa981264e805e04a826699ea97262146070dc9516449919661098ca1c6860629398e9181c71a39c978244b87926198606655588764e89fa645a71e6435843043837a66358372b6a449564c7221c69831538c71a1c398b5524c7221c694e1519c12a540545f34791f656c528f1c8870e60e491f1c88d2e4f6891e50551830de95c944bc1aaa58511b1e4860718193d9441d4ee53c885653d4c1b1c88fde306508b0dc94e939de2fa5264e2b1a686ba6214e132df912d306db161e44a630709979293e63a1e449ff1d7a24d1b4cfca1b28b6638989fe1b446b31c8871a564435366483523fd8fca661410f0439125089c6e2927410f0de810e048c372545410f44198420ba928e3ee83ee)) (q (ReplayFast.packedGroup 6 0x320a3dd18ac23295345437ba9d6a1099fa914ec31e27b437b69b854a805437326c8e7e89b436f24a8aa10dacd2e257817a4e2434f2e985fd005c36a00541b339b829206c42e7390a7990aac2be1d98e8699441b31c485cd005c37a005410f13a97a5025e4ee1c39221005c34e04386ba005809617e9791043c10e17d8095043c34e043417f14e8d662dfa15a8eba74664ca72d043c0160dc94da13a809617e80165e68016043817e3ff85025f1417f00597925e387120438e6e2d987925f0914245191ca49085025f199d25eba4de00597b65f1809613d977a64497ba34a895a9a940170de8015047cb7e33ba01aa1ca8828f08f5d005c016025811e05f85f205f810e39a8fd6a6a875e0a9810e0dca546969a4ce4b192be2d981b297194c105fc4ea5e0817e1a682a905fd782538810e3f583720db411f04380163f5809604786c205f82e62e9928e18a8ba61b0854204342e705f908a1b0810e39a8fd62e99a120aac37253d417f1b0810e3f58f660a995920aa87720b98bb21a8833e06681aa05f862b0d6983905fc6c20438e6a3f585fa446817d0b9c2aa564837218a42ab17e82fa56486c20438e6a3f58f660a986ae2ec912e1a882aa05f911a4ec982a2d982e505fc10e624942a05f46af04382fa56486c239a8fd60a9879244e913e3e987423dc8b022ba837253a94ee4b192be54c93da2d9951254294c25638ad61ab831a1b4c2420b6411f005811e02546a30b281aa6969459150ce6a3f5854118ac10e3f595ba53d411f17e85f6047454354c922239a8fd693ba9864f698e634791f6637436f53d835b488a4ed047c11e0dc810e3f58f661dc91060438fd638aa30e0b784f65fd97ea57097f9047cba60be83720438e6a3f582a6047930e4ec982a53a8b662ec82aa0b9ceae615411f04382fa0dc8e6a3f582a604793964e797ea5378b662ec82aa3ab9805047c37204795920b986ba13d94ed0b9c2a66e281763b482fa1b8835a0438e6a3f595321e4913a45f8fa62478c4e2ec912e0aa82ca624817f3ab8b66651411f043811e60c982a61a8e1a323411f04395920be8e6a3f582a66e28176047927a05f951a628946e51d8bb20aa8b663ab997105fc2a60438b723ac85423c2989653b93c24f1812b2ec82aa3ab411f3f5917e3e9891e8c7995a44b9519005c37a05f811e025836e0dc85fa1b0841e00585f6043a29e8b295123ff94ee1da94f239b8b6653082e653d86ea93590b5005c10e8a794ee0ba86c210786fa546a7ce3fa8e1a53c812a39b82fa005862a2d98e7a97c94c273f99d646986ae5409d6e32ea522759436f0dc84ea547417f0de817d0b9c7520be8ede60b8d6629882ca65e8b9a27a8ad62de8ed660482e62c38b4638e8f2e610941d0b9ca620b2997a2b58b7a604916105fc096047978205f85f602585fa3a382ca1daa29e0a9810e0dc92be53d94f253ba4ba44994c105fc11e6068372138951d047c37a05f80961a8811e1b48ec217d80960dc92da17e80960a9841e67b86c20c7810e4b782e64ae9f6a8279ef230d84265189d720819ded0b9d12a460810e39ba56a0a98bb21b08fba2d98792290913a44f91422b5a5c68c29112447874244091ca3af82da090836e67492e20b983dea1598469378f9d4b8d3e6635805e0669ba90dbd8e60db98614b7c10e0259c427d09fa27a7809e302806a02e9042411a212426915a8c683b639b92de92e8b663ff98e54b7dc4201a8a426458ad68c29f9a0b6a93289a9f7e15b9fad4b6c41e8ef80954b0c3cea0e8d354aecffe5f283de63951831c0871260e512b60c83de62d4f9f61283de63646d30a9841e67b810e53986d2140a936406a8d67ef411f1a8810e0be852e2e982aa51f8ec2a4d85fa0474ec314086a13abe5c6a0346a30dc841e547850614ba14a10785fa043837253d92be4b1a54691a812a1ba86a204894c13a9c04e95b46af0459465188c16a2dda55104ad4ee04a94f105fc09617d862217e817d092ce1665b417f05f8eae05f837a09284f65f7424b05f837a09284f65fd424b1ab817e0de8ea61c18e2a13d93924e6824a1e44ebf2e6879e1e882ca9aa81aa2528f9e0cf424b44e913e4509112447874244091ca0924ea713d97e905fc10e0de8e2a0dc94f253b94de05f8ffe313c4fa544417f53a912a1e4913a44f9142444911e1d09102472817d1abc37a0dc97fa13d94f5188c5fa0de852e0dc951e0a99b8a2e9819a51f981a04784fe666444b3ff8fea660436f5159452092989905fd4f64ae92c2092412b53d85ae546411f043947a63482a62ec98a62d999762b5a5c6883a285025d2ea0de811e56899a21b080961c3810e93b92aa4538fd61e4411f39d810e0258e6a3f5811e66886c20de959668495a1047cba6668837a1b080961ac810e39a8fd6526959654c95be1e4913a3e9945d025d49a025a9aa668811e36180961b0999204a837a5729596568876672a87060f7a5667e585ee1ba412b2e98095047c0960de95ca85295bd025d9a2) (ReplayFast.packedGroup 6 0x34def20368162829a09e0ec9d7201d844221ea96642990620fd813a04f9fb203480d612e8d7e77b873e0f1c4ba37397da422a99630fa3710ecdef20bb9fb231b842a7228bfe21e889242990aa609903a2ab8cc681f8da6232a08d0bbc4ba3248221062c58e2ab4163058a0aa0369ef2062a09e7da83b277ba5f67ec842675c88d623882ee823a07e6098d9a205920e0eb43b37bca09e7da816282a80da21ea61242c905a45682ee75c891e01d83c50bbcc0a21e88d6238a08e81f80860bb413382780da21e9c8a0778132208a93e231a08d062def205880da21ea09e30283b27ec818a75c83f6920a5e5062c87a23588e2062a08d0fec0da21e8892429906260983f62ab83f90ecdef28278c0a058a0aa036a5f677b9f6a98490b242683b297983fb81f88e275c43bb208a9c5058c3ba107a0aa8298c6a036887a7bc8c121109d727daa09e362816223283fa823919677b43fb023853d058dc8a058a07d0eee0a6827a0aa036887a0ee921a8729ef22249c890fdc0768a34223116a425062de3681f413301980d6a42a39e04c4163a4f8aaea1d8a6104bc38255440db8279c8a04ba08e0589d7207e80da2479ef22088222293a07e3098885058c12e8239c8a7bc806a036847205a81da0819dee0268162203a09e21280c20238c26410816e95f91c203ba0aa5109fb1058c0da11c816a04ba08e72281620fe96e626185025bd412f7229ef201a80da24a9d72062880e274a07e307812e10988867ec8c2297da0ae8279deea429046414909a45691c6a5499163888c6230d9f69062c0da24a9d722478dda7229ef205889de27381da083890277b809a8278a4e10784263449fb264083f6a42904241a83660624a4f01aa632224492b084847205a488b0d995f921fd61e2559621036dc8a21fa0a62939d72036a08e222816224a96e626497111b0cc0e9c240db2939d72722806682981627bc844221f80da1b0820e77b911a4178b67872a96521fca4e75c887e8294a4f8298b6608482068239dee7229ef2293841e10a9fb203ba57205ba0aa023915e81f4b67829816a7bc845a7ec841e7228a4e01aa08e4ea9096429a1e24138b6677b809a1b5a0aa37389de203a3b12d9c16a1079ef24ea9096878a2121169fb263aa0aa0049f692c1cdc28e84a63362a619293def272293aa42a91c6827a9067da49d37bc9d727228066309880e04b88877bc9c8a107842695f9fb282aa5f66409dee361a09e3028c32a42a2ba317487f7bc84427228066203887e823a09e22490a6418911a77b98ea82a8d8a97a487f7bc84423049c8a01981fa222813e417a1ca706473f07fa08d04bc91e827889204b90a50bbc8161eb42232058886301a1d5036cd86722892a8238dce82a80da240850227440db31aa09e30c8bfe72281626da9b727bc84424eaa49aa80a5ea42590a642a8b5221fa5d62ae881247091c647391d634c8d3a3168fa639a8eb243d873e2998b0608880da0bb492b07e888a0fe850253f491f03780d64329fb11b0c9de82381fa222950626494fd1a6cc268e143fb208a09d058c16214083fa058821282382065c39b6e6dd974e25f895a5bc97268cf8b122ce8b3e1a6847219788491a6e0a63d689290fec3fa0588a4e1a689ca26d820e77b86c28bd94825d446c35c9965a1b081824e395f51a6c162140970e75ca08e222a0a6221a07e30983fa058974e256972613da57e1a643fb0fe850205843fb72296f275c970e0588a4e180974e25fa08e273890213d962a247811232da0a60fd8d0e8e88c6682a81da0839dee02699027ec84960fe43f796b8ebd058cb6613e8b665319c8a058847207d9d71058cb66531974e2988a4e1808f9e75c845a058412f41881f604b41637229fb2829841e7bc847a4ea8e7e42590a682aa1e260983f603480e20589dee023892681f989e823511b03581de04b4f0b49f8f09441e18653050cb97d9ded422c9268f44f9f07d9c893dcd53a0f79535293cf721408a4d3dccb6613e8a4d3b5e5e25b8871a5a64c8f2c68b161da8c8d3a3ce8e59187025904ec33b087061c896e13b0d6461c396693afe93e8274e8f1c187125a64c8f8df8fa92c3cc8e3488d265944a4f2c3970e3a396d23afa9aa5ab8702819876a29397593afd6d25d3965a3af84f658a4ebf10783de32d9fb29bca0a53a3d74e5c394c6263a08e277949a2b696d217d85fa5ab9686a4c90c939fc4728298d8a82746c339f8d7a82a8e8e34986c13a3d95e34a986d298c9d68238a6264d9512257995139fd9526618d7a82a8d2e6184a63275a08e99c8a6138ae7e25584cbb57e95fe31495e5323d76659a8d2a5cd4c4f9619ef12dcc42675c4b6b14e95f52d9d62a5c394c605a811a75c4b0f57d8b0314e9751247cd12247a0a5298d502275992a25da08d27bcb6aa2f49b30e5a231247c91e660985e64f492b5d5a78e5c3491f247980e32b9801247ccb232e99351d0de0e795844273846c334898511aecba64ba46af26b8862a04a2211a6cd0e))))) (q (q (ReplayFast.packedGroup 6 0x4fc408700780220218da204ed4ea02ac386517408782491a67b8808636a942a08298ea249951681b408733584de7e88c6e53d848a8259c7a04e946621e98ea820402300780227799fa68248486028931e0218daa66694565f28ec61378f5a2348169021c0aa53d4023007802202780863688c362ff80aa14194f610792de4ea878a42aa936471844a3b19466317a4c2542811720389dd02ac47e13785ca05aa9361128ec689d40874699fa277895067b8402371e8c364c39c428049bf1007c18a13e8086007a092008a02655c84ee75980aa4e597a67dd9b5e6d6944a67a83162f18de23619ee64c7807671f81f66b9880e207a07223080161f58b7a1cf40ab33594a661da9ea0458f2259340237799d6613e8cd613b8d867b9931e01d9c7e07794a66b9911a2088dce821401f13b84fa0628086361828255c8de280986020c58c662f180fa86695725128cd60e3978a55b9ece30d931e539809e3da927a02a865a1998eda5e99f7624781f673d99fa68099fe01a8b462d28a16a54909642890a642aa21243b908247183d200783ca0eb85be1708bba1458826207881202d802246d8c5a0b8908e46782560c64a17156856a15b9ce275b8a2e934491f4c7956e28584420199a926b98b46203881e7b688c21f580162de891d285d31e55b9cf667f806a2d19ae6203881e75688c21f5925e2898a161d09d3616c82da0b394950a0c08613e8cd613b8d865e2931e5398282373908a54088226b9806a0199cf50a0d27e0289ece4468c6a3e789d1062c952021c4fa33584ee361816a21e818a43e944a0bba19e3c88de202388d226a8f9a61d82824e6912a4f08d360219de134dc49a128a0626d899e90a0d4f26fc84a261d418b13e8cd6361818a13b82828249fa67798c36121a1ba52990c244d8d36373a08607b9c7d34de09230d8d868288c7234d8f9f3d998790a0d38a37384fa33584ee36191823e7828246581ee529538b13e816a13b905e4e2a85261e551721e89da4fcc80e4fc54a700594a5542df9e7779ede541e98e42593a9540d50275781de777550307e81ee73354ff5199dde1219f9d53dc01659754f34c382ee72054ef08484c62498f9953ac01653254e770584426f64f6b31a8f6a12789d1057c41e05747df02787dd4aed2ba73381ea6f654e351f8f59537c49e1269ece55c927d536c2026f64f632c58f6151fcb168de547b005955d163c01616354772c6a3c50d0c2a60d0546f0058a4d519cb9e517c0165d3545b1da97a5515d3e6112545338c8f22a3f418b05a887a8f9930e0238189511c01659640d300580d1510c0163164edb8029d461109ebd129df663b69f521299dc150ad42a8248d8e825542b3658da282853e74018ffe3fc99894f1df5a7e7848a8224dab36aa086368a08136acdaa36ba0914f0dad26a49b426d480872078085331c3b24f0899625a8cc63fa9959457dc424579c814e2d05e61d418b4698dc24e2931e30d881e06253c362c90023fa99194e7deea10a9fa94e6e0767d584a277653978289f62127a05d4e4ce7e7d642830a09c154e2d05a81c52e34e2a06e2089c71123c48e4b8538b205881a71e531f2ff8c0a7b951a7469a091465cdc2465a98a4b784863029c4207b88226bc448f1239dc21209dc5123c49a1239f414c3dc1671f828310a9c4108ac22a0b482814b8ddd67d484867e552df7a79e8a1219dad4b6cf9e82152c707a81f200152c37e59ed610aa05d4aec1e207d9bf14a3dd6a746848a7494edb85d8ed949fdde6733844276b527b7b5a05e483c442755511b446912a110a0a21289de547dcfa2a34a8f5370cdc27d851a77b8842a7e851974609de5343d9263438fca647518376b842a771478b302878a224515f1229c35451d15e4519f661209fa9457df96818848a7d4514712784927d0512b7ba84a276b512774684427a2511b75a84a2733495311e8951432e086422dede1109d5d417d05e7d99f421259dc1417d05e511848a77a505f7ea84a2771505b7b6842a7e64f9f7e7842a7b74e7f82284a27774dc37a2842a7d04d3b0e09565343d9266464cc76588ff66554c5b31690023f8976d316d7523f59759293ca4e4008fea5d5440f107840d30fe0027b7856a7934c0f4458341112c44a65f8ff66654a4f5d48ff65da49d330e92c1247d4c68e294d1112d00211248872a08b323e847df01980c11cfc73e5d4976e3f197691cfe92a93140ab03e84ca02a458f5d790025d343fb31a91950fdd5265448fe6548401387880110ecc16254b900254641633fa8ff6545408730780861eba8760eb413f5ca89625d3413b304a5ee4ea413320387dd034c0d272240db31e8dc611784ba9bc94063b48ede35c8d09034def203480da7da813a82381327ec813e75c84260fea09d04fc09e01a887a238a07e307881a1eb916641482020304133034816297d84ba0fc9dee04c9d7104edef203480da21e88c6235a07e75c8c1e04e9fb210983f6920a5f904ec0d203688d675ca5f604c9ded) (ReplayFast.packedGroup 5 0x5108c860e68dda16284ee512987647d89424e48a762a59c9a9d48cc50c6cc869bc8ed250142e324e98ae1ffa40d059c16614084f613a97ca335905e081820e150831a6954167059945605983d214197ca41784724a382e245184a6221801e3b192723408ce233f8a7639e8e8227589de952838e667a6fe248a5b68e9438f0e381f645744730f48166007847214142e30079ade4f181fe0b843d305983d212f813a129c166666444b36b8d9e82543f708798fe67f43d3136816651699990e3d5224009511059c01e13b816613e8cd63769a560e3928e2e781fe0ecc016531438f61e98760e38589059c4fa0078dda13b81664f199da0ec8202457416761e987633b816616243cb7b89d621099fa10f1ded67e5842675543af23589290e3d3b240093b90c6cd9e51942e30b88cfe32283f63fc95190b8c2e23fc90063f7951a4af9f8254742e30fd95124b29f8254a42831109d71095c01652e413b857945504dc026573401f00780d102eccca2ea8cd1021c4a231a89d1008ca9ea1f401f0079f62008808613d91263354023007994a008945e02182122e79f59021c01e008994a04e40230079f6213e8cd644984fa13b85020079f5e6b59ad205a802251282ee03ba19e43e8de2514808e26f88d261d9f5670d99ea20784a6343402313e8cd6370801f00781da14084ea13d80220218daa50a8212083a572956942a61f944a335978a49f8da20289b5a7599ee671f80665f294de49e865a67a8eda66694564e38b7a4ba82c617e80ba67290461d0909a9f64087008801e13d8cd6140945e02181360838b9e43241370078022021850213a84f607694f6335978a44694de324a572956927a00a810219a931e335956e51282566d69d6671f94060199ae62038822207a08604da071095d31e335956e51294e609584420199a926b994062038822207908a04d9ed9095d31e335956e51299fe73d940601a9ae62038822207908a756813723087da32a8449021c50213a94f6517820608482ee2e78e7d008c01e0088daa0848951008c01e254850213a94f6081821253f401f008801e0218daa50a81360f1933904dd42a12e850610782ee36a82568249d667799ee64c7807697990a6418904e04d9c7d095d42a12e850610782ee36a8da27789d627b8a96601d90a6418904e71e813703581dea428136203887a27740230088951062cec693040870078139008c02200780867b9813a36a942a082892663aa12e81c89da21e841e)) (q (ReplayFast.packedGroup 2 0x371801d05cc79e1e88855059e5f663c8c860e69c9a94fa8d205c413b00781660e68c86510845e97d98f22218b960e3813a05c84b23b7a8d25f2902a5018a762a59c9a5158b7e4638c2621389ce4e4844a63e945d0e3c502007816611794420e3850612c81390e3c166007a5f663c845e) (ReplayFast.packedGroup 0 0x1f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18156055965705),(1,27963203592),(2,4439367833957769871),(3,114357),(4,13706939178440231),(5,29),(6,2309849960698873192589),(7,17624595265596),(8,64822407),(28,17557085610686),(30,22279759104525),(32,20150530116117),(33,2273762504370560518),(37,8813170423867),(41,31858448013),(42,62971921),(46,12815647716448300),(50,3283766948358286364),(51,3824198903642761244),(52,34409087036),(54,8425381299332267),(67,89758),(69,16520779472969),(71,2338025220769046174396),(72,4602589856089602210),(74,1968078747976291658897),(75,14176638770204),(76,15695472822345),(77,23123270279),(78,17624179212860),(79,8458420567183900),(80,3500891359399975558),(83,51199004),(87,9914565593133),(88,19361233424),(89,9024754727372971),(90,27425579149),(92,54625934),(95,2356524738373869723298),(98,9024756732229805),(99,1025201040337946809350),(101,2356308847961959900305),(103,969942528258625810022033),(104,32829983),(108,10915477799329305),(109,3735817413582200452),(113,2198916658883004014218),(115,14179607584911),(116,9024618896928981),(117,7259960828305030),(130,28103220877),(135,55399466),(136,31452649101),(137,9024618094753453),(138,14592727919236),(143,12252776573075),(145,2310108439505037849),(146,1182847683898858043447),(148,29032524948),(149,27418204176),(150,4277237421538617997),(151,29038555795),(153,8954249336674971),(155,14872042877590),(159,28501422229),(160,2364574882977436162597),(162,34020367043),(166,4512095445861636762),(167,10915272581733895),(170,17548881783455),(172,41756302),(173,6838365632402564),(176,17551302418065),(178,105667),(184,620176422372982130066685602),(185,1206541478491545654877858),(186,66975412),(187,62740109),(194,3912969837645868),(195,2309849960703174191757),(196,4330715600545134616),(197,31452124815),(198,2337790363848125536427),(203,8810758510844570),(204,21381065870),(205,25543128214),(206,25543128206),(207,25543126158),(208,13078081647246),(209,20217631100425),(211,25145982616),(212,34157486209),(213,41496720),(214,4512343257544763),(218,1182883606523211701777),(219,2273262788112291829398),(220,583790496118499569739580566),(222,620166746334363751884552242),(228,3908425483557385),(229,27295046827),(234,2208627126535142860979),(235,62235277),(236,37797904),(237,20079522630148),(238,1035020967604187319817),(241,3429362079872088109),(242,6626363081521197),(243,20217228447238),(245,10351222040579590),(250,10488934797694479),(251,17626477194911),(252,31855302285),(253,7436844626114605),(254,3948292186852879),(258,12805221734026),(259,16105367754285),(260,16103756617354),(261,16105367230090),(262,16105367754378),(280,34426681015),(285,8953355323399339),(291,6697972812773423),(309,17548748612767),(326,10384339718376452),(327,10774465836771379),(328,14664815966901),(329,20080732949013),(330,29167006862),(331,34274623129),(332,12815647305127461),(333,8809175004834451),(334,33616415),(335,23123008132),(336,4294053208339806253),(337,12806297577106),(338,16655125670067),(339,16654588274322),(340,28368791731),(341,16655125669522),(354,17557486951074),(355,62980720),(358,32932980379),(359,32931145365),(361,15146922896025),(363,8606190431797),(369,21311373730854),(372,17557352445592),(374,4439367835580985011),(377,17277631692471),(385,16589218718319),(387,262153896110553747752500582968854),(388,114320),(389,10492233063878159),(390,16868131039404),(391,2310107478105301047),(392,4511425430014730381),(393,11052161512006698),(394,14592735259277),(403,32932193941),(407,2309849960702234670221),(408,6597816280586419758),(413,2310263234823622060202),(414,1182763120097559780877466),(422,16313948932749),(424,17480965242513),(426,1192254240421764630403226),(427,605503771077880293263745668),(428,6415533343538712),(430,49114776),(432,1966107457730124298),(434,4566455509313231514),(435,1736665005568474495500),(436,29031214101),(437,20493313791503),(443,17557204854956),(450,1106771107883002601430567),(453,17547667518616),(459,24200636446),(461,1182883605215121791514),(462,13449172703538735),(467,34288793271),(469,4620673727434933407),(477,27425588877),(479,8949980403936398),(481,2255782325351905339),(486,26267915427387),(491,11406618723912196),(492,11406619797654020),(493,12806297577109),(501,15696548434117),(502,14595962014340),(503,9293627272469001),(504,15696547383940),(505,4511425704497862283),(514,15833180736585),(523,99984),(528,15903244784324),(530,54629060),(539,32408182473),(540,27835835019),(541,16108059989642),(543,3718155537649784860),(546,16513910227484),(547,32933509811),(548,20080191621641),(549,5984586550283639364),(551,5984763572326273548),(553,16311525660298),(569,4511953607518925965),(572,16245767637132),(575,201523),(577,1951427411780842861374479),(579,11759150178276422),(580,2292092596138572814),(581,11759150178276366),(582,8948671639214108),(587,2309849959943228694671),(589,32130567823),(590,16383207118022),(591,14321487285390),(592,16383207117966),(593,16383207115918),(594,16383071587470),(616,3101056443290811899919),(620,2171499380147937171098),(633,13238136266059289),(635,6849983777409636924),(639,24607800986),(641,9024747865200287),(642,11969020535539732),(643,11971292036370964),(644,1182775520751705418260),(653,34017225417),(654,15147331848340),(655,17418832654996),(656,32267872285),(657,17418832677012),(659,66126364),(664,12674016471205960),(665,7588219999861902358),(675,4457310005081757322),(681,99871),(683,22279223282185),(704,17205050908),(705,8425382101751980),(707,4584115650305515036),(726,28507685469),(728,8606205913659),(729,53313030669),(730,10874888962076),(731,4512340040784431),(732,2364574882970855560741),(738,3811562970972377611286),(739,6633810030397002287),(744,12393708111573072),(745,49114783),(748,21380014731),(749,1182847719701704894996),(751,28369562253),(754,16731107334316),(756,16524537583779),(758,4168023892818996370),(759,4620076144731939408),(763,8989433312671391),(764,51196001),(766,8454705553618968),(771,1792762621682010100868),(773,213885),(774,8742555905583),(783,3753621803877038133),(787,4618312381515200557),(789,32265789516),(790,66650652),(797,27971654297),(803,17626469588639),(806,66713729),(807,8812479994763946),(809,3626842835252187268130),(810,8918855859934362),(814,8458014430608412),(821,45154860),(825,9024617688955061),(826,1140123200426475392943258),(828,9024618094750381),(829,8494098489643693),(836,17349582624940),(837,3699591022661129),(838,12674634408300583),(846,17337741787676),(848,32530856627),(850,16592452820682),(852,9024756339007135),(853,16589228957329),(855,14829474134422104),(856,4602202692574348450),(857,34286171823),(859,17557486951614),(860,17487022115502),(862,17487022103726),(863,16448965138058),(864,17005708916366),(880,8316453907356198),(889,26268053337143),(890,8917410466334860),(891,8954181034798260),(896,34289608370),(898,20080191621636),(900,8915898636247692),(903,28485658653),(906,7047334972373016),(907,17626071410305),(908,9024618900069052),(909,32931145362),(916,47266868),(917,33887201460),(920,6020790444393520654),(925,25144671896),(930,8142461599575702),(931,12806295944732),(932,2262036257469598047821),(933,92830),(934,605581031159509433750084),(935,25855734900840),(936,605618015213882967109692),(937,23128252557),(938,1990149329749390351704137),(939,3843903803834832006),(943,9020693538705980),(944,17479757233692),(949,17479759330844),(952,8847113526539938),(956,4512343794415671),(957,9023447031152685),(958,23395327006),(961,19495186975),(962,13273114618411061),(963,2256065246798314555),(964,32935873173),(979,2226676954537872929412),(980,17626207213756),(984,17280318675596),(987,2310319823034555981),(988,3140567505939740696),(989,13449243308645438),(990,13449243307596862),(991,1173570164832963957310),(992,17551295594138),(993,1792258112626897789572),(994,24199113355),(998,7259960962522765),(1000,17626477227246),(1001,211839),(1002,17626477227198),(1003,17626477223102),(1004,17556547165374),(1005,17557085609150),(1007,8744182524478),(1019,4258728098762104877),(1029,8813171472439),(1032,5280543270716836868),(1033,605636479689572390838334),(1034,16309915047562),(1035,203559),(1036,1182775522472788799568),(1037,8318861794376749),(1038,208749),(1039,2309826275586629134),(1042,27420301340),(1043,207625),(1045,23123247660),(1046,3537448466769803309),(1049,1206365692757855750936747),(1050,199439),(1053,207631),(1054,1182775028582410907161),(1055,1182781566487657039338122),(1057,34556993215),(1060,11302994725613645),(1062,201509),(1063,2337862103750811398788),(1067,1211282345620396219653282),(1069,3429362618889694773),(1070,160640589042863799521590318281878),(1073,8988677133917858),(1074,4258729335705335853),(1076,12964290093174864),(1077,28103235725),(1078,17557486927023),(1079,213805),(1080,211759),(1081,217903),(1082,221999),(1084,220001),(1085,2292092597885236783),(1086,12805221734029),(1087,8422835583794838),(1088,213813),(1089,1957953422220024379408),(1090,14038809517709),(1091,3948154345245197),(1092,211767),(1093,6836922120737924),(1095,211771),(1096,26268053304887),(1099,14250072158865),(1100,32805067465),(1101,208751),(1107,222017),(1108,8527011621721739),(1110,201541),(1112,16797136956052),(1113,208709),(1115,215881),(1116,217929),(1117,219977),(1118,213837),(1119,211791),(1120,3392698035848894990),(1122,217935),(1123,16383070510219),(1126,207697),(1128,213845),(1129,8316453918898221),(1130,15102906911207501),(1131,4512205824618004),(1132,4511792034520653),(1134,7083676930625537058),(1135,276136600307031751799606276),(1136,199535),(1137,208745),(1138,215929),(1143,14252096437905),(1144,33871718461),(1146,8316591367289901),(1147,7081983121665035268),(1148,17556546614943),(1149,4620674970290837675),(1150,17555861094041),(1153,203625),(1154,32944007348),(1155,1755832327233042668069),(1156,1792762621681473227908),(1157,2292093694842002961),(1160,51438976060),(1161,8989433311098001),(1162,2256100638004920892),(1164,16590439289540),(1165,2310120247737570400922),(1168,217969),(1169,13273319566004304),(1171,9024618095294652),(1172,14252498304657),(1175,15695473642133),(1176,11759150178277958),(1180,17626478013678),(1181,17557488263887),(1183,4258022487162378766),(1184,17418832679572),(1188,9021511729979409),(1189,17626478013630),(1198,12938357274641),(1200,4258096021029550125),(1201,27963171343),(1206,4258729339731867693),(1208,13494271644220),(1209,17556538482335),(1210,81048),(1211,13237654154154551),(1219,8316453907356168),(1220,47269428),(1221,4477021452531759),(1230,32126883471),(1232,8811378326975639),(1245,2310108440176140341),(1246,83614),(1247,34288006815),(1249,2327141174671534258206),(1251,34426680991),(1255,4294053204313012269),(1256,8318657665534097),(1257,51184225),(1258,20080728492553),(1259,17557338545823),(1261,2337338838533113451652),(1263,1173569987810915810359),(1266,25546276491),(1267,4294053758350943279),(1268,28643005123),(1270,13449243307580975),(1271,8811238468959898),(1272,28642194053),(1273,66126449),(1274,9023984000853525),(1275,16314485279373),(1277,3843905729190507153),(1278,8918858414271164),(1279,8918235100058308),(1280,13238136261078581),(1281,2310066204542032763051),(1282,13237930111316021),(1283,4265088844609609),(1284,4566136509068048026),(1285,6886012574018337839),(1286,2337772031964966103692),(1287,4600933646637562043),(1288,17555459489422),(1289,1968278032465825703050),(1291,17415606728351),(1292,17557486925471),(1293,29712006809),(1294,34288797329),(1296,130177),(1297,45662254),(1298,27291900075),(1299,32131618447),(1303,62972000),(1304,3591766132924431),(1306,26130210138683),(1307,129153),(1308,17336668045852),(1309,16245767616140),(1310,32252157976),(1311,17280317884556),(1312,8455126471983132),(1313,8883046412466192),(1314,4511584128113225),(1316,6415532269796880),(1318,77968),(1321,23391656976),(1328,28491950096),(1334,6624293566816780),(1336,2365749202915385505932),(1338,32250060816),(1339,16452051607181),(1341,32257925166),(1347,17411172293279),(1356,4512342868260911),(1371,16247776417837),(1372,32123213455),(1373,19334705680),(1374,64852676),(1375,11840967948313),(1376,4024542159108594213),(1377,7610427342135949),(1378,8670639495393941),(1386,25011744829),(1389,31865277069),(1392,2310315555570870810),(1398,1196680899742067673079430),(1410,6556273499461660),(1421,33868019756),(1444,3970287446398942866),(1452,32260022326),(1474,28507678796),(1501,4511991336823322),(1503,4331881021423312044),(1504,25144671897),(1505,12806295993407),(1506,16243066196013),(1509,21381067406),(1511,6633775671874722321),(1512,25005945886),(1513,81040),(1523,2309813013807095421572),(1524,24206461151824),(1525,23380216818196),(1528,13378667594151477),(1529,14179603651206),(1531,33872500795),(1532,14252499091089),(1535,10874486308892),(1538,21239218204),(1540,1968079205579958332047),(1541,4475091667938863),(1543,1894048284620626441),(1544,12393710260365897),(1545,207685),(1549,32400839321),(1551,8457054507269687),(1552,300138674135202012910626620570),(1555,6020791612624900655),(1558,2310319824515142206),(1561,8988677405264034),(1564,8917891906114700),(1567,32275021486),(1568,27432884296),(1569,2198898610675049374340),(1571,3699788614818142854),(1578,2292127782259433527),(1582,153671001157223430222937863046298),(1583,4265431905122384),(1584,16383072353937),(1585,27425580685),(1586,17548612031647),(1587,16524544678060),(1592,4476188893410863),(1594,32132929679),(1595,8989433722661549),(1597,28635902614),(1600,16524543891627),(1601,14252488073861),(1602,16860746704530),(1603,28635905689),(1604,27835839121),(1605,11406963394220548),(1608,13238136269226551),(1611,3699591016882185),(1614,4294759441364491396),(1616,8918858810620077),(1619,1755652461492973095444),(1625,17418830575277),(1626,10317556886820389),(1627,2310108301523187767),(1630,12874072011406),(1635,4512343809883196),(1636,88728),(1638,66707585),(1641,9024612846361243),(1644,17626207213791),(1647,4566244398649936060),(1648,6556824359491755),(1649,12393710260369481),(1650,28501420683),(1651,13237654829449801),(1652,13238136269759049),(1653,23124058253),(1656,8421870150696598),(1658,4006951489216804523),(1659,6556273527832214),(1660,8318859110013477),(1666,123544),(1667,8460704180427947),(1673,3501490389229839492),(1680,28501420679),(1681,16588422853265),(1683,16243074078765),(1685,7331291509858349),(1686,32397664910),(1687,1211263862847665483643042),(1690,18145167022601),(1697,16105367230093),(1698,8318859110013476),(1712,8599510528846372),(1715,1211263591891507801577098),(1718,7259959070832655),(1719,62496963),(1720,8914590545564826),(1721,1034912703361480397316),(1722,27425577607),(1726,2309849961116707412109),(1727,7473129860442765),(1728,4265433519931981),(1729,21917385244),(1730,17555867385489),(1731,17626205091995),(1732,7332597449693831),(1734,17557352443551),(1737,14589760940060),(1739,8601234563455029),(1743,605636461217432907840571),(1758,4620673727438085794),(1760,2256100635178203156),(1761,26130208037435),(1762,25140472974),(1765,4331843912636899470),(1766,13627836408455),(1767,26267917541935),(1768,4511425017169654925),(1770,27019517063),(1783,26343379461),(1784,34013014681),(1789,34274623126),(1806,5588725115503012374),(1827,9024618892720309),(1830,8989020060222626),(1832,7444104398663094806),(1834,17555741306527),(1851,4258723833449583173),(1852,6626916873298989),(1855,16654588274325),(1864,9024618896923324),(1869,16792831993909),(1891,17626460667534),(1906,4258024411588745742),(1922,41480222),(1927,4406377435939408),(1932,2003120250418372100),(1936,10492441101620749),(1942,8460567284127789),(1953,2365583970761425308180),(1958,11413562613336580),(1979,8601302889474189),(2013,17626474051231),(2019,8315766733562925),(2041,9018898772949549),(2054,17418428455620),(2057,25009673871),(2060,4258728652537095213),(2094,34279874207),(2101,17546997218948),(2104,1035020967604187580937),(2118,17209454072986),(2119,31869739209),(2123,16524797616271),(2124,12389946041485),(2125,8811378329066123),(2127,8390126320280124),(2128,34288793247),(2129,213819),(2130,34288791199),(2131,25550470806),(2132,4566173758381447842),(2133,25009635389),(2134,4566173758384342178),(2136,2365785371485398455967),(2138,2310120247737564354731),(2139,16246161046061),(2140,8495681052187332),(2141,17626474052795),(2142,16589229743775),(2143,8914727983733402),(2145,4477021452532796),(2146,17555867406990),(2147,34558828735),(2148,6777925770110085685),(2149,3500504126356786308),(2150,17271987721866),(2151,22989052548),(2152,16383207117454),(2153,310057506562964908998429764),(2154,11302995804873289),(2155,4511425704489727115),(2156,8916104796272287),(2158,20217227660815),(2159,16796194517652),(2160,27295045803),(2161,23932512403),(2162,203557),(2163,187173),(2164,16861283575442),(2166,27970079897),(2168,199467),(2169,2183831177381321289),(2172,201515),(2175,8953355325263022),(2176,8354875116201114),(2177,8989365809806511),(2180,199463),(2182,12393570708109),(2183,16315023723140),(2184,8811239547181722),(2185,4511953607518947994),(2187,8918857738975413),(2188,4241209726855632538),(2189,25146769038),(2190,2310108438563426869),(2191,51170540604),(2192,27955369999),(2196,8918858820065980),(2197,6838640511356036),(2198,8882986581084332),(2199,32936921749),(2200,13483181986305038),(2202,16862759955090),(2204,20080728492548),(2205,9024618898758332),(2206,16863704746628),(2208,25550470809),(2209,29032788628),(2210,9024618900871373),(2213,7085755747341444),(2214,27019522708),(2215,17546996429457),(2216,11759152459977801),(2217,52245140),(2219,3699789372880132742),(2220,13238136266076215),(2223,605636479971047367548990),(2226,17557486919327),(2227,4566174034208326818),(2228,17418838702235),(2229,8918925657080994),(2231,6633810581368914505),(2232,50633669692),(2234,13238136269221943),(2235,6838846670840452),(2236,4477021460677180),(2238,25144671889),(2240,8318658069502604),(2241,29045396113),(2242,55915155),(2243,25543128217),(2244,64317079),(2245,6732608645453995),(2247,26267918594622),(2248,8914728121099418),(2249,4510276845343252),(2250,2051558879628159169685),(2251,15147331820165),(2254,7508385767961233),(2255,14252096430734),(2257,4601497697046066827),(2260,4006951489215751851),(2262,3104080830913861660),(2263,11839786261130),(2264,25855734900759),(2265,13449243306260015),(2266,612804715951486085588665498),(2267,17626476149947),(2269,17557083483807),(2271,33201667738),(2272,7189451021032068),(2275,16455824940206),(2277,34273574554),(2280,8460705125734572),(2282,181071),(2288,16864778488461),(2290,32943220404),(2291,64828052),(2293,3885349735819536011844),(2294,27017947271),(2295,16383207118025),(2296,17556546616507),(2297,11839114910340),(2298,8883743293020852),(2299,8318657663932555),(2301,21381065743),(2302,27824827531),(2303,16313948932740),(2306,13238137075853400),(2308,4602484093718705294),(2309,8318657934755980),(2310,17555867409094),(2312,16593392081550),(2314,16866929109171),(2317,8388133055454879),(2318,6886012573490379823),(2319,13238136807418965),(2320,2310106995448637972),(2321,4620287240226263101),(2324,2310108442729429072),(2325,23376050819604),(2326,45693998),(2327,2310108438563416601),(2328,4476745497730577),(2329,4476743353395732),(2332,605636407631978352910398),(2333,15696548432533),(2335,32399237701),(2338,17556546639550),(2339,4406374602403381),(2340,8989433314506925),(2345,11759150178277902),(2347,12706508276239364),(2349,14251322114314758),(2352,9024618890623149),(2355,49888915),(2356,32945055924),(2358,14321487258247),(2359,28642218641),(2360,52791447),(2361,25550470798),(2362,8847524773337796),(2363,51304526395),(2364,4602237942708659886),(2366,7259957204163206),(2368,6838846670838916),(2370,16314218419850),(2371,8388202041261710),(2373,7262022815260301),(2374,12875149950609),(2375,3898442541955622026),(2377,8460704186473646),(2380,12393708110518857),(2381,12393710260367437),(2383,4620674419198098594),(2386,17556679805061),(2387,14592727393421),(2390,32126884011),(2392,6556824343963164),(2393,16448965138603),(2396,32123213450),(2397,17626196965037),(2400,16455824414765),(2402,73753),(2405,22007428707885),(2406,28494080651),(2407,14252095644301),(2410,16447354001037),(2411,17626203261628),(2412,17415734904461),(2414,189281),(2415,8458019400897052),(2416,23380216818244),(2417,28628561029),(2419,3885349735820743971396),(2420,12393711870980176),(2422,12393708111568457),(2423,16592185695949),(2428,17556665624210),(2429,62215823),(2431,1967268544432590345),(2433,20217631100431),(2435,20218436406793),(2436,39489129999),(2437,14037734197265),(2439,67494111),(2440,63266462),(2441,1182775522469694706201),(2442,41434129),(2443,4866107376249082886),(2445,4620002472352577581),(2450,21231581209),(2451,25144671894),(2453,50633437755),(2456,10313970974198788),(2459,23126890524),(2462,27017948308),(2464,4619543834538301989),(2466,26615291015),(2467,55390868),(2469,2365585027127288547852),(2471,7261737586039324),(2473,6633810031202572845),(2475,11978433175173),(2478,11056284543244826),(2479,11971014608316948),(2481,26199199117886),(2482,4331843775197945998),(2483,16315023723157),(2485,2310106995454415413),(2486,8388202044415633),(2487,9024756740372668),(2488,16383072345223),(2489,14041762306692),(2490,12393708110519885),(2491,32402415305),(2492,16311526185131),(2493,29045658247),(2496,16317309627028),(2499,33887213236),(2500,2338024550336445880971),(2501,32528492181),(2502,16655125145237),(2503,4620602260527876796),(2504,9022547627671605),(2506,620166903853462719644654242),(2507,4566279105339288226),(2510,4566454682265155757),(2512,17549015999638),(2517,1182883750151756747326),(2519,8918854247750298),(2521,13378874294442555),(2522,4512335337909805),(2523,2310107476889466935),(2525,34288006839),(2526,11971017158466116),(2527,22007428707893),(2528,13238136266074677),(2532,27017948181),(2533,6132227667604318740),(2535,13238136268427847),(2536,2273262788112289967247),(2539,605513308098504043514104964),(2540,17413864512145),(2542,53516319),(2544,12530315181596),(2545,8318657934729868),(2546,4511930280606780),(2547,17557355065007),(2548,605581067505103240204822),(2551,5372203513187933706),(2553,24318588952),(2554,14870974401681),(2555,14114522477201),(2558,3970676264559777925),(2559,5444329621082100750),(2560,7296999017226894),(2561,14588969297037),(2565,153024760132162741365794717377156),(2568,25550747299),(2569,52465695),(2570,17557069061775),(2575,3826242612677078044),(2577,14321488044679),(2579,2309849960703174187652),(2580,17557486934716),(2583,17557486137007),(2585,8988604112669841),(2586,4295744676251869246),(2590,1034912775659350690308),(2596,16383207119502),(2598,17551303466641),(2600,4620001231375456804),(2601,3808369376994810405),(2602,305114664754767349611251709078),(2603,17555867409038),(2604,27836912303),(2605,15902170780814),(2606,28367743155),(2609,17556546614959),(2610,2272956118784661593735),(2611,12461322287128),(2612,17626476174523),(2613,17480431525017),(2615,17557083487415),(2618,12390349482628),(2619,9024756742478037),(2621,17273598859435),(2622,9021723539210290),(2623,17273598334602),(2626,18151609473545),(2627,17557486923423),(2628,16861284100275),(2629,28367202948),(2630,12805221734031),(2632,4406377430949941),(2635,12803069782666),(2636,7612630668764825),(2638,31061021380),(2640,9020142445985845),(2642,17626459618958),(2643,17555458440846),(2644,20080193718788),(2645,39222266389),(2646,34426678943),(2648,25140474510),(2650,1840990801943611913),(2651,21380013195),(2653,17689002727568),(2656,3753898253203294217),(2660,17548748608671),(2664,47412444220),(2665,13449243305475131),(2666,24607800977),(2667,34288004767),(2668,19493347871),(2669,917894696594267584400516),(2670,4545971523241130000),(2671,67500241),(2672,16797136160921),(2673,1035020967602979360265),(2675,5315868105148994566),(2677,2189945772035003479693),(2679,2310319202811289102),(2683,3826243863183645724),(2684,14664815962777),(2685,34558828727),(2686,17418833472196),(2696,25549422222),(2697,34273574542),(2699,99960),(2703,17345950353049),(2706,12047289496209),(2707,4477021452531771),(2708,4620001231375489069)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32332,get4 s32332 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32332 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddcfca1a390165ab424b174824a0dd92292eec01658146b30d995d10ddc3660dd8fc609280161a395fe17c8bba66345a7005836657843774ba824b17486b20dd85a60058ff61a385a28a08ba664397021bf96be5db974a2ae8249169c6b217491f50ddc6b217485a63c294fa0dd96e11acc5fa5268fc2174868e1ac85a28a0912e5e08ba61bf990e0058eb22d5892a2ae8e7e62a89625cba1865c84e7f0058e7e5ad46b33f080163f1868e0e0a2fa2e986b23bc95413f0cf0a00585a60e194b13ddc016379c38255145a716985d23dd801649e45a71698f765e945a73dd870e3f086021a3910617482a637985a62c6928f8c384be0cc51070e1801644194cd3c2cf0a0d451f70058f0d3f0d49a3ddc35213f97ed2c0dd421109eb91b6cd2e89894150d4c6da45185d21b6835227bc0165d643531b689ee17483522b380162c04acf00595f527bc6da5178ace0a986da3dd8fc22b386da1a380161c397528c7a1864a6973a30585a627b8b765c34fc336a841e99386f53ddc6da51187223498fc23ac868e4888f75379c5f2169877250d4dab0058da92b3c6da174868e0d480162b396d24058ba65ab4acf1b68016556945e17483523ac868e1c397522b3a18693ba7565ce929a5bc8c1614889ee5c346db37986da4574de717486da3798f7f0059771379c6da3da8de63df86da47d86da1a385d20d48ff239a801654c966547dc0165e096dd3dfc5d20d486da0058de63fca4ee4a990f264385a25d198225bf4de71b6801634e4b9f253a2bd1e1c01657e46db1e185f21b6478744686da1e185f22e74c8b5b68ba657f4b9f00583824ba8ba6551478732286da17c868e3ac870e0e080161808b565588e6a2af8f7e1e18b9d322c6da17480160e085f255a46db174835232291f61b6928e5ac46db00586da2ee8de65ad853a5774de73ac868e4888de51b6d2ca0058b564a3969a5ad86da5848cb250385a25a7528f3ac928d4b2ceb2005928e0e095414a3c68e379871a48851f700585d247d976549ec38653551f700585d232296e21b6963a32c8b565db922a50397021688f0f0e09569322c5d247d8c8a44685ca005836657e870e1a3a186643973d322c5d20d491f61748f0e1c38b560d98eb6005868e57795fe39c8abe8618f7e1e18c8a6c94f0f1c3868e0058f0e5ad8e7e0e0990e5504f0f1c38b563ad8602005838239c91223df929a3059b862e78f0e16896f92e7c0161a39562552904a1488b9d48ac0160d9960547dc0160e085fa55a51972bb8aea9ae4dab5b486da58a45d3174801636a9751446c0160e0955d174c01636a85d20e194cd174cdaa3fc801617496324658a4e47d91261b68b56005868e16896fa48a91e645380165b6911a598522b67184fe17251f736a8016465a29e44951970058daa417c3825584fe77a39f721109d1d36ac5fa36a8016174999258a4dab36a80160e085fa55945a3168a29936ad1961748fe6005905e5e992ea14e95d236a801657586da57892be13f95f9417cfe62af919617483820e1927a18086f647d922a0058fe61a385f23a3990e88f905d48ac2a639b8b6248a98f6530522b0058e6e2d8990e595801639b8b624af84fe5cf51f717491962af8fe60e0927a18086f6005949a54e922a47d954148ac70600583825268eb63f98b562af868e39b922a2d88e0655592be5579b0a554a9a24a352bf39b87063c3528f9baa5da5539132552527b005868e49e852e64385f25b3969a3a3824949ed5361b6954547de95a13f901d465ce9646581a646dc5fa52651971da833a0cf8b422a7a205457c0160d99601451c0165d5512b5d491270d995fd446c7061e445d317e85d143bc0165ff50a3407938d423e56667b8a9e47d45d310786f6174a1424ba45d310785d21bd508b5f4896e5cb50835fc9551322cc8a57a506306a92522a6833d417d69a51a96a927bcfc227b4ff300597693e7c0165cc4f6b00597613c8c0165804f0b13f86f53b6c4be1414e7f00596be86196a936bcc525a74dab17c95dd368c01657c4d9f00594b134dc0165274d0f00595e5221c01652d48572158885338c2121414cd355ca4e5332cb869f44cc79339a25322c5225794c6734895512eec0161c9871a57749ef32b89ed1f1d23e36e43731f183712eaceb239a8f0a5024b9f0059556a939545285c72657549d36f39be610a9bd124ac01624a9649254d6625db8d2e5cb492b00597025be96fe4c596ed248c1ee24294bd247df0e83c844275f4857215842a1099d95209c82673581fa77f48877fa9d3a1109eb1215df2a10d9d0d209c1ee0779d85034c01e034445f4b8845d1e2c0165bd47430cf97a5125deea76b84967a7473f1259f9919addc61099dad112c44a6f6413b01b9915007c13a007858d199c0164d2447311c81fe53645cb005975d163c58e145c0163ff90065d444db0059751129df9a7898a027eb447375781f671d445f8209c76207a069112dc421099c150f4dd1a7589bda3459d590e3dfa21099ee1) (ReplayFast.packedGroup 6 0x1c687261c396125748ba6585487f99b86b21bf90568a0a29e58246b358a963249e86b2585891a0d995d24b7a14258b46b324690564c1930218085221ac96120d98e6e57492de58b887e0e08b6254d922a13c924e4fd9b0a1dc487f0d995d24b7962e180963621f92791acc91a0e0953633586b121fd056489a85221f4cd74b7962e3359636a439279335ccd61a7879244f8c165f885f258352df415896e2618992588961e5fc9619246c382246963aa33960e54d8366574852e58596322af92de17d96114b7c692335850e1e492cb44e914a44790f22e88aee2ba862d49ed27a415491b1ac8f66246905549ec91a1ac505741596293e1cf860caa2ed493d6224c08972258887e528a33a586522b0059625484c0163da86be5a251f75178cb6464518f98d918e7cc84327ae518f108843e7fc495b463919225691970059725464c0165c3518f25b8986005970530bc0165b0869259d47cf39087ce30b518700596d9457cb7a9ce5147005934a0e192ad441c0164d550eb5a286925b550e73b19019364cd8a364a0f9437c14621a9871436d9f26a250b79a09ac942bc43276a509f4279cc61119db5427c43e10e9cd1389ce16389968d423c0fa512a19a2d1508327a8b76054a7ad092c24a35d507f59d968a24a968d408d9c694d96e5405cb76a704fdb59b93be5a24fcb2f184193f1d8860b289b66b74fc326d93d1152e91249385493dccb7a9ca4f4f00596953c2c01652b4ee700595410d8c016533434b0d2836126cc9b21064a0f3898a0d38ce6c65f84c0f3038a9a2009211303d18e2528b3e3034dfb2d4a4511a9c50e1a9a01536ad0c63ed4d53007a09d33dc01e80587b679747ff007a01511dc93e25087fe11d4ce75968d265d343630d8974d334dc9a8db4c5b37ea7152fec96e26794bd2daded615a9ffd2bdc9923aa4537025853523bcd2291c46232a591f105ac41e05a43ab406a1090dde9f20dd412b0be82a604a43772b6837626f8b761ee91320ea88ee8fa8cf61884ab78a6826269182a69718bb22ad4af3144901e03449e72799ca92b2d0864184ab7017a2966e64a6706aa801298e5ba24a4a130a983329a2a1950cbc9ea0cb49e31d689e1279cd1e24a49e34df8cd2a64492f281908d0eecd9a0ee492b3fea2dd241cfde54c428b0a28e31186c096186425b02582591becfdaa7746f3005a7c11bbc1da52646eb0058ec11b9cbfe29846df6c481351a6c09617f414f005814d19ec09688b46330258ce5174c0961bb45c30259c8d16cc09616c45a302586f9148c0961ba451302586f112bc8e21a64453012907d113c01652043ab4f88f4d0ddd3e2427428b0a29a5d067c75e06742ab2ac8a110a7cee619e424b15483a9049ca8a24b41131a490b5007cfba007409717e80160dd955a9929a0a0058376556809659684ea5264097025837600597525178516092970e1b9962a32d86de5b4934e4d1868e15687060f7879244e913e450911244790de4728626114844e04481260aa8e7e39b829e2798512408a9510aac2aa12b424b02583761b7866609284ae3b1900a42b8d5298844af02583761b7801612ad6d21a3975a1c397523168359092c5fa52684ea02586e614180160dd945e511824a5d485162da80960dd80161b9962a1b796d214597521c185f21688e7e5bc8e6e86aa595092c0160258376556868e1b9962a1b796d2511892a5d68ec60f787062df86663bc92ea09282aa0878e7e0a48b9e5c98d2a18c96f227085225ce89e22ad8a661898516965913a12a9fd21749fb512acb8643884aa12b85c22414a6702580160dd868e1b78bfa5b446330dd809651180165c98d2a2e182921b9962a1b796d20f787061a38aca25987ea36a86262bc86322bd8afe2994af32e18af22be8a6724391864648a6643a85c212a4dab00580960dd868e1b796d25118bfb1c1a14644f85161e44b9f21889ae936a2220bd82f2641805d24ac70663849131bf90da3a347372aa8ac2555417b05ea7fd0ddc5fa0e08386005837613a948d1bdceba2e7437717e83751b6cc5226498bd174cf967f6437702586e61b7868e4ba80160e0949a54d954654e92ce1c195622af90020dd95421e4913a450914a4478fa647290f2465a4ee8ac8ba255a85d2489900a42b95529ba954d174d2ea51e8bfa38a896e42090490ddc09600595621b7954654e87061b995363dc868e0af8376a43956a3ae8e6a1cd82de0cc817606a86da55443770af80961b7801655186e654d947a0dd82aa55a43773ae8706349a3664a692a285190e69ae84ae0b7a3f50d4c86226ba7c6936988d092cec62e6a1c242399ee10281023ce9341025c09645185d209280963df424b025915e025801651c85d20258ff20d482fa092868ea9285a2643a96244ba28224a81763e786fe244435300580961bd83520e19485092c01634e8097174824a27b824a02580166024097005824a0258daa10786f62e98375025c24a1748c9a1a3801602597513bcc0164d44e7f00596ad)) (q (ReplayFast.packedGroup 6 0x107a6f12f2c41e2f24bd31078bd1050c1421ac4cf333c86b150bc41e96c542b107a5a9509c41e956540b107a5654fdc41e95c53f310795714fac41e8f953e3107a3150c5c41e0c5515345486b14f7c41e86653d785f86b14b4d2d21ac446f11b86b11b8c6e21ac446b11a86b1119c4661ac415b05686b1116c45a1ac445711586b14f4c41e855414b05286b1102c41e1024507107850513fc4fe1ac44fb13e86b1139c4e61ac44e313886b1344c41e344416f107816d105c41e1054413107841133fccfe1ac4d0b1078d09168c41e1684523107852113dc4f61ac44df13786b10ffc3fe1ac440310086b14f1d9421ac4d0334086b1055c1561ac53c31a596d54efc0165d953bb8d78bbe6728b7684d53b30b39e554e9c206939539b0079fb14d5c0164e2976657e803700d85fa1e8403717d855a005974e5d78abe0a993563ee96b202a94ca8a7852e597983e5b590ea335850e5cf8ad64c9a5c68a18f961ed826200d93ce4e5c4f614853932ac8cd54e2cf66406538739c801644893da5b5912e5ca40cb0059782a9296d643a80c94e0e96e0175373290973e5d08c525bb536f5b4850e5ab48a72299acd4dad4ae14394b14d9c1524bf401388480114d8c01e8294f8799883b500dc0363e1508300d90813dcc0363dc4c0f00d8c0d4d7c0368ab41b700d81b5334c0363344a1300d8a1104ac03604a4b9f00d8b9d0d4c0360d44cc700d8cc50dcc0360dc42e300d82e14d6c03694f46af00d86ad05fc03605f42e700d82e53abc0363ab535300d98411d5c0361d5534b00d98b942ec03642e534300d98114ccc036a6d419f00d819d4cbc036623532700d93f54c7c0368b3412300d81214c6c0369cb511700d91154c5c0365f3531300d9b7933ac03633a530b00d9425050c03605042b700d82b54c1c0368da530300da2554bfc0368bb52f700da501358c03635852e300da2d54b7c0367264ee300d8ee14b5c03685652d300da1512fdc0362fd405f00d805d4b2c1aa5a952b700d89c62dd89eaa054b03a94a8a210a8b012dccb727ec9d4210e9eb9322cc8a5ad50cb4329f221089fdd432c43e10c9ea9355d0ca355843e1119d0149ec27609f8092a7e525395c8479493c01657a50573268281408c3663684fdb407a1753f0e4ce2e9854e6324ef37ce8426769432793993de0c9a14d38cc0165bc4dff7ac843a74e4b7337f84222dc4dff7bc842e74542830a09ef274584467cc428337f82828294dff10f843a7674d577c4843a7604caf207981d2fccc364154bab005953d1c2deb67cb843674446a76a99aaa2d145eb7bda0be10a9fb50b7cb562af8ba9032c2de57040430108016199838614092ad010d31219980ca01085ea1af80160e6839e4d593224c283664bd98ca4db8c1a2e9931917ac66601080164c89b0600583665e092f5032ccae015c0164d9404332b80164d9937a1808cae2fc80162fa805600c804e0e780421a7931235585ea14480ca1a981121438f961daa00e7d2870a4c24d574de86664c48d56005936e38c935d355c0161c0870e4db85ea4c64caf4de8cae005839a0e78d564d5936e4c882fa3b49ae21a2868e1d287524c68c1a4c24d574c48be632b80164db8d071c3835932bc0164d58d0632b8b7a2f98bf219993124de86922af801617a931a1c0850e0e083864b392ae0a98ad61e491424b28af625b932a299933532bc0160e6839e32b86662f98abe2fc8d561e8943e0d9938217a96b21c08cd5355d3121a480164de85ea37f8d564cf4dff005805600c804e01087020324d5738885ea1998abe2fc83821e4996e9f2913e4b58c5246882a64f5a7929af4d07005839a0e78caf4c898ca4de43df0f786967ec4bf319990022f9c0164d745eb3a1839e1d982be17a4bcf66986b12c5cdda11e435b3f586920d64aa74fa9e867884a6365986b120bcbc294947a300596891e7cb1693a4733005963d1bdced2a3d46a3193a71a37f8f5d0b2dfe68274173007a065053c0165a140cf10e9ea9016d66e59c96763ae87323f640535ad96da448976d011c1ca0ac40370058aa603380362deaa2e49382ca1e792fe50b932620b925201693323bc932e48a8b524738fa693b8a624dc403720b8052011aa2e4938035014c016011879e0b287a2a198d561a8aa2e06892fd011c0162f3882e01680462f98d064d6936a4cc8cae4078051016c0ce3f082c9014ea2e493a5be84540473bc80cea8f8bf100dda5a0b28036016805201181aa3c19385033c14e3bc902249382ca00d805a014804600593724d880ce39a8abe2d383860e092b64b481aa1a8a9aa44b81723b586f64c9502349380360168052011801603393522d3814e298d3622af82ca1e8879e0e192b649481aa50e91de252935a408932e3478a61493d3a63bc522b2aea5311e3c78e00750570c8946111ec47a69386b1335c692388996d246cabe6cf487f39aa1911acc01621f953655f86b2415891a58487121c0a359246c6b24158ba6a6a960921fc87e58e86b2) (ReplayFast.packedGroup 6 0x2e78d1e59e894a8a988020908eae9159681183c01648c94aa016969614b955e4018b821cc963e3a2966e1c48d2a3dba29a090907e59e8b5246c860e9ba8abe5a3460f21791ce479911245f914e49887922978a56183507f01089c28ce96823f7caaa2d397d247491a29e54f6f34a96761ce896748e924a45f90f26138ae6671473b361907d016d006005923252a873258f82a63a2966e010873a4a892a646290f2348967e605805a25b967a6e297d205d9682259a33a59d47330058e8a59b9782557953e5a58fde44892a643c873259f93fe348c2a60058a665a1930659d47335e080163a2953e5a5923252a9686016cd22557801659b8fde44892a643c8eba361804225b8f6e5f4967a5a0a33a01696762b9873148cc01648c553f005a29e4ffd4aa48cc3865a14e8b17d801654f83825a1437327a8ad23a2837248c535b96584fd28dc7ba44c93fe28d8e3a2198bf54c1e3fa01080160e1922a52a967a06a89ae21882b2936990601752835bc973a4a09755301cd9a3014fd72f19305246cfd22464fc31d68fc13f3c7029da487f3f5887d398cfce6164d933638d911f3ccfa1f349672598e61316c5de316439f0e78df62fd50bb2e490b9244c9123b542e30b89359114c9f61144b0f2c380a90b9cec60b956138ba94ad583c8ea023815d582c0165ba55f300596f9579c0b20174a1785b821e6d6842a6a4471f005871e28596691c7c71e1c88bb923ccd0223c55d331c80e29f755cf5e597a5572c2fa14855c716884fd570c6b61a5955d540d5020c3441f1078169540cb7a540525f2b5a9c2497916156fd2dea3455bb15b9bd556cca2239555af0538f423cd8aa5350deba78b85827fe459b8c48df61668d420cd55a70538096569a8f90e4d5ae56c856e7e49d5271b83927d355b37fe9da67de839273055af812856e84a55a76b1856e6f155976cd9aca15b9bc948dc8ce48d4aa72a99ed2565a04d568e0d27bf85827984e775e08e75563d58e7c69ec615c9e15563d58e80d856a79b559f7c79e7215aa039566df1e843858279c55971609e45564e0c67bd856e807558f15b858278e557f0d795ed55cd2dea314f4f005952933ac35e33a945e5ec89625ef4ceb3d38cea25997ad3d3c99225b97a933ac35e5ee45eb2ff82022088da66b942bb8f385fd08fc23e0ae97a508fc46a14885a23b484ea140821208182ba025804232892ea17da2a69a3a3ce9a28cea4cb81522dfa7ee0bf823e1ab864618d8f4e0d7801657d95d657795261c485e93d3c0aa2eaa36d33ac9ba32d80160d795f92eac5ca3ee853a4d542bb025804211a82ba05a8baa13b852216882fa2df8f4e14f8f9a0238ce93d3c5226e282a65264bab11a82ba148846a141978252642bb025804211a820614082b2148a4e66e2a9621d682ba02a932e32d801641249072419eaa1109d31241c42a10d9d051e6c262017472f7de9e9615b9f4d0d7c3660c780165d4835e5318502113414f025814e1cb8016025968d1ccc79a34892a2462a2a11cbc0961cb8f4e39a80161a3838652a8baa1e8890613a87312eac096005838614094a91cbc72e00580960e083862ea94aa4e5c52e4e5472f0d980961cb555f0059671553c0165b455374459b9a0174a07281a9910a7c29e501553300597561a796d14adc0164ad51df32484111d2d1de55446836b886821d2990954bc2fa1d4a32154ad5265c989665bc5527264896e5ba55235d68d225c954eb44583314c1cbd621993053c3cf0e5d653bf0e095494e1c38251152b71b186965b750830079b6d301cc062058c32a1e4ee31099c5126ee7ba49347272dda5de26e88629368d4a2e48ee24ad90829fe435b1a386b654240cb1d78cc502ac01602a945e4ef94ea0d680ca0e085fa557435b005870e1c687221c996d65ac965e94695f9032d45e0058382557945e1e880165d793be0d995fa0328ba60d696d5032c01602a945e0d995fa5d787a24ef8fe253a91065ac80ca59793864a791ca500973e4eed32604a8771107c41e4ee48a710788a5547c41e6a1525310792511bdc41e1bd4ce31078ce1278c41e278515f107a259423c41e42346b345786b13dccf721ac535f4d786b1546d8ee1ac5517107a3813b6c41e3b6492f107892d3a9c41e3a9413710781350c6c41e0c654ef10794ed062c18a1ac5513107a35d2c1c41e2c1550f1079af9099c2661ac422708986b11aac41e1aa502b1079029542e4c21ac5507107a84d540c41e6bf54ff10798c51ddc41e1dd46df10786dd53ec41e6ba54f310798cd539c41e9c4430f107830d006c41e00654071079405537e7b21ac54db10799d5114c41e11454cb10799c1419c41e41954a3107a16943ec41e43e549f107a0253e6c41e3e64a8f1078a8d525c41e5df5487107a3a1186c41e186453f107853d435c41e435465f107865d520c41e84b547395d86b1174c41e1745467107a975516d50e1ac4a071078a05515c41ea3f5453107a8f5512c41ea46543f107944950ee4921ac5437))) (q (q (ReplayFast.packedGroup 6 0x4088a722a686d22834197010801606595ea8ce902291fa5c1065cabe005a6ea220a77a57b90228c28195424cd86407462f005831e4d5901a0e1836252b8e6e4e5909222199ce1b692562bb8aea14b911e52c936a1a4862d424cfba0c79356407901a0e1801652b93960d88abe0a98ada424852e99e94b2090869291094c2a7e8e0665b50932af80160a994ae4e5852e99e94b2090869291094c21ee879242482554e5c70214b8d9d2bdcc522b1a1a50c0d01a4e583021bf879b4078f3a2b58fba1a380160d78baa57f8ace2af879a343a4de493a9a294d479b1a38af645087910c0c6fe3ee814e1a38302005835e57f8ace3688abe38885f665b95dd0c0d39640641070c0a1362d181062c0426b09a8799204c01638790025ce470b1c2881210984427fb56bf17d94990ecc0160ec56a72a0829d539c766539558f005835e56395fd5a1c1565e94127049833158dcace261924d58ae4b642f560793392e936ac6fe36a8e8d563c14e5818ace9198da1539c2be9d0531355883825d44e1f38797413fbc0165a14fe700597152e2cb8a78e85767b14b8b158855e78549770058975274cb4649f858269f45bf3fb85be1109629247c8561099fee1609e29215c8121609ce610a9cdd204dd3e10a9d9916fdd02760842a74b448b1c580160ec848a07f8202274448b14897a657285a23b48f2e0258ba617fa30e18d9f8e3ce871640684ee5e581261bf8dca2158dde3ee80160ec814e5638fe624782d6214868e0e187925118e7e5d697525bc913a12285be2b18b8a2049c450a6c71616885223b4809604d816a8a28b7e40684ee37297a6572829a5f9a2365e585fd1c5c5225e995ca14b80961c54f3f040a1ad1d0cb9658d8ec613784ea3cf94e612d84b212e87423ed4f3f13785aa58d8f3e3c99311539c47a28594e654453133b180423d68c220349312570563758d852213756975d4968f0e183615a2c3863c256870d7814e2b38da257fa442577563758d978204356375a186e216a85fe58d92e95a1c5a213756838c397a541dd0be41da62d59fd0fa1bd829f18e8646194829d59ed50a340947d59dc54236580cd4c7dfae1099d6d4b6c6fea3797850f1d2da0f145674c79c1670b8566704531f4c79c6a15e9c554c7c55e15b9c853bccef27fe4f573d78f564c7901959cce0633c46cb0e186c9515ea220d54f6f1ad805910ccf6e4e7843210f9eb14c3ced25154eeb3c58ee92dbd30e2db843e1089c4959bcdde3758d5559adf1e10e9d894a3c2a64a3565f4209ac610f9bbd593c01e59355730d097a51d0ca9e1d044070e6840655c565b7a3843e7dc564f8298d5281f9f6a97f9c8958fc8069a2563b0be97a51b2d4d21b294d54e7d39e3db50cb432920f483844610f9cf9483d20e7b55057404905558dd5ca27f4fd339a8b4e3f4a4510ecc3b2535563393997a558bdf367fd842676845d31748fad58adea610d9d01589e092345a071020dee281ba09a7948082a5556230848169586d61a5889a6215d9a8d588c5621579a51587c06a78c561b6c89a9215a9a65523c69e52c4f7b005948d341cfbe38587828bc46cb52685fa0058d0601643b30ec80161b2838252346cb00583b205386ca5348d070b794cd1b2c3b2341836634d8ba60ec8d060d98d360a9a64e00594ae1c68e723418ed23f883b20d98d360be868e3d994a6306879202a913a4528fa643c8f7a4f68d1e52f86ca52e922a60d8885341cd06367487f995887d341c0160538d0653356170d78d353f8c0163f894c54acc0164ac55e7371948155aca7e29aa7e9555c0165c6553f005955552ac5fe1aec6ba14853ff2cd8a865e9949a0cca68e03995114f2c42267952db4f29ea210e92d94f2c3c610b92d94c1d306109842e7835307789843a781499f261899e52e52db0f19d2a1089cf94b0c0165db527f6b19aca2d14dff37f96e626594b937fc98a25e94b5150c54237f842e1089d0d319cc6655a4593164a719498c5b274d805948ede0e0b39c1548cde0210f9db946ce4ce06d92f535ccd7252151a73eda3e251450cb7be9d7610ea05d2fecda63668e8925dd0ca2fe89765c9487706a8be221d518385393ca44550cb2fe94c542bdf0e10fa0f141fca8629f89f657940b329c8a7a02c47a31e892c11aaddca460843e1aa50074b68b832e0843210f9ea52e0dfce1089f112dbdc0e10c9c251aad0ae772466b19a8b810f2cf1a1aa40cf0f280ce10b8b6d3dbdfea82884227ca4e8b765a0a210e9f29348db5a688843a6ad4b837329cc61089ccd2dbc4227414a5f50f99ea1f94a5743291a5225c1e207d9bf91f9d43e51487e610240cf0339d31200d09e49f47a31e884321089ef91e8dea210f9fb91cec9f606d47332558895183cfe22db405b394860e01685021e8460f00593fd016ce8a17f80165a1801648c94aa0168986264896e59e96765fc967d016c01601696960ba90060a9923252a8bb2010860e59f8d2206a8a6647491da0cc967646892422c68b362cf873a) (ReplayFast.packedGroup 6 0x1e4913a44f9142444911e44091ca17d862e5a5936e39f934e4d1954e51186261718e6e70e94020ef83c20f983e26748a520a5a3624a0a2b23008e0e09087b646f858601a80766f5448714f84860ec45eb526853f00084f512ac96255f448b00580020d795f60e184f634d44870e1801600086e212a44372b08abe55843a30058de65b443030938a410a6c09627f85fd065d00a13b877904dc14e005835e577819657f4003148830204d829a0008f2e05380960e88a6a2a18a8229f8b1e2cd800a6799aae0cc9a3a10d821e191863a6b09a9aa45832202499aa2139aa22078d0d0e8c13613a81361ae813613a81361408f1e3cea61e40683a202595ca632875a3f0937e2d1a4e624ca4f10e8c0024ba830224181363cd85022ea835e32d8da626e85be270801632e40f32e9809601086365a4854e939936603c88750c0c52204d829a0008f1e3ce8f2e08182120c08636939823e15c80962ef873218a865e2879a3e6a78322121430304d82060e8808a0c0809601092eaa3a8f8a53a430314881360e88bbe13a86ba140808a0848206076829a3c78f3a3cb8096010814ea5882d60c0a61e1a2a136540822e1aba51e33a959276c9ea67c38bf27a344872a29ab266b885234388226aa43a308f80010b4cf0634341370b48f1e14883a618f93fe05a81365e9949a1d4a75e93e97950b4c2d23cd84890dbc52218d83a50b4c52218e83a50a6cf2e3cd82d20a6853d0b4c00210a85220b4836e191821e15c80023c78f3a3cb850208fa61e19787310dbc2d2000836e084814e3cb842a0e8848615b9fe27139fd617a9f45121c14e10a83a27e29c3e7e185ea7cf436f13a82d21488f3a03b863a50a8a8e46984810b4c4ea3cd85223cb8002110814e0db8646192863643688561a685020b4436f3cd8f2e0008442053836e12186bb1488f1e3ce829e2e5848314090190dbd9f615b9a2d000cf363c78f3a3cb814e12086d214880021919b2e13a86ba0a7400314886d205384820008f363cb870a436891e15b9f8e19286361a6850213a82d331682323c78f3a02582d20b585f6406a8ba8ca854e93c836e3ed46d312080023cd8f2e14f46bb6ed856e6ca453f05385220e9863618e84877e3856e1c244830008f36121848a02594aa12083031408301120c5228a084863cd800247a9eae13a835e3be84827a444871488f367c880027429ab66ae8f1e3ce829e18e847e0e981da8be92ea0b19c267a4809e58a83450e9d7a68a09499006c48632b40033cd8f1e3ce8f2e00680020539f2e7869ab66ae853e15c852219786362919f06280835e368a4e60818299000cf2e3cd814e006853e15c8f1e3ce80021609a7679d9a7a148865e18d9e660a69c060848206207884a0ce8741000c14e3cb8f36006853e00083a60258042148949a4ba86364d943a7053853e148816a4ba86364e940033cb8f36053801a6ee9bb614f85723c78f3a000865e0e940033ce8f1e3cd8f2e6ed814e006853e15c9bba2d1800222ea0e915cc64a14843a73cb8f3683a814e006a11214f816a14886368a09cb6084881e2128741000c2c63cb8f360538f1e6ed9bba84483a20e9887a6e8a10220587ae45990520009cb514fc53e15ca04215a9e7d15cc58215b9e3d14fdf2e78685727b2401b3cd8f1e3ce8f2e0538bbe148853e6cb830e006887a07686ba59f86528be865e4ba82c61b49f221fb9f051aecf2e3ce8f1e3cd853e2ef814e6cb801a076830e21e80961e686ba09f82c621086d31c9856e80f86d280b4727844872683a46bb3cb8f3a1ae488302582faa3aa9c24ed48437c19f22076809621e86ba09f82c61fbd92e70946bba70869b1ae86991e6c5223ce8bbe3c7814e3cd8f2e14f9b2e006808a02580420c386ae84d865e23282faa3a93b68ce879a7099f227c488221d0479b0538f363cb879a1408ce91e6e03215ba1011d0c35e343453f148808a2ef809618a8732886864a18d8a1e8a0865e6df8a8a6ec853e4359a4a6e9885267783222088d0d1ccc09618aa9c2886472764b9cb51b4d92e718444f9c585f688642eb0d78da10b0c2c23698d9a7ca42c37c48d8a7c541a32b48a361ee8841065ce6e0058fba065900a1138abe0d995fa0688d0e26499ce1b6925649b8ae22b98b522d3917e45395ea3688ad60b095d6a2695ee1fa9ca22bd828e1e982da1d0a9f90b0c0161c4984e1e495ee1ad94dd068c016065900a3ee844e0d995fa2af8e6e15682ea0108ada06895d61c482c23688b7a8ce879a4938b5294d9b024748e0645ea9fa3d7a3061e98ca21cc95ed0b0cabe388996e1ad84f5068d2fa4bc8e6e11f82c257b896e068937636841a325b8ada2af81da39b855a010a33a4938b5294d9b02217861e47391d23818e0e312917e45ea9fa1e987322268d8a329890e245906e1fb80d606141970058fba0658f06580419739b855a01080163ee86be16b8e1a06895e242495fa2b3a9222af8b566488ea2496926a46890f20658d0e25e896257a95ee1c9a41a)) (q (ReplayFast.packedGroup 6 0x3d28ed2093812616881e23d0944e03fa50a06a81ae148825218d80f2041800205395a2350962e0d784923be425316895ae08fc00203c81062c040f309480f2041800210782ea08f9ff1107c00203c825208f9f310bac00203c825207894fe053809610a9e82160856a849a046166990a096c5f64ba425303c81e253e85a21488ed2041809601080022ef808a54093022c28b226c79bc210a927d03cc1e21688126000814e0258f4203c825a56585022f2844d03cc25214885a256b8f423d29eee07894fe049814e03c829f0d782ea3889e09094c5a21488f4a3d095ae7bb95b6053800211581e253f812683b821256680f2212881a1d0424f000814e094841e2d141e316885223b480020538b7e078824e22f8f420a795ae15c8252239841f2749bc50a7c1e209388e21688f4204981460548b7e1488ed2000814e2ef87322209596239424f04981e205181521688b7e1488ed20258042000814e8a28e06081846e4ba9316118846a0d782da9a3888e2b38ad62b686ae0a782ea1078d0e2ee824e55f95fe2588fd111bd1166e2446b00081e2049809616885223b4820608481522df80420539316a58835e2b384621de959e0b686ae2b58ada0ba841e343824e12a4463148812607880961688ed2000a28a081a9620518b7e01082422ef841e1f38e3a09a8a324e88b222cf963e4d4441f14880023fb846256343b309d90160a141e3025812614885a2078846a00081062c08cee3378cfa10783b111acb7e3b480423848092a4586ad107c4ea04943b316880020418b023d090b61488096010836e4e3846256f92de569a38e310958a4ba436f041800235e867258b41e316880020418b023d082ba33b8cde33e90b62df85223b48096010814e56b864a18d89d2334886222b88b602a959a2128f4d049c002053868e049836e078846e11a97a61448d9e0d8a95a0058f0a53187022af996e3818e22a3b94c1078c126078436f04983b1078c46a1484127107810600085860498b0207885a210780020538f420dba695078c10600081f63b841271078002161846e04985123bb85d207881fe07d929272e9bfe1868b66486461b11b800272e8c120419c5231b8532330887a63a9cbe3629cad174c46e00085860419bee7509d9e07a820231b8c127369d8a4ea90aa40e8532330887a63a9da23629d91133c38655341275e98b9a52682a61078002161814e02586020e986e24e38ba65e082fa18d86421339a329a5879a3958dee56c8a2e04944cf11b810600081f67149cba7908b66433446b00083b24e39615107c41e1488469107d49a000809613385d25e983a62e682a64e38ba65e082fa19083b21868bbe10786e23958dee2b58b76049461b1908636041800205380969a382daa759ba22b5959e39582021b89c5270c842a72e45d3133949a025816a1b88e562b597a60a982fa5e5910a0b644cf11a8002168816a4ff8ed28a288be86c97a5115c0020539c32702858273042bb04180023bc429b4ce833e13399e1041c1061154253000814e6f2927e1609a81041c106148861a0a64107148829a148863a04184b613a9631041d43e1488656194863a191809601085a23d1a11a0ae810603b82222f18bd62f8a4d28f2934a8cb8b9a2a4816e86793a228c82510aec65618e80022e596a63ea410714885a23d1943e195865219180960ae8caa9348412672944204142bb148863a2e6871e40d4107000814e9c8877a041429f000809611882ba8db429b0a680021748462510429b115800205386465658aa6195865202585a21fb827e27a8b7a0a7829a4ba47ef17d8646000814e2a982425658656194863a025845617fa28216883a613a943e32a8fed074c00216881d23fb47af3248cd1174c45602585fe18e87ee1eb800212e84ee17499991fbc65218e968218e8002140999a8f3a36d1ebc5a2195863a02587ee3218f4a40a802a1eba91650147af2e587ad1fbc5a250f8656194863a000809666c8caa67291de17487af66685020e9479b000814e7549d1615a9ce91dec0020539b326b1856a69f41270498aa11d4e0ca1e0a08d1d3e08a10f9f151c9c2c210f8c0a1c99c9e596a0fe5879df91c9cc0a10f8d9a48c9cb202681ee01a88223e1470b30886991b4d6762dc46bb012943e1f993de0bf8b451a6cc86342468b35e854219cc0162c346271a5918517acdae5ac458b162900a3d445c7a609c1d161dd1607d9c3114fc0163b5448b43f8aa1121d42a25043e738e8e422fd43e327a8b7a29743c33e58d79029c0a619c88e50d3cb422ca8b362c6866e52841371068d7e9224003000813500dc3c207f820256e9bcd000c0021448036025834d0f0c1fe0809be90efcf8e9e84137000901e00095c65e94037000803640483be04d97a50efc002404901e1d3851100dc00214482a66fd9011000c002137800214f80161b880360a5838652c8706529429755387065114037121900a14f800217a848a00d801611a86e23cb8eee05380961a38fba) (ReplayFast.packedGroup 6 0x36740a73028d19028c34e02940870058e8d01ac0027209c766f68c6a443401f13b801d00dc0a2021401f00d84fa007836e43e401f00084fa01a80360078f6636180124638dca402a9be4e790062958c6a30c8b6e20886e647f91c234c890a3e686a9038c002370406b00d806aa2b816a13e406b13e800200d8d4e240801e3d98d86004806a512939e4638c6a37790062958c3234c922e48186e62088b6d01ac0e60baa6ae0574037000801e11e84ee13e943e0a08dca3778036250893a52780fa18881c500dc00213e84ee11e803607389e25274037000801e13e8282402803613b847a01a840e46da70d01ac002007828237294225e940130008012828936201aa05e01dcf96372901901ac002004a0a20638dca01d85068249c7e7d89ee630d809e01a8e0a3029096a5aa2121c483cd01dc00201d8012828847e13184ba7799f627e9832202880e2086818641c906e40ba1f218583ea2eb87020f5421b0008012828818e3729482779850612e9fa67d880765188c3682440770009c7e000807607d9d65082c002004820a8284077000807677981ea71f40770008076004a0a253ba0860809c7d082cdca4d840770009c7e0009ee6004a0a2063820207aa086779821a13189264299826082a51681c887a2aba091004c31601d8246000a0920008012759842a0009c7e06381f60d8432b03e832a67a89b110ac00271f9ee622490a641380020049d6671f83164d88dde7d881f61f783e3314841d004c00201d9c7e0c59ee6091821a11690967e980127d84247000818e519936101dc0027b9847e71f80767d8a60e42c909a063831612d847a08683e2430913647190be4139fa631c8c3a12fa05e091a0a6198a091091c00281c8796456909a027806a0e28fba8248c0aa549626207813a2d791ba0318c6239982450f8c8ca0e9c08e54543170009c7e0009ee60c580028218d1e824a13e302a0e10c5c0027b9806a8218076347a09284f8c0a30c88223179202426915aa54855a0c59fa60ee9f610c5c002824818e6d69b5e03e84b60c5949e141943e2f18be203c8de207182fa4238f2a39789fa289813a81c427702393e9086c00209d40770009c7e00080767799ee606383a605a887a0f890d6824a0722ab821a45543e30009de6347818e821a89207b890a00594bd0e9c0021169fa61b590ce8728277224a09101dc002779800201da0728249d6671f881e09da90901dc0028249c7e000807609dd042086e2129849f6101dc0027599a6a4ec80027b99d6669a82c6077809a01d818e4ac8c0a035838a0249f629849e3242c855a47b821a09d43932038f11063c0027d88002140818e120999a829418f0009b5a13d9c7e10a83e211e9b5e07683a67799d66035a092115a05e29782160638391115c09a1268322a738345063c00271fa0920e99de60f89d6603585020768f9682884a20638cae607890281c880e23089cd113c002007442b00083a677983e211e9f6202884b281784ba828847e75980d60769076983418f02884a206343e30009ee60009c7e01a83a6779809a084a08607684ea13d83e250aa0927d89fa630d8822146a1b9107d45e102c3660e0935651e43a70009ee60e99c7e0819d66019820e07684f64fc83e3000a086824a13e2088c0a6b99f610e9c00208184790e4c0024d8436f0ba97a50d5cdc63758fa10bac00227842d717c80590aec0026b184226db429f0008b8a30f42530008c823218c7e1a98252560a201094c002a29424f0009f1e82384227f6423f000918e50a828103cc00200d816a3a994da01c97a62e680f23778a56401949a2db882208088860dda1da21285fa8a9808e0a140f300080725e98f524639442007a9924ad407313b800200d80ee544926253680f205a90fa01c89aa3e6963101cc00200d816a03b93de894951249890fa50a94da03c8de2404807217ea1420d541e30008ef500dc00211e84ee50f956e0788036432823e502840a5129452040824e4158caa55ca599093e4124b6423f00d83a501ce5f201c4037000847a13b823e102865a5e284122f193de078956e52697a617e875a0169056159a2523d483e291d8dde59b884a00d8822221423f000847a04080fa5739499078c002498847a13b949a5e982a617e85f64f8a14e53241d30008d2210f8446679414f7cd843e8484127000878d03cc5d619685562f88415000c0f25108001041c5025e940ff4bd8332178877103cc0fe13e80f103fc00216385021c540f31638001025c98e262945d000c00213d8125000c0f204180022c080fe08f824203c81e216885223b48126041800205380963d28f4242d92ea0b5835e09395a607484ea140a5827968efa2f2962e8809cfe18f872e0e4849e7bf424f096823f148812600080968be938e2e985fe44b80f204985020db40ff08f8522094863603c81e216881260538f4a3d080fe085a4e6376824e3209e5a9c0829e0ae424f1488252168864a3d08f4a3b4824d03fc5a214882521928f42)))) (q (q (q (ReplayFast.packedGroup 6 0xc88d0d039c002034847a02e80260118b7e4068ec63d7867a3918e3e03997a608492ea4018baa3d38ada097937a4cb85aa8f640e7000800e285847a84d901aa648016039850617b876a1e88ea605790c636a8c9e95240e7000901a11e82060848b6e0ac9006107952a17ea80603982ce6ea92ce4cb40e7000847a0849006081a99215684ea17b8a5603980861c98f961e8411f17e86ed034c00201180ba2dfa6de666918d02ec0020118cee285847a3618b7e21e8eee02e918e3778dca4018432295811e034820a2ff8c6a32f921a4879206466815203c97a63c5824622e845e1b94153000847a07682062db86aa20889a1047c0020118cee00980ba4638dca10c8dde40184ee285847aa14800e2df8ed219ea1360478016000847a2db895206581520818f061aa890a4cd846e57b4197000847a3e689221aa40d3000804633b80ba4638dca10c84ee11ea85200586961ba96465b887a234b81965b2a01a90898c209d40bb000a852510407f218a8b5009c02601f80ba14080a902ecd8602e80d106fc1529678a7e1ab402700980d301680d201141470ae821d009c02633b80b902bc00211281ee19a4027000804629597a6000804205181be372804603c8f1632781c610c84ee4018a1611e8b7e21e824622e824a009802e01895da02b8c0657082861cf86a9092c00211e8b7e0118a1606f80f23c58b9a84d815d091cb9a84d960d071c0022188d4a0f9811d06fc0020118146401805a01f80aa36986b6004414737780b9038c00200480e2345905902ec07e40640b3000821e0fd842e4f2407f00080462df887a01f81be0b181c607680ba11e80ce05180b2a64805a22b820e23195c203482b21128f265a4992e81e9cf215b9ed902ec00201f81c6a1480463b18b7e08480ba401a6de3d78a561078da6366801210c95c23e58675051c00207184eaa14804611e80ce02c8e52270820e26b80161ad8cba19a83666b640d300086b603440ff1db97860f140b302e81c608580b206a80fe39440bb07181be01f804602e805902cc0020118cde07181bea1484ea02c40bb337804233e92de13a8ec62e581460548206238907e23980ba8a9822e0ec805e953963e0f940bb054814641f88e69a2958a4cb93020ac84521db978602e40b30009a5600080ce02c841e3d38d9a9fb85421fd8d7503fc002337804233e92dea14804601f81c613a81be3b18b962df886231da4da09180ce695821602c81aa3c9841e366854224d8d623e589f20f1958a28f937203f86f232e424721881460548206967932e41fa2a60ac88e61aba92d071c04601081be5e98002a1485061da8cc60a9833e5208fb239e8e828f392d6022847906fc07e17f418f00080d103fc0020c093061b340b3000858e2dc407f000a85202c807e3b18b962df825aa6487668dd82be539a4ce4188bda09240b313a807f0008ec6a1480461418762a0a85f651540470008d0211e815646d800206f8ec64f1a85201f80b20638046340847a056814a0558042107949a5e980fe4bd91b2933805a0728976874a3da07141bf06f807d02ec00202e8b6a79241c3055949902ec0ba78485627b040bb15d994d01fc00201f818a510407f0008d022f3818a02c818e011847a055887a3bb807e52682465e9834200581c23b0407f0008d0202c818e011847a055887a3bb83164e69eba78b9ff201f8c1214990a642a982640e80ba361897609e88ca2769e9a7f143170008eee0c59e5e0049ef214c807e486a1ca89c4317091860a0bfc4ce36742470009e627bf9fbe819824683340b30008d0211e8156526800202c818a06384dea35428751194a60058972594427b0009fda8239f1e841824679c40b300080b2340847a05591b506fc4fa40640b30008d0211e968600084fa0638046340847a4068002052815a01091160558ec61d9805a4f1a91287185fe4d7841e0b6a67a02c81be25d81c7276829d063c002340818e29885966b882fa071424765a8525086c80631141cf37284c20f0418f3b48d022df81ce27d82fe888800211e815606397a5073c00229880ae07340e70009e52369801102bc0023b482fa1a040470008d0211e804608680ae84c80e629882fa6b885f616740e713e80022df80ae34086a2086847a011805a056828684c8ad61f380424d7a9162e681561378016039818a17d862e39f954e4db944604486923e49086a3293cd039c002005804202a901a3b08f523dc80d289aa93a1a480e508cd2de3ec40ff000a0d64a3901a6c340af000821a0118d0211e815608c85aa45180024f18d023d48dde1e7a2d229884eea14815a05291164d780fe0cd80ae1dc85f21798a1e09e423316a80023408f5243993c5086c002073cd02071d68611e418f00f818d011c00208b89f6340847a05281560718ec69d780465e9418f0ac818e93e404700f84de01141c70008d0211e8156071823208b9ae25e9a4ce5af8771071c002340847a05597a6063c2b212fa4cd039d6da59196e25b09216) (ReplayFast.packedGroup 6 0x38c95f20a38ab644b85cf00593bd0a3ce3257c8abe04980165828ab60c782de2b08e6a5bf8aca5b9860e9ba964a473a51a2159112993969e142828e1c685cd2b2ced2005879e3818aca2e9969d2b2ce6a38c8abe04980168ba92563e98e764f696492b0c0165c04ab7049853a3434a0b1a7a23e6e144f300596f2005838217d95490b7c0165bc8d0e4ef80165bc8a0a13c969e00597020b782d513cc01628297023ac96f22af8b564ca8eee16d871a62a8fbe04f86ca5bb84f24ee4a0b00596f228296ee2ad969e14b96c29238a2d2adc0164ca87664c983862214a0b0058a0a14b96c1282ce1600596f22af8fea51a928a4a190f2472a5d28ba813e47e969d0efcb360ef468f04991ce2b085ca00597524678be60e0836655895fe8a68a662ad824217e972e38797d69ba8b4e3818e265c58a0a3fc87a61a34ac300597522f9851694d97160e0836655895fe8ce8a664228e1d162ce061624aa7203887a1ea86ea1824a93407818d153cb1a0be94a10abc76a8df8fb50a8c2ae0a8854d2a3e4ae1b94a630d99751295c44e326938e4ad407f01fa1fea244a5326189926204a4347d93d2004413f3d3801604f96f528dca361da975a0498e765b4875e39f91224aa914e1bf91b69df805928dd49a39d96d293396be39f8a3317e805a151811128bc5fa0164a270e68045287dab27c39aae48d47af7dd875a1eb873d285c6f60fc889205a422350f82822738222234a231117c44e0714003000845d162c0021624a0f00094e11d3c0021d3475300087511a2c0021a246d300086d1281c0022c5466b0008669280c0024834543000854127ec00235449f7000964d27cc00258649e30009305274c00259b49cf000965d26ac00231340830008081268c00248e49530008f5524ec0024c74937000967924cc0024154923000a6dd0f4c0020f440cf00080cd247c0023a249170008b6d200c002200490b0008b71241c00243248e70008bf9112c00211248bf0008a5522bc00240148a70008bcd226c0025424893000a275223c0022294883000908121dc0023af4857000952d210c00228144a700084a5206c0024f1480700094390a0c0020a047ff00092511a8c0021a847ef0008d550f7c0020f747cf00087fd05cc00205c47a3000918d1acc0021ac454b00085491e7c002894479b0008cf50dec0020de43f700083f50e3c0020e3448f000848d125c002125447300084711e3c0024ae418b00081891dec0028b4426700082650a2c0020a2476f00097891d8c00241941130008111135c00213547430009b0d048c002048473f000a9911ccc00284f472f000a9411c9c002506471f00094111c5c002a1446f3000a8211bac0029c746e3000941d1b7c0024fe46d7000956d1b3c00296b46b70009a551abc00273c46ab0009d211a3c00266f46870009d191a0c0027a2467f0009a9519dc00268146630009d61195c0026d546530009b51192c0027d746470009ee1190c00275b463f000a05918ec00275546370009b45188c002756461b0009dd9185c002814460b000a07d17fc0027e645e7000a06d178c0027d545d3000a06916ac0026d045a30008f5d166c0023d4458f0008f59161c0027774573000a075159c00282245630009c8114cc00282545270009d69148c00282a451b000a00d144c0027d944cf0009a91131c0027ba44c30009e9d12fc00273d44ab0009ed911ec00211e449f0009c15124c0027384483000a00511ac0026bb4463000a001115c00281544530009b7510cc0027ff442f00099b510ac0026ce440f00099b90fac00219f43d7000a0810f3c00271e43c70009f590f0c00275743b30009bd90dbc00271d434f0009e510c5c00277043030009c350b3c00277842cb0009dad0aec0027334287000868509ec0027e742770009dc5097c0027d0425b0009fa1092c00274942470009fad087c0026fc420b0009d71071c00282341970009c89054c00277b4147000a065039c00246390fa0a040b30058c660e09521011c0d202c88d6238884a011802602e80d205180b20398e9623581520658aca630415306f85fa05441bf000a0827f284227c341973d3841d054c01606540b3000801605480ba01180b20338146065c41e38a83825bc8c525d4415317e802502cc0e613a800201180e62709a56033814602e80b21508d9a10740b300080d203989c2011884a22d80b2051802601d83c617e85ee4baa1b2021414703480ba01181464418be600081522dc8ffa199415323588e221286663fe824e26480164ca414700080e603480ba0118b7e0548ed20658b7205188d622f88e206fa1b2000824e0b2884a3d380161728f0632e419705480ba666938e3a58025054c0e603480ba011800206393d2189858e2dc88d623882060938f0600593c20b2884a32e82b254986de4cb40ff00080fd039d1b600940d301180ba03480e605485064068d6a5e992e62a5a435054c002218847a08182128cf8b6e1aaa8924018a5601d88221e89062)) (q (ReplayFast.packedGroup 6 0x4981b204a829618f870610289920e082ae5f491da49082fe59090d272a42ff09582720a583822e582fe2b78ee627f82be3a19caa2cd84890bfe29e17d96890abc27200596aa17d953d0a5c1b21c0863d09cc12a0b7812606c82fe09c82960ab87020de42af04a81b209581260b782fe09c82960e88b7a18082ae1c183e224a8d1e72a80860e184ea3c243e3264801648f83823aa8a7a2b5833e52681a654e42af04a81260b782ae0bf82720a5863e0e8cb7a1bf87660de899200587920e091425508ad63aa437b8b892ed0a5c2720ab812a0b78ac604981b2180837a0a583a21d9a76e39f43a306c860204a81260b782ae09c837a0a5863d0dec666005876a82e8a364c99726a6a955a2e187ea39f870210a907909cc2fe0ab82de0498ec606c812a1a586920169be2392867a2068ca20de919225f9be21998ec619e8ca23928ac65268dba40c924a2968e6e45d882a39f87a61d98a4609c92fd0dec0164128b5250342ff064825610742af0b7819209583e204a419309581263b181b218083ee06485c201680160b7869227e82ae0de41933bb81923b183ee095812606c860204a80160bf8c5217a937251787020d886ea5c487aa48a948a2a9a32682d91ce38190ea09085fa1da911216c850a13c43634418ec61aa889234087560a394f50bfc01604a8ac604989fa1a5818a1baa0e6a0fa2b249a90f20bf91925c48b5a67142ff1ea922a5ce42af14385e9095ceee064a2caa4381b2402871604886ea04a82fe0d8801611382aea7b82564cf96aa5c28e6e25e858a37e4257113a2ca1c5900a1ea828e0e184fe09541234028ec6170804204843630bf8016a43871640281b204a8b5a0e8897a0d896aa20486921a58e6e0168cf23818df90e8c2fe005a90e1c5900a06c96a240086921a58e6e0168cf2381a45213f8dfd0d8d00a40086921a5948a59c80590bfc12a06c8716402866604886ea19981221c5919240280165ce87aa0ab869613e42af1138609089ccd61a4844d06cc12a00582de0bf875a0e8836206c900a2fb871635b88420898d1e3538e065c9973a879919106cc2fe1d6a28204982de00583a217396ae04a945e39b99d24999242495911231482fe135850a0be8ede55681b2511a0ba0ab813e43445cf2e982fd0d8c3a200583625d543a30e882fe005836214b8d390e8c2fe50c82fe0e8852e1d682de005812a8bea4e64e381aa102838254e854655444f353d947a06c96b10e8c3de0bfc2fe0b7812a0d880165b7954e40093220e8a29e59184f25b285465b5871604896c65b3a6d628b45474008c522598b8d13cc5f65a68e6e3b1932248981aa5b597961b68b1a2cd8b522e796c50d8c36255383de13c8eee4eb8eee850873e4079d8e06aa16113cd54e0d8c12a0058aba2d584f2049836215196d60b799c631491d647691ca490a2b22799699151ceee1d6873e1bc8fda407884276387ae0ff81aa20b436313c83623bb90a113cc50285083610f7c2fa1d6a30e52643630e18d9d0b8ceee005869e54c89925b542df00597525a380165d482de8a7905d0b7c12a064801659882de5d48aba0e0956214b91861c182e226489621729b0a5cb42e300597523bb8a4ea68a5d10b7c0165d4869e46182d314b905d09ac0165a54193005975204a83820e181260058be65da95620d8852e8a7918659881925cb85f65ad826a172900a1c581225c597425228aa6381869633c95a909ac26a2bb8afe671a3aa613426b005896209a91ce97697d22ba97425dd9be2016426b447917e6138afa9ae84f5064c52e46180168a796621c18ec62f981aa5e58b1a2cd8b9e5c5922a479914e96584f504ae82600595f209a96fe0b7812a0648e32a098d0e00583866c294b509ac12600581924ca812a04896ee2aca826343a90e5a78e6e1c596e62d7a2ca592826a244900a5b08cd6016863238c828e2018cf22c48e0638fa452619894e0b8a69d0a3c92e0f74193064878904ac12a2b0426b0a3819306488860e18e31086c706282419357c8ffe0b4812a005970238c8192592a29e4ef41931c68e322af85ce0168ffe04a80165c0932a086819206684f25a787120e0954a14b96c230b8cd665b96ee381826a28f421b04a80165c0aa261c685ce0168e322af8ffe04a80165c0932a5a787120e0954a14b82a65e596c230b82b22ec833e335996e15196ee381818e3808ad69718eaea7e877a3e48f9608692d68ff471b0c7812a005970236196fe0b781aa38c901e1c69d8ea52964a5b092be5a7471b4b98f8235a8d81173ce32005838217e954904ad5f20058e320e194b638c83661738f660498016343871a0a98d862ec901a04a96c221596fe1a78a9104ad32a04aa96244b96ee05d86fa58248572e68abe005860293b92a643ca5365b98b7e011888e22688a62ccaa4a26c45cf1738e311c6c28e00596f600596c293b92aa453870e0498e320e1935a221428f00596f638c836638c8d0e0a380160e0852e552428f0058e320a3838652d428f) (ReplayFast.packedGroup 6 0x1b18055057c1060e687162388dd651b8909041c0d22d081063098cda4b78355041c4ee0348b422ca8b362c6810651d89c65198dce3eb8a5e11e410703480eb03a808e140815d034c22237582220418cee0348375041c2220348c263718cee0418ede059890a4ad844d041c22203484ee2c98b322368cee326890a97d8a5e0ce8105088c0d211e84ee140833650f8c2a08888f661c97a62dd83420de801e404437b5e9834237292b624c8e4e39e91f10d0ca560a04223034847a14084ee1b588c2519822211381d252697a64238a5e0d0437737183762e58c9a68d9aca10e84510ddc8b60dd8e2e88943770a088da889927e220843a68c40d314088e2023a19e0dd87ba03497a606c8c9a40487a10ddc8e2023837686780d203c8df230a8e4d0ddc8e222e88ca237a11a0dd8a7e27a850203c88528f0437722e88de2d18502184433714080710bfc44e21d42d3717855e0f342c728186b50a5c6de4974293212812905cc0165b241472c48b3a163405305c814601480165988be613683860d981260e094ce57f956206a82a6a589796299833e4618b1a2cd8b4204a81b21bf8b9e4b08fe648a91ce3e9a366a698606172426b06c900a49d886e18c92dd068e18a06c41730a48052005966205c8d2a17284da005838614094cd05cc01657f81a205c82d217241730b1817213680520059662145826a2708fe6183976e0a591861c18382558a29a17e85f609087b656aa5621e684320b7cf9614642c705c84da240805200596620b485ca0b192c21838fe6270968d0b4c2de05c42c70148d8640782c6858873d0b1cd863fc91861a78af1068c4da00595fe240805206885ca25b82c60498d7a0ea42c7136896e05c82c6005905e005a29a17e85f61ed95aa95884610b1c4da00582d10a5c75a0be8ec625b8b9a240801621e86e232a8e1e5f491ce45fa4a605da96241741a300595fe05c84da06882963f989560b1943204991864028be6071a10a1a595aa3518d3e4c695190b1c4da05c82963f9895601480165988ff229382c646187061a784560718f9615942c7255805200596620bf87120b142ff3b784d61d6a0c2115a0ca36f86be82f805a3bf853617b8e3683142971368b9a0058be60a5819241742c72e996b50a5ce1e005871629384da0a587163fc80160e1838253395628a6852e17e84fe09086262ed80590a5c7163fc8eb68509185068c01657f8172136805259892c251087221838fe606882964f6a9a639c8c89068c0162f98b562d3976a0688e1d0a5d2a643c8fa6136805200596624b0860e3f994422e6829625c94ce41784da2e68be606482a63878aaa1a342970058be65f48ba23878436064e33a0dd41731368052005966204a81b22588aba4b094421c881728a88afa2b9902505cd17e46291ce4a8a5da2ba9415051c0165cb40530a5918613681463fc80163fd869e06496b61c08172488805105cc296461801606496b61c0829257f81463fc869e1da817213b901d064c4da00582920bf95fd051c4da005905e13682c613681460a58626113801606482ffa6a968d064c29646196b60e194ce8a78fce5db414700584ee1368146406836657f83860e094ce8a79561051c4da4498be6051875633f8c8e24841470518126136829606493120a985f26f880523878fa62aa868e5a3419356a818d051c4ee04984da064901a5db836657f81462d38b523878fe6340859a39282fd051c29646185ca04a89920d995fe1c38eba2ae98aa5ad875e05185ee56a419306491250bfc29646180164b095aa1c381721d7a91295887cd0b7c4da272968d0b1c01644942af3b4858d0a5c01639d91290a4c01629841b30a5805a0a482720b7819206c80160ab82c60e1850253442c716b83861408f090abc0165d585ae39f429717e9a0a09c4293852827306481b2180812a04980160b7901e09c869e54c91e23da8292a5696b90a4cc5226480161878b4e0e09746643956509cc1922a44257249833d064c25606c812a00582de09c82965ce82ae0a48e7e06485f6556419309581920a5812a06c82de00582725ce82ae0a48e7e72a82be0b18ade2e5833e0ef83350a4d45e3148ac6005812639b87028ac926e453a5960bf955a0df82925318cca5c994de98991910bfc5b6180a4ce28c42af0b7812a09582965178c5200582725ce8ac6064812606c86fe1d9876a3e58e7e5118e6e8ac8226499805a4908b8e5c9a7e6962a62663091910a5c2720b7819209582961d9876a3e5840a04a81260bf91d647283820ab42ff26480160e1922a5f494c25c2965663085465c842af04a8c522b18016049a2b25aa954217ea782016429709c82de04981b204a82961a5869201682ae26483820bf97d247591ca17b8c522b1a2b200595420de838652b437b0a980168a796420cf85464b242ff04983822648c52005933e54f82a617d96aa18783862d694c24d98d028c3833e08394750abc19209584090a5c2de064825604a829631484090a5c0160648256))) (q (q (ReplayFast.packedGroup 6 0x54d423306e80be01141bb01a8a91037c06a09b81220378d122318471057d00e06340df01a850600b89ea30981e60578b963b180de5208eda3eb8fb63c98a762a7916202491b601082325e9a20206e82f24cc415f01a81e602f802e09b815e3098042009999a53c8bca24292e207bcf2625440df048826e1e340bf00b806a09b8c260e6a5f6321990223187ba04a80be048850603784b212e823202a40bf309806a64088c697d826e085402f01a826e309802e04a87e21f5802a23180be97d8c8610484ba105840602a80de061c4ea04840df266836e07b899a16140bf04a86b61128822033406309784261a1402f01a826e309880e09c88c62c18d1253c8bd27969902887a6ce07992e232083f6112802a00b806209e8b4609d84be02f81f604840bf12f84c2037844a15081da083866a12589a202680be410a1e241a95d206186020c7830509dcd12640844a033880e3028276124828e076820e063866a3c9809a24e85823e1428f640824a033844a3028d122c18542141847e1a18346a7190b21b4909a3c9a95624e4277033844a344880e278842609d82463c9818d09dc426a559096429a212413a90a09d820e141847e0d1825d09ec67611a842619f427309b827a01a828e063826e085a5f609c41ef07b81de0f042e71e381210a5cb322c98b420f2428f01a826e309a58264085421ad828e36680cd0a3c41e063406b376806909bcc2623884ae56d826e0a38dda4fb428f2b48d1253c8bd207992e2063a61e543426f56d89ea12b88e20238c262a287f620e806a3448bd207992e2541425b2138129088cb7e16841e73cc818d075c65618d881e103419710b85aa2078651038c9be04a408358890d6084808211f946633889be0bf8129020c212536962222c88d221e83ae00490d603882ee8678062022808206589f604880ae088408319583ce194864a14c86460d380829838c1242c909a0ed855a15a84828d4a1d1038c8be0388915065cd8a158851297f8571054cec616840f3096881e17f40af377806b140800213b8d8613e801e02b812a03c802a023806a375902a11389a901ac0121fb87fe1db882201a40f38ffa27a03c40af00084fa007812202b83a611c40af00084fa007812213b815205a80ae06587ee20081ee07983b1065e21e00a902902bc0ae0b1415320381229bb8ad29bd828e11381d6375819607181ee05441d7113800213e801e13b80120758dca08f421f2978761075c12200084ee361821e075826e209428f00084fa007816909ec47204841d70db83c615983d61b98bfe47fa9c6884827a98481d6161426f04881ee07e83160b382ba2ff83ba023a6e609d421f0c085620db83fa087406b01a849d09acdd2403419f0a9819d089c36e07c821d088c37e51e834a4d54003212800204a419f0ac9381064cf0601441671fc8129058c2e69f34123048801653186ca00594c60d98d36526812246d805a059901a03a8016535805239a94c62af81623b48fe22e9978252b94a65248c1a90e835a4a991aa52e416746d949a058801653181660d98e7634d41670488016014805a529816652f94d639a81623b48fe2531836634d82fa1c7983652e812a37fa23a37e94c23818b7a0a5416704880165358e6a5318abe0588ed23f8860e4f694ba4a78d5e1e74163048801653594c64ab8d9e1c391b601681663de816252e8b520d98d360a980522af887e24694c22678dfe255a5c603a94be46ca17a0dc8771058c16201441670059575058c12246d805a00594d63678eba1c38fe253192ae2af887e93b94c24a7949a5e991ca9028e0686f913204a8e6203a8cee1dea30e5e585f64d08771057dbe252641235e981220f78d9d048d49a17d949a04881b200582a618094c617e805a99e86924da862e1ed87cd048c01653192ae06c8b960f78d9e05794c204894d201481625268abe06494ba0678dca088a7664a1a9ae05942230a980520058ad209ba9b9067c0164ab8b9606494ba0148122534819e17ea9b9067cabe005a7664a1a95a059d1ca584415f0f78d9e00594c64ab8b4e2aa815e4028716a43a2ca52e891252b94a60148e6e0899002016828e09a951a3a494bd057c3de367801653181b2534948e5268eb60a980529e49b8104dc01657b40eb02a815e049945e00580ea17281665b5840a14e83824a5878651e8e869338a325ac40eb51780aa04d875a03a4137005945e06790ea0e0947a0d98135067d45e17e9119057d45e446835e17e921204d4107041805104dd356063410700581665b5815e57e8106049910602a82225cf81365ac8e6e2d88f6a107836104dce861d9819e8e58b420bd83ee04d8273011901d088d45e8ce9119059d45e005815e57e80aa14b9119057c366517410751780aa09c80eb0058889034c0165cd401f03480ea04184ee00780d251d89c651987422ca8b362c68c9a2c0963a1f9410713b801e03488e23368cee3758b2a2cd8b422c694063268909007c106057871605985020074167) (ReplayFast.packedGroup 6 0x688ae03b805e023807503cc06608481263cc875209384b20fc406714080160498b7e03c91f601980fe762820a767820e4f4a9627638e763c38d723399da103fcb7e3cc8a420ba9019019c01603c806657d40f303a8b7a03f80f240840ff03a80160498b7a2df8b1a03f9796a92817606a812e5c297061be811a5c7412f03a801632d812e595903e5c8412f03a80165f491da490a6a62c3811b0ba811317e95c200640ff00581262de8b7e2d28b121cd8ba2474917a0e0904a54f8cb622788a204a885e1d240f34ba81265f491d245e8b7e2d2836626e8cb622788a204a885e644813501fc12614e405700597560e083660e195663c88122015971a01f966603c852e44b8f7e1838f9d03cc07e59980fe3da80565c689862d4838604883663c8838255996de04681b26c685fa03c8ada5ae805a478a9323e7850e063811234a82dd046cf7e43d805101fc0fe3da80565c689862d4838604883663c88382559a9aa8a797823df96de14f891a014405703f83663c88386048838255980568a7978205792b6138405703f83663c8838255982a60e1812204980560468f9e03c98c206a912e26ba846403829a0ac807e08f814211e411b03f96663da811a04a8546014411b03f8f6a25b838604883663c883825598126015a29a8ce89c20908fde5d140ff0e180c503cc1b229982a634e40d71da997a1cf84d23f640c71408121030c1da5e940bf2b6812902bd2d24b594fd029c12603a80524068f06063924e2b38bba04d8b522af878239a88ed027c0ea0498f0658d409b04a8c5201440833c1813501ec7822414077212812a42b807610f85c501ddcee836406f1d3a0fd01ada1610e86a5019c12606440637f484227c54037465801604b402f3ed9019008c0165a6401b00680220208001006c03601b802e01880760b281de130802212a80ce006868100dc06e00b806201d82ca0778122133867e00d806601e809a063809e01a8d11026c06e00b806201d82ca077818501dc076018806e019802e008809a048850602f81de046847e0c58d160b3409b00d80763218066008809a13a902a063943e040809e34481e61bda11a029812a2138a7e2a29405029c02207581960c6409f321802223389c204a81d6065831a0878269026c062085407700d806601d887a3448bca01b802e018866a0778122109802217f8c1e6f7809a03c80c23e1818e4118f2645682461ec856e12986ae164a716175a23612384ea916407701b802e018866a077842600885fe6f7809a01d904603c80c101dd15a2ab838d018c06e00d802e008a5f601d847e01e820e048811a0298426018809e17f40a704684aa1a0809f345838d01dc0660088506083800101bc03601b82ba97d824a008862212f8c1e0e28796019802e6f786860278002198820e2078c3614195e611f852698383d231ca9c642c90be4308d96426915a46e904e47183b604e80c60298e66917406f01d802e026802218884be30780360199bde048806e13a80ae20389c226d8f860308d12525818e198904641485263c9915a4718c32190813a3888c6102bc12a207866101be24204840370088002008876e00b801202b881e11e806600d818d019c06601e8dde01b40af188844212a407b008800101bc44e0a040670088dda000403700d862217885e602f809e019812a076820e26d981e2a3861a1268572073861500dc12a00d81da08389b601b807a459905202b87de0c540af03580161b0406f01b82ba1988686026a5fe2a3849a14981ce18e403714184ba12d80ae14980360ae40af14184b611f812202b81de97f831502fc12214181de12d861902bc12214181de12d82cd00bc02e112407705d878d00bc0760088002376840e10b802e13a902a50d80ae344815e233a34502bc40e10b806b079831900bc07697d82e5008c06a008847a113806a00b8122008801202f828227480fe11080ad03fc4be07e849d02bc0ae08240bf01a802e0488022004850606384ba12d80be03f81de14980371a18036362866100dd38a00d40ff01a802220040bf01a802201dc0120ec8442127406b00b806a0078506232812201d84b6089820207a858501dc06a232802e0488022245820222b406b05a802f140802e084802203a80121cc82ee22b8da622f402f008801203a8cb601a80761668fba11e80524068ec6088876e362802e5098f060ba924d01dc02200480ea32c8cb6555815e11e807608389c226b880206c8f9e3c883220608a0212ca45901dc0121fb8da61db406b063901e03a8022004847a01a8ed23c594260a08d8e00b406b30a80ea00880120638f2a01a802e362876d01ac47a1b587fe12e9426324807604094060fa85968f2402f1498442131402301a80be00b826e03a80221f280df04a805231480cd008c06a03780ea3098232796802e27a81ba079826e02f827a880a5822f4a3fe2b4818e3c9916208b8fc6097927a25686b6083883a284958a008a9f64c084ea03f425f6f892ea0bda296)) (q (ReplayFast.packedGroup 6 0x2fa8fd5065c00a09941930448725062c00a1c241870028699060c00a24d417f00288f105dc00a457416f289828905ac11261c415f00293d5054c00a3424143002945904fc00a51c413b00288a504dc112224412f00292b504ac00a1ac411b0028189044c00a340410f20389d9042c80e1f8410720387d9040c84604a40ff269812903dc7ba04a40f31f08129037c9c204a40db20e8129034c7be04a40bb20f812902ccad204a40af1fe812902ac7f604a40a700485761579e3d027c0165b1409b0059545025c0165b8408b0059321020c2b2284407b28990b901cc6c6006406f0ff828501ac00a2df8d02054406700292e24b485a1018cb963a08aa100ce61e32a400f17785d9001c8162078005002c00e13b8502002806600c86f601889d21638dda01a845d018c00e13b943e14080660fca19e285816a0238dde23a403302e816a0b1400f00c800e11e80620038046588406300c800e00288ad00cc00e0118bd22f294f20038032002806601b8fba3c68f2601c80ea01e83ae02b82060068082525806202280523c18076a5885fa570408b525801a0eb8bca4ba80b22e682eaa5381b2570855602985b20948b360c34083002800e00c84ea01c407b0028032003807201b8fba00684ea01c80ea525868a15080523c180761cf93d2570801617e83820c440779168d2a04d407305a89d61ad406f003800a049890a0eb824d003c00e13a800e12d84b25e9949a9398111003c07200c800a01985061bd80ea00382120fc90fa1638fba01b807619c82ea916407734a8d2603482ea0208051003c0661bd80760069436321a5f614180ea01c803200394062a19b8a0058052a6c81365758d2a68a843a6af406b40a81021bd943e01986a601a843a686831901dc06600681d21b58a5e01e407301982ee5098c9212e987e3b4940601c81d2006407312e850603a987e01994263b48c9250193f6040803220b82ee002990255a812a00680523148a1e10e9a1d00cc0662e4803214180ea01c86f601d808a26d812a006809632494060148c52687843a6ab409700c8506022820e01c86f650f8b92019894a2a58a7e0c68a5e00b858d022c032141807201d86f60028066022a5f61fb408b50f8b9211d893e2508d5a29f940501dd43e0818212121407301180721dd94fe00c8506084801a03a800a06f8b8201d8c7a029809901dc212081894664e894229c8a9a0228b3e561407300c850603a807226d80dd01cc00a1ad403313a807200c84ba12c84b60259b962cf833a5e9403301d8072049816a00c806611e890a5e98bca53c80a9025c4ba12c84b694397a501dc07201d809613a816a00289de1ad409701d8072002809606b89b621c809e05b85bd025c07601c806605a80962f294f22f481265e9890a02ae0ba3c681ed025c07205a847a01dc39a12e84b212d8c0e0434073289886201c89ae01184ba12c84b62528a9629f807630397a501dc9ae2e4806600a930e9d78fb601d901a163407715397a501cc86201184ba12d8941002c072025812a002812225a899a26580665178cee007a1724654073025812a0028072048400b0028502025807603a400b1408096253800a43780464fd80aa1db88e604140ab140894e081a89204f400b002806633e85020a58ed2025812a03a89924f4818d002c0aa0068502025894e003813e9d7886229a8a862a08a7e002893d02acb3e2ca8b361408096253806602a804640a80da9b6813d02acb2a2cd806625380f684d8215025c096011809602a956a02580f2019943e1bd80aa1408106006800e28986ba0c687e60d4858e86c8fba0148f0604d896e2b3400f0038f6d03cc4ea02ac09625380f2141a8b228980aa00689760058f6e05f93c103cc01e21240ab02584eea2c897602a40a78479e59027cbd253c8bca1fc8066868893e5218d6a2ce8c222544097027812202580a6048895e262919660d9499029c3864644097048809600591922678c55027c06614080a603a895a8cf8b3e2ce8b2e1fc8b922538216014865e027852a21140a714080ea25681aa027805101cc9962609191019c06625381262df8b1201c8f32029850203a895a01da3de96086ce21240a7048816a242a5f607c81fe736407301981262df8b1a2c480a605a97a6526828211e928e3ca807214140a7253850203a895a01da3de8cf887208187fd01dc12a294897e46440670498b7e2c480660428076029828211e8dde03c81da03a820e006909e10e8446709807a01490861db9e92314891e128981d03ccdde03c40a70298f3201d806604281262df86ce2428dda64040a7019801a10e8f3201d810a0498b7e2c6890a70c9f0a376a5f676f9f26077881e048812a26da4e20cc957a029927212e949501dc066042812601d8f3259a81c501dc06604287ed019cb7e019816a0498b1203f8f327628dda14189d6242a5f601d40ff2df806605a81262c4828227487ee11e80f351989d612d807712ea6c9019cb7e01994fe53e942e08480f2) (ReplayFast.packedGroup 6 0x5a886a219804a011841a04494763d8817e02b8c2a0e783ea1bf8b7e8c08d760f68e060518fba00b805201680ea00d82c2004829e36980a5004c0ea014802e01280460f68112003803205a80ae381886a219841a51d8f6205f8c2a0e783ea1bf81463ee8b7e8c0803603c80420f98d762c8805a002887a08a827e69085f607280121df404b00284dd00cc00a040402f00281dd003c00a13e805a04a80460038112002802e04d811a666872e00c8392012403300b81363b2812a0118112002803203d804b116947d00dce9e49590e20e1919605e944500bc12a012800a011845a077800e381805a01484de00d80fe406a61e3ee80ea2538b7e044887a0198012683920a03d8a2200b4013005806e1bb807e17d807a362807600484d615783963a39b2a8089d4a075889501ec07a157856207d852501edc6607d9d4d01bc06e0c29d0e07d9c2901bdd0a07d9c25019ce9e499924236e8db631a806670881f674140670028eee30482d2333a1ce4ea404b987812a3c5805a011800e2df89f23cf901a00284de07786ee014812a011804201f803e934841a14ba62900fe30a4c240372df81120438392905402f02a8259009c06a4068599003cb7e044800e00b813e1a880b2009812a00b8df600cc112051800a39686ce1168de900bc00e00b80be1bb80dd00bc12a3c5800e03880fe002802600d88b200b80329879ba2a2e8552a7d8df60ff865a4068e5a20b8fb500dc12a8c481122df803623e802604a800e03880fe037800a0968a96406803ea44808a0e5403f2cf8b222cb83fe196a8aa8f8403704a800e37d80f600f402f056814a0108b362ca823a642935ea7d8065003c12a003823a874866e009400f04b812a2df811200b8b322c98ed23b38ec607186a2016803628e804a05b920a003404b04980ea0148c5227e9e7a15d9f2500dc00a00b8ed204aa1d208d804aa448b262cc812e30a807a00d810e07740372df800a13989b2009402f04d802e22a8036377803100dc12a30aa42900bc14204d812e04a8df62538b7e010802e27a8e4228e832e987864e1678caa17d9352216803500bc14204d812e04a8df62df8112002813a09f864e167862a01b82a2a7d88fa0098b2e2c88862196a8aa00b413b050805a03a813604b812a37d800a987901a014a4d24828c520099152055813a2a7a18e97c82da581415769c865215d9aad050cdde04d412f04a8df62538b7e0108a6a29b812e3c581423968ad6055823a84681ae9d7885a2fd80361bb81ed00dc052381812601080ea4068c523a7925645f80360578d66058a911057c01603a87ea243831234a9385055c12a37d81423968ad6014812e3818126253a1d264286ee07b80ea4068c529dd8e9e3479245050c12a04b8f1629d8a6e29a8df60028bc22f18026454813a08e866e874413b2df800a9d78dde406810e07c89b235d865a3ec412f37d8b7e044800a04f854a04b86ce073845a009412f044800a39685f628681c2073412b044806a1668dde406403f30a8e59003e912874803e202800d01bc15e01b874616741031168045031c52e00840af2c48b3a168409f050802101cc00a01c8055026c8c604c40971a78021022c00a11684ee12e81faa17901a06040670ad8065018c2be1d98256a6b40235538382026806217d8021006c12e006408730a8109019c0ae2a840635538386005954e01896ce019805602180963418051021c20a0268066015954e00580625b38b4e0218126014836639b8e165e891ae90f9e1e0a9824249a80c643c82e2976817206a81a1019d54e3dd808a00580625b3808655381260d997a20a9806602780c68c9948a15f85fa55740c702f82d9019d54e0d997a20a9808600580625b38b4e04b85b60498b7e04481560318e06040871607f80ea014964639ba452019896e8c08171040c112069947604e81ee406408b55383820228099031c11201a877a069408b00580625b385fa0908126553955e9108051018c08604b808a16d954e04980c62de83820d9809a5e88ad66f882a697180522af8e6e0188e068ba926a43c82da098a26a04a809e37ea6ea48a894e05c8166040412b04481568fb88fa0178b3e0669795019c1ea037854605c40632de82a69719be22b589ea28fa9c21ed818e3b1806a380812a04c8062019418f06581a5031d54e02191e20e08366026990e5e8408755383860318206553812603a80860148abe2a4818e406879265b914a38190f201aa536027420b0e0954d081c5a655341a70a9a30e0cc81a61dc41ff1da81fd021c5b602186fe553838202682a60e181ff069833d076c4fa03a40b302c80f628e406302a8061045c1da045410f076810d07ec1da27541cb07681c9048c1da14140df0378121055c15604841f3138812107bc9c604841eb26b8121079c21204841a70698121077c4f6048419b066812106ac1aa04841d71328329074c72a4e4414f0538521028c0a211941cf2df8a0d071cdf23ba41bb04989cd06cc39a46041af))))) (q (q (ReplayFast.packedGroup 5 0x2888fe837a02a15e85ba147401f00686b622b88e27c09fc210885d1000c00e00b802a01f801e0068001022c202245401b003802a006803b00e86ed006c01a076400f003811e00a403b3618039021cd86045408336181f901fcd8604840133618011008c02236180d5007c01e03a407b39d802101dcd86062406f361818501ac60254740671809531017cd8605d40173618015013c602a4c4047361901900ec0562a485fa00e403f82e80c1006c03e235801a0028126a6f890900fc01a00f84ee002804640787a1011c0ea010c00a4f9401b006803e00a84b212da4e6030403f00a81223768dde04987a206e80e6078828250f80ee23493de67a8326030403b1af805900bc6c6015402b01c81dd009c02607784fa00a812603680ba1e980c20e185f60a9866639f82da17e82420248052016808239b82aa00c80f68c281b607e402b1bb81dd009c4fa022804e01d805203a8c5200e839a2b1802a010894e1e988c201781de019806a01180b6009802e00f808501ac0ea014812645a916e45c8fa648f926601a8db68ac805639f90ee0329b1a00589ed019c07601480ea314812625380262b187a6381806e8f58056475a5d1013c05203a812625387a602288c61f480263818066013800e04781dd01ac2ae248802293b89ed013c05203a8c52049a3d64758ac60158a929748f023a68031009c05203a8c520498026015a9be9118a9100ec0522b1802a049894e1e9803a023847a2818ca203a8c5236e924a48f9176472a79e20a403b01d847a07988ca985402b07784fa00a807604588ca11e80fa013802a00e80961bb405f407901a01b8069010c4fa01f805e024807601e88ca11e80fa10083920778026010878d025c19e030408b04581dd01fc0922308a2a041405f017807b07784fa045405f024807601788ca22a81de13e847a0e6810e2e480c206c846e1ce99e9017c09201d81de01e88ca11e839a01784b212d92f6030405f0248076077807a232847a0e6841a35f8bc6325810a27a84fa043a22208ba92e01781b69b8407b04581329858a0613b8fc901dcc26026406f30a808604c8e4a0034067314a5ce1f1404720c8a4a20d4043025805500dc4ee03a40170058ce500cc0165ce402f0059559004cc26054400f003800a13e400f044800e00c816a02b817e00b805201680ea004920a03d8192314899a7c383d615d9e69004c00e00c817e044816a02b8c2a219802e01680ea0e7801226683920a740130038032) (ReplayFast.packedGroup 4 0x80c227b8052003807a93b929a30580360128055000c002001803e01a400700086ee03080060278021001c002003801e030876a0018e7e01280661c08455001c5f61bb4003003801e51180c21bb80c61c180021d9800611586920b5400351180c21bb80c600381260178056002803201a8002009816602f825900cc05251180c21bb80c6003801e17e8e7e049805a074850e1a480321188ad601340070188069000c002021800501ac0060008081008c022001405f0868005005c01600140476e78005010d79e001403b918800500ddb86001402f000a25d007c98e001401b36c8005004c046001400f0009191001c07207640030018002076400700a800e00e4003001800200d800e0068292034801212e806e01090922f7814e3648d9a8454013001801a0a480d21e9800200d802a007808a238805e0338d9a1504007000803600a899a006800606f84b64b19df5001c01a0008006000803600a899a007802e00084ba00d801a17480121cc402f000803600a899a007801a00b806a1fb8013321801101ac00212e84b200d802a266801a2388782a1a402f000801e12c84b600d847e0069f026e39b9277ca0b27db843e10ea6068369d7a42c8c8601d806a)) (q (ReplayFast.packedGroup 1 0x3801e049805200089ee0048e6a03086ee0a980065118016011803a1c892a202f836a4909196010801a059805632882da096802e1664007) (ReplayFast.packedGroup 0 0xa8386))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2192:=zu 41 1 [43,45,33] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3259:=zl 62 1 [63,60,58,54,30] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  intro h16 h32 h78 h84 h88 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u83 := (R u92 (R u88 (R u84 (zu 19 1 [18,23,27] (by decide)) 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 (zu 19 1 [17,23,27] (by decide)) 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 (zu 19 1 [23,27,3] (by decide)) 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 (zu 19 1 [23,27,51] (by decide)) 84) 88) 92)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32332 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u32 (zu 63 0 [59,47,31] (by decide)) 32),(zp false [24,29,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1076,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z1076,Z1076⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u68 68),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 25 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1996,(zp true [35,37,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2780,(R (zp false [5,17,39] [] 0 0 (by decide)) u82 82),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z371 16),(zb 51 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1466,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨Z2175,(zp false [5,29] [46] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2942,(zp false [6,53,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u32 Z1573 32),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3178,(R (zp false [17,33,39] [] 0 0 (by decide)) u82 82),Z3178,Z3178⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 3 0 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1114,(zp true [41,55] [32] 0 1 (by decide)),Z1114,Z1114⟩,⟨(R Z1884 u116 116),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u68 68),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z276,(zb 31 2 (by decide)),Z276,Z276⟩,⟨Z1299,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨Z2046,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2046,Z2046⟩,⟨Z2816,(zp false [5,20,63] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z459,(zb 55 3 (by decide)),Z459,Z459⟩,⟨Z1496,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1496,Z1496⟩,⟨Z2205,(zp false [6,20] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2989,(zp false [9,24,57] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z776,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z776,Z776⟩,⟨Z1598,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1598,Z1598⟩,⟨bk109.2.1.2.1.1,(zp false [29,33] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3202,(R (zp false [18,20,29] [] 0 0 (by decide)) u83 83),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 9 3 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),bk1.1.2.2.2.1.1⟩,⟨Z1159,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z1159,Z1159⟩,⟨Z1955,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u68 68),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z320,(zb 38 1 (by decide)),Z320,Z320⟩,⟨Z1327,(zp true [11,14,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2062,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z2062,Z2062⟩,⟨Z2839,(zp false [5,39,53] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z509,(m.conC 7 (by decide)),Z509,Z509⟩,⟨Z1516,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,63] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zp true [14,55] [16] 1 0 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [30,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3238,(zp false [20,24,30] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 18 5 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),(R Z164 u20 20)⟩,⟨(R u88 Z1183 88),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1980,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1980,Z1980⟩,⟨Z2756,(R (zp false [3,57,63] [] 0 0 (by decide)) u68 68),Z2756,Z2756⟩⟩,⟨⟨Z346,(zb 44 0 (by decide)),Z346,Z346⟩,⟨Z1375,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1375,Z1375⟩,⟨Z2088,(R (zp false [3,33] [40] 1 0 (by decide)) u68 68),Z2088,Z2088⟩,⟨Z2869,(R (zp false [6,18,29] [] 0 0 (by decide)) u83 83),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u32 Z1533 32),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,57] [40] 1 0 (by decide)) u82 82),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [17,24,30] [] 0 0 (by decide)) u82 82),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z954,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z954,Z954⟩,⟨Z1770,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk113.1.1.1.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3266,(zp false [20,33,39] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u112 112) u124 124),(zp false [24,29,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1091,(zp true [37,41] [16] 1 0 (by decide)),Z1091,Z1091⟩,⟨Z1847,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1847,Z1847⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [3,17,24] [] 0 0 (by decide)) u68 68) u82 82),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z257,(zb 26 0 (by decide)),(R (zp false [51,53,57] [] 0 0 (by decide)) u116 116),Z257⟩,⟨Z1266,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1266,Z1266⟩,⟨Z2018,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2018,Z2018⟩,⟨Z2784,(R (zp false [5,17,57] [] 0 0 (by decide)) u82 82),Z2784,Z2784⟩⟩,⟨⟨(R u88 Z395 88),(zb 51 5 (by decide)),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1473,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1473,Z1473⟩,⟨Z2179,(zp false [5,33] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z2956,(R (zp false [9,17,30] [] 0 0 (by decide)) u82 82),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u32 Z1577 32),(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk109.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3184,(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 3 5 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z1119 u24 24),(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1888 u68 68) u116 116),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1888 u68 68) u116 116),(R (R Z1888 u68 68) u116 116)⟩,⟨Z2645,(R (zp false [3,20,63] [] 0 0 (by decide)) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z286,(m.conC 11 (by decide)),Z286,Z286⟩,⟨Z1305,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z2050,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z2050,Z2050⟩,⟨Z2822,(zp false [5,24,63] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z480,(m.conC 2 (by decide)),Z480,Z480⟩,⟨Z1500,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1500,Z1500⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,17] [40] 1 0 (by decide)) u82 82),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2994 u124 124),(R (zp false [9,29,51] [] 0 0 (by decide)) u116 116),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1612,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112) u124 124),Z1612,Z1612⟩,⟨bk45.2.2.1.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u116 116),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3206,(R (zp false [18,29,30] [] 0 0 (by decide)) u83 83),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 13 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),bk65.1.2.2.2.1.1⟩,⟨Z1163,(zp true [7,11,14] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1962,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u68 68),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z328,(zb 38 5 (by decide)),Z328,Z328⟩,⟨(R u92 Z1336 92),(zp true [11,22,26] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2066,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z2066,Z2066⟩,⟨Z2843,(R (zp false [5,51,63] [] 0 0 (by decide)) u116 116),Z2843,Z2843⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u32 Z1520 32),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3054,(R (R (zp false [17,18,53] [] 0 0 (by decide)) u82 82) u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [21,47] [16] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [33,39] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3244,(zp false [20,24,63] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z194,(zb 20 3 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),Z194⟩,⟨Z1190,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1984,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1984,Z1984⟩,⟨Z2760,(zp false [5,6,53] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z351,(zb 47 1 (by decide)),Z351,Z351⟩,⟨(R Z1385 u28 28),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2097 u112 112),(R (zp false [3,39] [46] 0 1 (by decide)) u68 68),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2880,(zp false [6,24,54] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1538,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1538,Z1538⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u83 83),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,24,63] [] 0 0 (by decide)) u82 82),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R Z960 u20 20),(zp true [25,61] [32] 0 1 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1775,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u68 68),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3270,(zp false [20,39,54] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 0 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1100,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z1100,Z1100⟩,⟨Z1856,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1856,Z1856⟩,⟨bk113.1.2.2.2.2.1,(R (R (R (zp false [3,17,51] [] 0 0 (by decide)) u68 68) u82 82) u116 116),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z265,(zb 28 1 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z265⟩,⟨Z1278,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1278,Z1278⟩,⟨Z2026,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Z2026,Z2026⟩,⟨Z2795,(zp false [5,20,24] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(zb 53 5 (by decide)),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1484,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1484,Z1484⟩,⟨Z2197,(zp false [5,53] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z2962,(R (zp false [9,17,63] [] 0 0 (by decide)) u82 82),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1581 32),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨bk109.2.1.1.2.1,(zp false [24,29] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3193,(R (R (zp false [17,51,53] [] 0 0 (by decide)) u82 82) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z35,(zb 5 4 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z35⟩,⟨Z1130,(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),Z1130,Z1130⟩,⟨bk109.1.1.2.1.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2652 u20 20),(R (zp false [3,24,53] [] 0 0 (by decide)) u68 68),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z295 u78 78),(zb 33 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1313,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z1313,Z1313⟩,⟨Z2054,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),Z2054,Z2054⟩,⟨Z2830,(R (zp false [5,29,51] [] 0 0 (by decide)) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z489,(m.conC 8 (by decide)),Z489,Z489⟩,⟨Z1505,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1505,Z1505⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z2998 u124 124),(zp false [9,30,63] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1616,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1616,Z1616⟩,⟨bk45.2.1.2.2.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3210,(R (zp false [18,29,53] [] 0 0 (by decide)) u83 83),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 3 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1167,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1967,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1967,Z1967⟩,⟨Z2734,(R (zp false [3,39,54] [] 0 0 (by decide)) u68 68),Z2734,Z2734⟩⟩,⟨⟨Z333,(zb 41 1 (by decide)),Z333,Z333⟩,⟨(R u92 Z1345 92),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2072,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),Z2072,Z2072⟩,⟨Z2851,(zp false [5,54,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 62 3 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1525,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨(R u107 Z2241 107),(R (zp false [17,33] [40] 1 0 (by decide)) u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u28 28),(R (zp false [17,20,30] [] 0 0 (by decide)) u82 82),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z900,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z900,Z900⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2456,(zp false [39,53] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3258,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 22 0 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u88 Z1230 88),(zp true [7,22,26] [] 0 0 (by decide)),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1988,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1988,Z1988⟩,⟨Z2769,(zp false [5,9,29] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z355 16),(m.conC 10 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1392 92),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,9] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2887 u116 116),(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,47] [32] 0 0 (by decide)) u112 112),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1554,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1554,Z1554⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [18,53] [40] 1 0 (by decide)) u83 83),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u82 82) u116 116),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1056,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z1056,Z1056⟩,⟨Z1781,(zp true [21,22,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u68 68),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u32 Z3274 32),(R (zp false [20,51,57] [] 0 0 (by decide)) u116 116),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 4 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1104,(R (zp true [41,47] [16] 0 0 (by decide)) u112 112),Z1104,Z1104⟩,⟨Z1860,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1860,Z1860⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u68 68) u82 82),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z269,(zb 30 2 (by decide)),Z269,Z269⟩,⟨Z1284,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2038,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2038,Z2038⟩,⟨Z2808,(R (zp false [5,20,51] [] 0 0 (by decide)) u116 116),Z2808,Z2808⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1490,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z1490,Z1490⟩,⟨Z2201,(zp false [5,63] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2970,(zp false [9,24,29] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1585,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk109.1.2.2.1.1,(zp false [24,63] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3198,(R (zp false [17,53,63] [] 0 0 (by decide)) u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 6 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u88 Z1137 88),(R (zp true [47,61] [32] 0 0 (by decide)) u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u68 68),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 35 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,(zp true [11,14,28] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2058,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z2058,Z2058⟩,⟨Z2835,(zp false [5,29,63] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z505,(m.conC 0 (by decide)),Z505,Z505⟩,⟨Z1510,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,51] [40] 1 0 (by decide)) u116 116),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,39,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R Z1620 u96 96),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk45.2.2.1.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3234,(R (zp false [18,39,53] [] 0 0 (by decide)) u83 83),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(zb 18 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1176 88),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1973,(R (zp true [25,59,61] [] 0 0 (by decide)) u124 124),Z1973,Z1973⟩,⟨Z2749,(R (zp false [3,53,54] [] 0 0 (by decide)) u68 68),Z2749,Z2749⟩⟩,⟨⟨Z340,(zb 41 5 (by decide)),Z340,Z340⟩,⟨(R Z1358 u82 82),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2081,(R (zp false [3,20] [40] 1 0 (by decide)) u68 68),Z2081,Z2081⟩,⟨(R Z2864 u24 24),(R (zp false [6,17,39] [] 0 0 (by decide)) u82 82),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1529,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1529,Z1529⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [17,51] [46] 0 1 (by decide)) u82 82) u116 116),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [17,20,54] [] 0 0 (by decide)) u82 82),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,(zp true [14,35,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [51,53] [46] 0 1 (by decide)) u116 116),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3262,(zp false [20,29,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.1,(zb 24 1 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u116 116),bk65.2.2.1.2.1.1⟩,⟨(R u88 Z1237 88),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1992,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1992,Z1992⟩,⟨Z2775,(R (zp false [5,17,24] [] 0 0 (by decide)) u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z362 16),(zb 48 2 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1442 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,14] [16] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3169,(R (zp false [17,29,63] [] 0 0 (by decide)) u82 82),Z3169,Z3169⟩⟩,⟨⟨Z1065,(zp true [35,38] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,25,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u68 68),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u32 Z3279 32),(zp false [20,53,63] [] 0 0 (by decide)),(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u32 (zu 63 0 [55,47,31] (by decide)) 32),(R (zp false [24,29,51] [] 0 0 (by decide)) u116 116),bk1.1.1.1.2.1⟩,⟨Z1083,(zp true [35,61] [32] 0 1 (by decide)),Z1083,Z1083⟩,⟨bk107.1.2.1.1.1,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,9,53] [] 0 0 (by decide)) u68 68),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 25 2 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R (R u88 Z1251 88) u96 96),(zp true [7,37,55] [] 0 0 (by decide)),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2003,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2003,Z2003⟩,⟨Z2781,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u82 82) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u88 Z382 88),(zb 51 2 (by decide)),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1467,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨Z2176,(zp false [5,29] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2946,(R (zp false [9,17,20] [] 0 0 (by decide)) u82 82),Z2946,Z2946⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1574 32),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2312 45),(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3180,(R (zp false [17,33,53] [] 0 0 (by decide)) u82 82),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 3 1 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1115,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z1115,Z1115⟩,⟨(R Z1885 u68 68),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R (R Z2626 u83 83) u116 116),(R (zp false [3,20,39] [] 0 0 (by decide)) u68 68),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩⟩,⟨⟨Z277,(zb 31 3 (by decide)),Z277,Z277⟩,⟨Z1301,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2047,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z2047,Z2047⟩,⟨Z2818,(zp false [5,24,29] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z475,(m.conC 9 (by decide)),Z475,Z475⟩,⟨Z1497,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨Z2206,(zp false [6,30] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2990,(zp false [9,24,63] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1609,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1609,Z1609⟩,⟨(R u109 Z2328 109),(zp false [29,33] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,(R (zp false [18,20,57] [] 0 0 (by decide)) u83 83),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 9 4 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1160,(zp true [55,61] [32] 0 1 (by decide)),Z1160,Z1160⟩,⟨Z1956,(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u68 68),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z321,(zb 38 2 (by decide)),Z321,Z321⟩,⟨(R Z1328 u28 28),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2063,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2063,Z2063⟩,⟨Z2840,(zp false [5,39,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z510 u78 78),(zb 61 2 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1517,Z1517⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,20] [40] 1 0 (by decide)) u82 82),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(zp true [14,61] [16] 1 0 (by decide)),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1629 32),(zp true [14,22,26] [] 0 0 (by decide)),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [30,57] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3239,(zp false [20,24,39] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 20 0 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),(R Z165 u20 20)⟩,⟨(R u88 Z1184 88),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1981,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨Z2757,(R (zp false [5,6,17] [] 0 0 (by decide)) u82 82),Z2757,Z2757⟩⟩,⟨⟨Z347,(zb 44 1 (by decide)),Z347,Z347⟩,⟨(R Z1381 u28 28),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2091,(R (zp false [3,39] [40] 0 0 (by decide)) u68 68),Z2091,Z2091⟩,⟨(R u88 Z2870 88),(zp false [6,20,29] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z565,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z565,Z565⟩,⟨(R u32 Z1534 32),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,63] [40] 1 0 (by decide)) u82 82),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [17,24,39] [] 0 0 (by decide)) u82 82),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R Z957 u20 20),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1771,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.1.1.1.2.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3267,(zp false [20,33,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112),(zp false [24,29,63] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z1093,(zp true [37,41] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1849,(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u68 68) u82 82),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z261,(zb 26 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u116 116),Z261⟩,⟨Z1270,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1270,Z1270⟩,⟨Z2020,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2020,Z2020⟩,⟨Z2785,(R (zp false [5,17,63] [] 0 0 (by decide)) u82 82),Z2785,Z2785⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(zb 53 1 (by decide)),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1474,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1474,Z1474⟩,⟨Z2192,(zp false [5,39] [40] 1 0 (by decide)),Z2192,Z2192⟩,⟨Z2958,(R (zp false [9,17,39] [] 0 0 (by decide)) u82 82),Z2958,Z2958⟩⟩,⟨⟨Z688,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z688,Z688⟩,⟨(R u32 Z1578 32),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.2.1.1.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3185,(R (zp false [17,39,54] [] 0 0 (by decide)) u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 5 0 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u88 Z1123 88),(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R (R Z1889 u68 68) u116 116),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1889 u68 68) u116 116),(R (R Z1889 u68 68) u116 116)⟩,⟨Z2649,(R (zp false [3,24,29] [] 0 0 (by decide)) u68 68),Z2649,Z2649⟩⟩,⟨⟨Z289,(zb 33 0 (by decide)),Z289,Z289⟩,⟨Z1306,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2051,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2051,Z2051⟩,⟨Z2823,(zp false [5,29,30] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z483,(zb 59 0 (by decide)),Z483,Z483⟩,⟨Z1501,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,17] [46] 0 1 (by decide)) u82 82),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z2995 u124 124),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1613,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1613,Z1613⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u116 116),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3207,(R (zp false [18,29,33] [] 0 0 (by decide)) u83 83),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(zb 17 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z1164,(zp true [7,11,25] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1964,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,33,57] [] 0 0 (by decide)) u68 68),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z330,(zb 39 2 (by decide)),Z330,Z330⟩,⟨(R u92 Z1337 92),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2067,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),Z2067,Z2067⟩,⟨Z2845,(zp false [5,53,54] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(m.conC 6 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u32 Z1521 32),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3063,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u82 82) u83 83),Z3063,Z3063⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,26,28] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [33,51] [40] 1 0 (by decide)) u116 116),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3246,(zp false [20,29,30] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zb 20 4 (by decide)),(R (zp false [33,39,51] [] 0 0 (by decide)) u116 116),bk1.2.2.1.2.1.2⟩,⟨Z1194,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1985,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1985,Z1985⟩,⟨Z2762,(zp false [5,6,54] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z352,(zb 47 2 (by decide)),Z352,Z352⟩,⟨(R u92 Z1387 92),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2099 u112 112),(R (R (zp false [3,51] [40] 1 0 (by decide)) u68 68) u116 116),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u88 Z2881 88),(zp false [6,29,30] [] 0 0 (by decide)),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [11,26] [16] 1 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1544,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1544,Z1544⟩,⟨bk107.2.1.2.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u83 83),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z962,(zp true [26,35] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1778,(zp true [14,55,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,5,24] [] 0 0 (by decide)) u68 68),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u32 Z3271 32),(zp false [20,39,57] [] 0 0 (by decide)),(R u32 Z3271 32),(R u32 Z3271 32)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1101,(zp true [37,62] [32] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z1857,(zp true [22,25,41] [] 0 0 (by decide)),Z1857,Z1857⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [3,17,53] [] 0 0 (by decide)) u68 68) u82 82),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z266,(zb 28 2 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z266⟩,⟨Z1279,(zp true [7,55,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2032,(zp true [35,61,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2796,(zp false [5,20,29] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z429,(zb 54 0 (by decide)),Z429,Z429⟩,⟨Z1487,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨Z2198,(zp false [5,53] [46] 0 1 (by decide)),Z2198,Z2198⟩,⟨Z2965,(zp false [9,20,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z761,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z761,Z761⟩,⟨(R u32 Z1582 32),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk109.2.1.1.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3195,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u82 82) u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 5 5 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1131,(R (R (zp true [47,59] [32] 0 0 (by decide)) u112 112) u124 124),Z1131,Z1131⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2681,(R (zp false [3,24,54] [] 0 0 (by decide)) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z296,(zb 33 5 (by decide)),Z296,Z296⟩,⟨Z1314,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2055,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨Z2831,(zp false [5,29,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z499,(zb 59 3 (by decide)),Z499,Z499⟩,⟨Z1506,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨(R u43 Z2225 43),(zp false [9,29] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.1.1,(zp false [9,33,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1617,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨bk45.2.1.2.1.2.2,(zp false [29,57] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3211,(R (zp false [18,29,54] [] 0 0 (by decide)) u83 83),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 17 4 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1168,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1969,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨Z2737,(R (zp false [3,39,57] [] 0 0 (by decide)) u68 68),Z2737,Z2737⟩⟩,⟨⟨Z334,(zb 41 2 (by decide)),Z334,Z334⟩,⟨(R u92 Z1346 92),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2076,(R (zp false [3,5] [40] 1 0 (by decide)) u68 68),Z2076,Z2076⟩,⟨Z2852,(zp false [5,57,63] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 62 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1526,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨Z2242,(R (zp false [17,39] [40] 1 0 (by decide)) u82 82),Z2242,Z2242⟩,⟨(R Z3077 u28 28),(R (zp false [17,20,39] [] 0 0 (by decide)) u82 82),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨Z901,(zp true [22,35] [32] 0 1 (by decide)),Z901,Z901⟩,⟨Z1731,(zp true [14,28,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.1.1.1.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3259,(zp false [20,29,53] [] 0 0 (by decide)),Z3259,Z3259⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zb 22 3 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u116 116),bk65.2.2.1.2.1.2⟩,⟨(R u88 Z1231 88),(zp true [7,22,28] [] 0 0 (by decide)),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1989,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1989,Z1989⟩,⟨Z2771,(zp false [5,9,53] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z357,(zb 47 5 (by decide)),Z357,Z357⟩,⟨(R u92 Z1393 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,17] [40] 1 0 (by decide)) u82 82),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2893,(zp false [6,29,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1563,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1563,Z1563⟩,⟨bk45.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1057,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),Z1057,Z1057⟩,⟨Z1782,(zp true [21,25,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3276,(R (zp false [20,51,63] [] 0 0 (by decide)) u116 116),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 4 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1105,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),Z1105,Z1105⟩,⟨Z1863,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u68 68) u83 83),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z270,(m.conC 5 (by decide)),Z270,Z270⟩,⟨Z1286,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨Z2041,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z2041,Z2041⟩,⟨Z2809,(zp false [5,20,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 54 5 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1493,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨Z2202,(zp false [5,63] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2971,(zp false [9,24,30] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1587,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3199,(R (zp false [17,54,63] [] 0 0 (by decide)) u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 6 4 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1141,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z1141,Z1141⟩,⟨Z1939,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u68 68),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 35 4 (by decide)),Z300,Z300⟩,⟨Z1324,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1324,Z1324⟩,⟨Z2059,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z2059,Z2059⟩,⟨Z2836,(zp false [5,30,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1513,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨bk107.2.1.1.1.1,(zp false [9,53] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [9,51,53] [] 0 0 (by decide)) u116 116),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z792 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1621 u96 96),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk109.2.1.2.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3235,(R (zp false [18,39,54] [] 0 0 (by decide)) u83 83),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z159,(zb 18 2 (by decide)),(zp false [30,33,63] [] 0 0 (by decide)),Z159⟩,⟨(R u88 Z1177 88),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Z1975,Z1975⟩,⟨Z2750,(R (zp false [3,53,57] [] 0 0 (by decide)) u68 68),Z2750,Z2750⟩⟩,⟨⟨Z341,(zb 42 0 (by decide)),Z341,Z341⟩,⟨Z1360,(zp true [11,38,55] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2082,(R (zp false [3,29] [40] 1 0 (by decide)) u68 68),Z2082,Z2082⟩,⟨(R Z2865 u24 24),(R (zp false [6,17,53] [] 0 0 (by decide)) u82 82),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u32 Z1530 32),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,53] [40] 1 0 (by decide)) u82 82),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [17,20,57] [] 0 0 (by decide)) u82 82),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z907 u20 20),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk49.1.1.2.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3263,(zp false [20,30,39] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(zb 24 3 (by decide)),(R (zp false [39,51,54] [] 0 0 (by decide)) u116 116),bk65.2.2.1.2.2.1⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1993,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1993,Z1993⟩,⟨Z2776,(R (zp false [5,17,29] [] 0 0 (by decide)) u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z364 16),(zb 48 4 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,39,51] [] 0 0 (by decide)) u116 116),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1569 u78 78) u96 96),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3171,(R (zp false [17,30,39] [] 0 0 (by decide)) u82 82),Z3171,Z3171⟩⟩,⟨⟨Z1067,(zp true [35,41] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u113 Z2521 113),(R (zp false [3,6,39] [] 0 0 (by decide)) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3280 32),(zp false [20,54,63] [] 0 0 (by decide)),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 1 [62,61,55] (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1089,(zp true [35,62] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨Z1833,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,9,63] [] 0 0 (by decide)) u68 68),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z247,(zb 25 4 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z247⟩,⟨Z1254,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1254,Z1254⟩,⟨Z2006,(zp true [35,38,55] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2782,(R (zp false [5,17,53] [] 0 0 (by decide)) u82 82),Z2782,Z2782⟩⟩,⟨⟨Z383,(zb 51 3 (by decide)),Z383,Z383⟩,⟨Z1468,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨Z2177,(zp false [5,30] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2949,(R (zp false [9,17,24] [] 0 0 (by decide)) u82 82),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1575 32),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3181,(R (zp false [17,33,63] [] 0 0 (by decide)) u82 82),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 3 2 (by decide)),(zp false [24,54,63] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z1116 u24 24),(zp true [41,61] [32] 0 1 (by decide)),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1886 u68 68) u116 116),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R (R Z1886 u68 68) u116 116),(R (R Z1886 u68 68) u116 116)⟩,⟨Z2633,(R (zp false [3,20,53] [] 0 0 (by decide)) u68 68),Z2633,Z2633⟩⟩,⟨⟨Z283,(zb 31 4 (by decide)),Z283,Z283⟩,⟨Z1302,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z2048,(zp true [38,41,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2819,(zp false [5,24,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z476,(zb 55 4 (by decide)),Z476,Z476⟩,⟨Z1498,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1498,Z1498⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,53] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2991,(zp false [9,29,30] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1610,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1610,Z1610⟩,⟨Z2329,(zp false [29,39] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3204,(R (zp false [18,24,29] [] 0 0 (by decide)) u83 83),Z3204,Z3204⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 12 4 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1161,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z1161,Z1161⟩,⟨Z1959,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1959,Z1959⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u68 68),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z322,(zb 38 3 (by decide)),Z322,Z322⟩,⟨(R Z1330 u28 28),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2064,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z2064,Z2064⟩,⟨Z2841,(zp false [5,39,63] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z511 u78 78),(zb 61 4 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [17,20] [46] 0 1 (by decide)) u82 82),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u82 82) u83 83),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp true [14,22,28] [] 0 0 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [30,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3241,(R (zp false [20,24,51] [] 0 0 (by decide)) u116 116),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 20 1 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),(R Z166 u20 20)⟩,⟨Z1188,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1982,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1982,Z1982⟩,⟨Z2758,(zp false [5,6,20] [] 0 0 (by decide)),Z2758,Z2758⟩⟩,⟨⟨Z349,(m.conC 4 (by decide)),Z349,Z349⟩,⟨(R Z1382 u28 28),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2094,(R (zp false [3,39] [40] 1 0 (by decide)) u68 68),Z2094,Z2094⟩,⟨(R u88 Z2875 88),(zp false [6,20,53] [] 0 0 (by decide)),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z567,(zp true [7,55] [16] 1 0 (by decide)),Z567,Z567⟩,⟨(R u32 Z1535 32),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,63] [46] 0 1 (by decide)) u82 82),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [17,24,53] [] 0 0 (by decide)) u82 82),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R Z958 u20 20),(zp true [25,55] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1772,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1772,Z1772⟩,⟨bk113.1.1.1.2.2.2,(zp false [57,63] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u32 Z3268 32),(R (zp false [20,39,51] [] 0 0 (by decide)) u116 116),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96) u112 112) u124 124),(zp false [24,30,33] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z1094,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z1094,Z1094⟩,⟨Z1850,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [3,17,33] [] 0 0 (by decide)) u68 68) u82 82),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z263,(zb 26 2 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u116 116),Z263⟩,⟨Z1275,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1275,Z1275⟩,⟨Z2021,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Z2021,Z2021⟩,⟨Z2786,(R (zp false [5,18,29] [] 0 0 (by decide)) u83 83),Z2786,Z2786⟩⟩,⟨⟨Z406,(zb 53 2 (by decide)),Z406,Z406⟩,⟨Z1475,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1475,Z1475⟩,⟨Z2195,(zp false [5,39] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2959,(R (zp false [9,17,53] [] 0 0 (by decide)) u82 82),Z2959,Z2959⟩⟩,⟨⟨Z696,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z696,Z696⟩,⟨(R u32 Z1579 32),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk109.1.2.2.1.2,(zp false [20,63] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3186,(R (zp false [17,39,57] [] 0 0 (by decide)) u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 5 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u116 116),bk65.1.2.1.1.1⟩,⟨(R u88 Z1124 88),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1890,(zp true [22,41,55] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2650 u20 20),(R (zp false [3,24,39] [] 0 0 (by decide)) u68 68),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z292,(zb 33 1 (by decide)),Z292,Z292⟩,⟨Z1307,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z1307,Z1307⟩,⟨Z2052,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z2052,Z2052⟩,⟨Z2827,(zp false [5,29,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z484,(zb 59 1 (by decide)),Z484,Z484⟩,⟨Z1503,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1503,Z1503⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,18] [40] 1 0 (by decide)) u83 83),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z2996 u124 124),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1614,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1614,Z1614⟩,⟨bk45.2.1.2.2.2.2,(zp false [29,53] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3208,(R (zp false [18,29,39] [] 0 0 (by decide)) u83 83),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),bk1.2.1.2.1.2.2⟩,⟨Z1165,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z1165,Z1165⟩,⟨Z1965,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [3,39,51] [] 0 0 (by decide)) u68 68) u116 116),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z331,(zb 39 4 (by decide)),Z331,Z331⟩,⟨Z1340,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1340,Z1340⟩,⟨Z2068,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z2068,Z2068⟩,⟨Z2846,(zp false [5,53,57] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u32 Z1522 32),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,30] [40] 1 0 (by decide)) u82 82),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3073,(R (zp false [17,20,24] [] 0 0 (by decide)) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3252,(zp false [20,29,33] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.1,(zb 20 5 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.1⟩,⟨(R Z1200 u83 83),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1986,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),Z1986,Z1986⟩,⟨Z2763,(zp false [5,6,63] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z353,(zb 47 3 (by decide)),Z353,Z353⟩,⟨(R u92 Z1389 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2100 u112 112),(R (zp false [3,53] [40] 1 0 (by decide)) u68 68),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u88 Z2882 88),(zp false [6,29,33] [] 0 0 (by decide)),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (zp true [11,47] [16] 0 0 (by decide)) u112 112),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1550,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1550,Z1550⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [18,39] [40] 1 0 (by decide)) u83 83),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u82 82),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1042,(zp true [26,37] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1779,(zp true [21,22,25] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3272,(zp false [20,39,63] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 1 (by decide)),(zp false [24,33,39] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1102,(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),Z1102,Z1102⟩,⟨Z1858,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [3,17,54] [] 0 0 (by decide)) u68 68) u82 82),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z267,(zb 28 5 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z267⟩,⟨Z1281,(zp true [7,55,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2034,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z2034,Z2034⟩,⟨Z2797,(zp false [5,20,30] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 54 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1488,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Z1488,Z1488⟩,⟨Z2199,(zp false [5,54] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z2966,(zp false [9,20,53] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨Z764,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1583,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk109.2.1.1.1.2,(zp false [24,53] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3196,(R (zp false [17,53,54] [] 0 0 (by decide)) u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 6 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u88 Z1135 88),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨bk109.1.1.2.1.2,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,24,57] [] 0 0 (by decide)) u68 68),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z297 u78 78),(zb 35 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2056,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z2056,Z2056⟩,⟨Z2833,(zp false [5,29,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z500,(zb 59 4 (by decide)),Z500,Z500⟩,⟨Z1507,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,39,51] [] 0 0 (by decide)) u116 116),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1618,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124),Z1618,Z1618⟩,⟨bk45.2.1.2.1.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3220,(R (zp false [18,29,63] [] 0 0 (by decide)) u83 83),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 17 5 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z1170 u24 24),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1970,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1970,Z1970⟩,⟨Z2746,(R (zp false [3,39,63] [] 0 0 (by decide)) u68 68),Z2746,Z2746⟩⟩,⟨⟨Z335,(zb 41 3 (by decide)),Z335,Z335⟩,⟨(R u92 Z1349 92),(zp true [11,35,55] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2078,(R (R (zp false [3,17] [40] 1 0 (by decide)) u68 68) u82 82),Z2078,Z2078⟩,⟨Z2854,(R (zp false [6,17,20] [] 0 0 (by decide)) u82 82),Z2854,Z2854⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 62 5 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1527,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1527,Z1527⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,39] [46] 0 1 (by decide)) u82 82),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3078 u28 28),(R (R (zp false [17,20,51] [] 0 0 (by decide)) u82 82) u116 116),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R Z904 u20 20),(zp true [22,37] [32] 0 1 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1742,(zp true [14,35,38] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.1.1.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3260,(zp false [20,29,54] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(zb 22 5 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1990,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1990,Z1990⟩,⟨Z2772,(zp false [5,9,63] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z358 16),(zb 48 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1412 u83 83),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,17] [46] 0 1 (by decide)) u82 82),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk49.2.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk45.2.1.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3153,(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),Z3153,Z3153⟩⟩,⟨⟨Z1063,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),Z1063,Z1063⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u32 Z3277 32),(zp false [20,53,54] [] 0 0 (by decide)),(R u32 Z3277 32),(R u32 Z3277 32)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 5 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1112,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z1112,Z1112⟩,⟨Z1864,(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),Z1864,Z1864⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [3,18,39] [] 0 0 (by decide)) u68 68) u83 83),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z272,(zb 31 0 (by decide)),Z272,Z272⟩,⟨Z1287,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z2043,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2043,Z2043⟩,⟨Z2810,(zp false [5,20,54] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 55 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1494,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨Z2203,(R (zp false [6,17] [40] 1 0 (by decide)) u82 82),Z2203,Z2203⟩,⟨Z2978,(zp false [9,24,39] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1590,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1590,Z1590⟩,⟨bk109.1.2.1.2.1,(zp false [29,30] [40] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3200,(R (zp false [17,57,63] [] 0 0 (by decide)) u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 8 1 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z1146 u82 82),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1943,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u68 68) u116 116),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z310,(zb 37 1 (by decide)),Z310,Z310⟩,⟨Z1325,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1325,Z1325⟩,⟨Z2060,(zp true [41,55,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2837,(zp false [5,33,39] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R Z507 u78 78),(zb 61 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1514,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u116 116),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R Z1622 u96 96),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk109.2.1.2.2.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3236,(R (zp false [18,57,63] [] 0 0 (by decide)) u83 83),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 18 3 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u116 116),(R Z162 u20 20)⟩,⟨(R u88 Z1178 88),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1976,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1976,Z1976⟩,⟨Z2754,(R (zp false [3,53,63] [] 0 0 (by decide)) u68 68),Z2754,Z2754⟩⟩,⟨⟨Z343,(zb 42 2 (by decide)),Z343,Z343⟩,⟨Z1371,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨Z2085,(R (zp false [3,29] [46] 0 1 (by decide)) u68 68),Z2085,Z2085⟩,⟨(R Z2866 u24 24),(R (zp false [6,17,54] [] 0 0 (by decide)) u82 82),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u32 Z1531 32),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,53] [46] 0 1 (by decide)) u82 82),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u82 82),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z908,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),Z908,Z908⟩,⟨Z1768,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3264,(zp false [20,30,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(zb 24 4 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u116 116),bk65.2.2.1.2.2.2⟩,⟨(R u88 (R u84 Z1240 84) 88),(zp true [7,28,62] [] 0 0 (by decide)),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1994,(zp true [35,37,38] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2777,(R (zp false [5,17,30] [] 0 0 (by decide)) u82 82),Z2777,Z2777⟩⟩,⟨⟨Z366,(zb 48 5 (by decide)),Z366,Z366⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2155,(zp false [5,29] [40] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,39,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,14] [32] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3173,(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),Z3173,Z3173⟩⟩,⟨⟨Z1068,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z1068,Z1068⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2522,(R (zp false [3,6,53] [] 0 0 (by decide)) u68 68),Z2522,Z2522⟩,⟨Z3281,(zp false [20,57,63] [] 0 0 (by decide)),Z3281,Z3281⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u124 124),(zp false [24,29,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1090,(zp true [37,38] [32] 0 1 (by decide)),Z1090,Z1090⟩,⟨Z1837,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [3,17,20] [] 0 0 (by decide)) u68 68) u82 82),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z256,(zb 25 5 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z256⟩,⟨Z1255,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1255,Z1255⟩,⟨Z2017,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨Z2783,(R (zp false [5,17,54] [] 0 0 (by decide)) u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z389 88),(zb 51 4 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1472,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1472,Z1472⟩,⟨Z2178,(zp false [5,30] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2950,(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),Z2950,Z2950⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1576 32),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3182,(R (R (zp false [17,39,51] [] 0 0 (by decide)) u82 82) u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 3 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z1117 u24 24),(zp true [41,62] [32] 0 1 (by decide)),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1887 u68 68) u116 116),(zp true [22,38,41] [] 0 0 (by decide)),(R (R Z1887 u68 68) u116 116),(R (R Z1887 u68 68) u116 116)⟩,⟨Z2639,(R (zp false [3,20,57] [] 0 0 (by decide)) u68 68),Z2639,Z2639⟩⟩,⟨⟨Z285,(zb 31 5 (by decide)),Z285,Z285⟩,⟨Z1304,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2049,(zp true [38,41,62] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2821,(zp false [5,24,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z478,(zb 57 3 (by decide)),Z478,Z478⟩,⟨Z1499,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1499,Z1499⟩,⟨bk43.2.1.1.1.1,(zp false [6,63] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2993 u124 124),(zp false [9,29,39] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1611,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1611,Z1611⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3205,(R (zp false [18,24,63] [] 0 0 (by decide)) u83 83),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 13 0 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1162,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1961,(zp true [25,28,61] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u68 68),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z323,(zb 38 4 (by decide)),Z323,Z323⟩,⟨(R u92 Z1334 92),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2065,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z2065,Z2065⟩,⟨Z2842,(R (zp false [5,51,53] [] 0 0 (by decide)) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z512,(zb 61 5 (by decide)),Z512,Z512⟩,⟨Z1519,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1519,Z1519⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [17,24] [40] 1 0 (by decide)) u82 82),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3047 u124 124),(R (R (zp false [17,18,39] [] 0 0 (by decide)) u82 82) u83 83),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [33,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3242,(zp false [20,24,53] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 20 2 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R Z167 u20 20)⟩,⟨Z1189,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z1189,Z1189⟩,⟨Z1983,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1983,Z1983⟩,⟨Z2759,(zp false [5,6,29] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z350,(zb 47 0 (by decide)),Z350,Z350⟩,⟨(R Z1383 u28 28),(zp true [11,55,62] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2096 u112 112),(R (zp false [3,39] [46] 0 0 (by decide)) u68 68),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u88 Z2876 88),(zp false [6,24,29] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1536,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1536,Z1536⟩,⟨bk43.2.2.1.1.1,(R (zp false [18,20] [40] 1 0 (by decide)) u83 83),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [17,24,57] [] 0 0 (by decide)) u82 82),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z959 u20 20),(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1774,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [3,5,17] [] 0 0 (by decide)) u68 68) u82 82),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3269,(zp false [20,39,53] [] 0 0 (by decide)),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u112 112) u124 124),(zp false [24,30,39] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1095,(zp true [37,55] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨Z1853,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),Z1853,Z1853⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [3,17,39] [] 0 0 (by decide)) u68 68) u82 82),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z264,(zb 28 0 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u116 116),Z264⟩,⟨Z1276,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1276,Z1276⟩,⟨Z2022,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z2022,Z2022⟩,⟨Z2787,(R (zp false [5,18,39] [] 0 0 (by decide)) u83 83),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1477,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨Z2196,(R (zp false [5,51] [40] 1 0 (by decide)) u116 116),Z2196,Z2196⟩,⟨Z2961,(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z724,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z724,Z724⟩,⟨(R u32 Z1580 32),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk109.2.1.1.2.2.1,(zp false [20,63] [46] 0 1 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3188,(R (zp false [17,39,63] [] 0 0 (by decide)) u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 5 2 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u88 Z1125 88),(R (R (zp true [47,59] [16] 0 0 (by decide)) u112 112) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨bk45.1.1.2.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2651 u20 20),(R (R (zp false [3,24,51] [] 0 0 (by decide)) u68 68) u116 116),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z294 u78 78),(zb 33 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1312,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2053,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨Z2828,(zp false [5,29,39] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z488,(zb 59 2 (by decide)),Z488,Z488⟩,⟨Z1504,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1504,Z1504⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2997,(zp false [9,29,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1615,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1615,Z1615⟩,⟨bk45.2.1.2.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3209,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u83 83) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 2 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u116 116),bk1.2.1.2.1.1⟩,⟨Z1166,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1166,Z1166⟩,⟨Z1966,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1966,Z1966⟩,⟨Z2731,(R (zp false [3,39,53] [] 0 0 (by decide)) u68 68),Z2731,Z2731⟩⟩,⟨⟨Z332,(zb 41 0 (by decide)),Z332,Z332⟩,⟨Z1343,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1343,Z1343⟩,⟨Z2069,(zp true [55,61,62] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2848,(zp false [5,53,63] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 62 2 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u32 Z1523 32),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,30] [46] 0 1 (by decide)) u82 82),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3074 u28 28),(R (zp false [17,20,29] [] 0 0 (by decide)) u82 82),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u16 Z2455 16),(R (zp false [39,51] [40] 1 0 (by decide)) u116 116),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3255,(zp false [20,29,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zb 21 1 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1987,(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),Z1987,Z1987⟩,⟨Z2768,(zp false [5,9,20] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z354,(zb 47 4 (by decide)),Z354,Z354⟩,⟨(R u92 Z1390 92),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2101 u112 112),(R (zp false [3,53] [46] 0 1 (by decide)) u68 68),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u88 Z2886 88),(zp false [6,29,39] [] 0 0 (by decide)),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z618,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),Z618,Z618⟩,⟨Z1552,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1552,Z1552⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (zp false [18,51] [40] 1 0 (by decide)) u83 83) u116 116),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1044,(zp true [26,41] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1780,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u68 68),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u32 Z3273 32),(R (zp false [20,51,53] [] 0 0 (by decide)) u116 116),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 2 (by decide)),(zp false [24,33,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1103,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z1103,Z1103⟩,⟨Z1859,(zp true [22,26,28] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R (zp false [3,17,57] [] 0 0 (by decide)) u68 68) u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z268,(zb 29 2 (by decide)),Z268,Z268⟩,⟨Z1283,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),Z1283,Z1283⟩,⟨Z2035,(zp true [37,38,55] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2807,(zp false [5,20,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 54 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1489,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨Z2200,(zp false [5,57] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z2968,(zp false [9,20,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z767,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z767,Z767⟩,⟨Z1584,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3197,(R (zp false [17,53,57] [] 0 0 (by decide)) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 6 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),bk1.1.2.1.2.1.1⟩,⟨(R u88 Z1136 88),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,24,63] [] 0 0 (by decide)) u68 68),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 35 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(zp true [11,14,21] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2057,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z2057,Z2057⟩,⟨Z2834,(zp false [5,29,57] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z501,(zb 59 5 (by decide)),Z501,Z501⟩,⟨Z1509,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,39] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1619 u96 96),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk45.2.1.2.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3232,(R (zp false [18,33,39] [] 0 0 (by decide)) u83 83),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 18 0 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R Z1172 u24 24),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,(zp true [25,55,61] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2748,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u68 68) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z336,(zb 41 4 (by decide)),Z336,Z336⟩,⟨Z1352,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1352,Z1352⟩,⟨Z2079,(R (R (zp false [3,17] [46] 0 1 (by decide)) u68 68) u82 82),Z2079,Z2079⟩,⟨Z2857,(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),Z2857,Z2857⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1528,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1528,Z1528⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [17,51] [40] 1 0 (by decide)) u82 82) u116 116),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3105,(R (zp false [17,20,53] [] 0 0 (by decide)) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z905 u20 20),(zp true [22,41] [32] 0 1 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1754,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk49.1.1.2.1.2.1,(zp false [39,63] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3261,(zp false [20,29,57] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.2,(zb 24 0 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1991,(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),Z1991,Z1991⟩,⟨Z2774,(R (zp false [5,17,20] [] 0 0 (by decide)) u82 82),Z2774,Z2774⟩⟩,⟨⟨Z360,(zb 48 1 (by decide)),Z360,Z360⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,29,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z639,(zp true [11,61] [32] 0 1 (by decide)),Z639,Z639⟩,⟨(R Z1567 u96 96),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3158,(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z1064,(zp true [35,37] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u68 68),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3278,(zp false [20,53,57] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 10 (by decide)),(R (zp false [24,51,53] [] 0 0 (by decide)) u116 116),bk65.1.1.2.1.2.2⟩,⟨Z1113,(zp true [41,55] [16] 1 0 (by decide)),Z1113,Z1113⟩,⟨Z1874,(zp true [22,28,55] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,20,24] [] 0 0 (by decide)) u68 68),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z273,(zb 31 1 (by decide)),Z273,Z273⟩,⟨Z1292,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2044,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z2044,Z2044⟩,⟨Z2815,(zp false [5,20,57] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z455,(zb 55 2 (by decide)),Z455,Z455⟩,⟨Z1495,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1495,Z1495⟩,⟨Z2204,(R (zp false [6,17] [46] 0 1 (by decide)) u82 82),Z2204,Z2204⟩,⟨Z2979,(zp false [9,24,53] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1592,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨bk109.1.2.1.1.2,(zp false [29,30] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3201,(R (zp false [18,20,24] [] 0 0 (by decide)) u83 83),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 9 2 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1148,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z1148,Z1148⟩,⟨Z1953,(zp true [25,26,28] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u68 68),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z316,(zb 38 0 (by decide)),Z316,Z316⟩,⟨Z1326,(zp true [11,14,61] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2061,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z2061,Z2061⟩,⟨Z2838,(R (zp false [5,39,51] [] 0 0 (by decide)) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z508 u78 78),(zb 61 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1515,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R Z1623 u96 96),(zp true [14,21,55] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk109.2.1.2.1.2,(zp false [30,53] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3237,(zp false [20,24,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z163,(zb 18 4 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),Z163⟩,⟨(R u88 Z1182 88),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1979,(zp true [26,28,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2755,(R (zp false [3,54,63] [] 0 0 (by decide)) u68 68),Z2755,Z2755⟩⟩,⟨⟨Z344,(zb 42 4 (by decide)),Z344,Z344⟩,⟨Z1374,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1374,Z1374⟩,⟨Z2087,(R (zp false [3,30] [46] 0 1 (by decide)) u68 68),Z2087,Z2087⟩,⟨Z2868,(R (zp false [6,17,63] [] 0 0 (by decide)) u82 82),Z2868,Z2868⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u32 Z1532 32),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [17,54] [40] 1 0 (by decide)) u82 82),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u82 82),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z953,(zp true [25,41] [32] 0 1 (by decide)),Z953,Z953⟩,⟨Z1769,(zp true [14,38,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(zp false [53,63] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3265,(zp false [20,30,63] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.2.2.2.1.1,(zb 25 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R u88 Z1243 88),(zp true [7,35,37] [] 0 0 (by decide)),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1995,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1995,Z1995⟩,⟨Z2778,(R (zp false [5,17,33] [] 0 0 (by decide)) u82 82),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z368 16),(zb 51 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨Z2174,(zp false [5,29] [40] 1 0 (by decide)),Z2174,Z2174⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,39,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1572,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk45.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3176,(R (zp false [17,30,63] [] 0 0 (by decide)) u82 82),Z3176,Z3176⟩⟩,⟨⟨Z1070,(zp true [35,55] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,6,63] [] 0 0 (by decide)) u68 68),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u32 Z3282 32),(zp false [24,29,30] [] 0 0 (by decide)),(R u32 Z3282 32),(R u32 Z3282 32)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
