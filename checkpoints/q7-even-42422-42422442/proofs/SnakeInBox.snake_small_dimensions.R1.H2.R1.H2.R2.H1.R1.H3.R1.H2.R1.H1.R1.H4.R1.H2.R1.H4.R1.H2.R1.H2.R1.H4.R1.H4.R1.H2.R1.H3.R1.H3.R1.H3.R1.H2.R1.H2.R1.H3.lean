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
private def s32332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 7674692309255023198258) (lf 57349)) (node (lf 102815948431499) (lf 109964249989192) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 918828888426643500) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 936830091722391560) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3391797) (lf 9003074071839315427408) (lf 11476885643)) (node (lf 1974417) (lf 918813495263854608) (lf 1974417) (lf 1974417)) (node (lf 1695823) (lf 8855355999663247949896) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 936825693676011532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435957257) (lf 3211625) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 1134993975837704220) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 846753702135431180) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 8781713106670514438158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 94568939094044) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 1144024264971190300) (lf 4228341815) (lf 4228341815)) (node (lf 1007643) (lf 1004417077522071594) (lf 1007643) (lf 1007643)) (node (lf 68726792364093) (lf 936856480001851428) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335431) (lf 3178761) (lf 9003074055346641010738) (lf 1335431)) (node (lf 59926403915789) (lf 1080980471888609364) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211819716) (lf 837765196256067630) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911047) (lf 846770192460890120) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3440961) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213598867) (lf 819738698689249304) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 1144026463994839116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 9445498654650347634700) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 138001528627387) (lf 819750793317302300) (lf 138001528627387) (lf 138001528627387)) (node (lf 9002984002601856041108) (lf 950352989393338382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 9002812830075578630164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 116561319460892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251522628260181950494) (lf 116556286296092) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2056347) (lf 950367286131720252) (lf 2056347) (lf 2056347)) (node (lf 139104664527037) (lf 846770192460890150) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 936852083566051388) (lf 4630683653)) (node (lf 34637770743847) (lf 131954482544752) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 819754094670823476) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1071960072789655560) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 3408207) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 9371657641756916432920) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 1135039055815114848) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372022478413690945710) (lf 8707800028486463782924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150619963546) (lf 954862082686615580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023635) (lf 1153044110086504468) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 9445795896623801139220) (lf 17114783975) (lf 17114783975))) (node (node (lf 794649) (lf 1080953531370700830) (lf 794649) (lf 794649)) (node (lf 516157) (lf 774706005379743774) (lf 516157) (lf 516157)) (node (lf 794719) (lf 1071979319612260414) (lf 794719) (lf 794719)) (node (lf 141304358985975) (lf 7010564482205951082538) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9740205138888510980100) (lf 3326247) (lf 8781587032269226901566) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 954842291477118992) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301381) (lf 954863183003811894) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630956) (lf 1153055653616320520) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113811198828687) (lf 3359067) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258023) (lf 83570937561112) (lf 65424633258023) (lf 65424633258023)) (node (lf 114912724066449) (lf 116011630624776) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 846754799298068494) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 79171280199696) (lf 12282159239) (lf 12282159239)) (node (lf 4094009373) (lf 900822184887795740) (lf 4094009373) (lf 4094009373)) (node (lf 6510288921) (lf 134154579509284) (lf 6510288921) (lf 6510288921)) (node (lf 8255266875) (lf 855781789896425508) (lf 8255266875) (lf 8255266875))) (node (node (lf 56628540203047) (lf 98966986031156) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 954849988864278558) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1153051261945249900) (lf 1892581) (lf 1892581)) (node (lf 70927023841393) (lf 7674728333653995716650) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 90119) (lf 17249059068) (lf 9002857882564526833714) (lf 90119)) (node (lf 8633859947400709554314) (lf 954875282128011340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 94566053838892) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 97859890610184) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674763) (lf 3359031) (lf 1099008059235991656) (lf 42334217674763)) (node (lf 32439284424723) (lf 1080943082923098128) (lf 32439284424723) (lf 32439284424723)) (node (lf 100948774286038799349235726) (lf 1080973869248675912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368015970476) (lf 1098955282677268492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14026940557) (lf 3342697) (lf 14026940557) (lf 14026940557)) (node (lf 67624059232307) (lf 819749693805658140) (lf 67624059232307) (lf 67624059232307)) (node (lf 102762974708232082422267924) (lf 950367282910494732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 64329148440629) (lf 855765297221894164) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 4093878285) (lf 98966985670684) (lf 4093878285) (lf 4093878285)) (node (lf 4228309039) (lf 1080976068271767580) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 1071972721200316458) (lf 1810635) (lf 1810635)) (node (lf 114852675792886373586534460) (lf 1062963868517138468) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597579) (lf 3326217) (lf 7231979464182001549372) (lf 1597579)) (node (lf 11068532865973856059404) (lf 131948912312355) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118761216090310) (lf 927837187193028654) (lf 118761216090310) (lf 118761216090310)) (node (lf 66528037642313) (lf 1153014971685486600) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112709673787525) (lf 3547567) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 927825091356753944) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523156041) (lf 1080977167783559246) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735727) (lf 9445534683447366664204) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 927837185984806940) (lf 103916399583387) (lf 103916399583387)) (node (lf 729111) (lf 116008409137172) (lf 729111) (lf 729111)) (node (lf 1135041812513980596) (lf 846758100785922068) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509813789) (lf 13087014940) (lf 6509813789) (lf 6509813789)) (node (lf 105015911243935) (lf 8053850140) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321741) (lf 116011094048828) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 855787287454646310) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 1062952873401057340) (lf 13221666949)) (node (lf 61027123585067) (lf 5829855753602429288464) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551661581) (lf 927840485727911988) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 936856480001851400) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 3539279) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170901) (lf 6715398552731947221016) (lf 12148170901) (lf 12148170901)) (node (lf 62128917192777) (lf 1144052852273938528) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 1152998479011577868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691192343) (lf 3359103) (lf 3691192343) (lf 3691192343)) (node (lf 4094124085) (lf 1135006070465789980) (lf 4094124085) (lf 4094124085)) (node (lf 1826967) (lf 116011093688356) (lf 1826967) (lf 1826967)) (node (lf 66528440393833) (lf 129749620146212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 352291) (lf 94564442800163) (lf 352291) (lf 352291)) (node (lf 175930450886716) (lf 810734800788160542) (lf 175930450886716) (lf 175930450886716)) (node (lf 1827023) (lf 1004417079266902084) (lf 1827023) (lf 1827023)) (node (lf 141304358953151) (lf 9445534699940041080874) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1138699) (lf 3260715) (lf 9445831948510564352062) (lf 1138699)) (node (lf 131403384971407) (lf 1134986279256293392) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 1144014369366736950) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016824881924623227781164) (lf 8707502790911056789516) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7600842271574581174406) (lf 3408225) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11437512784544503480342) (lf 774706000279355420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 941365585509941392) (lf 122609505796104) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419347153) (lf 8781451897892126474254) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893333) (lf 107212584484888) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 102261024309276) (lf 68723570810909) (lf 68723570810909)) (node (lf 14564368585) (lf 116011093688358) (lf 14564368585) (lf 14564368585)) (node (lf 16980598971) (lf 1153019369732063268) (lf 16980598971) (lf 16980598971))) (node (node (lf 10847144912192639614982) (lf 1135014320561684532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 1144001175227203614) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 765688905285599240) (lf 1876131) (lf 1876131)) (node (lf 70927023808609) (lf 8781587021274110623786) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 8707718984583891894322) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 112163273244748) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 1144008871808794668) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 6979616776) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932933) (lf 3391803) (lf 9445804952201567518828) (lf 42333143932933)) (node (lf 92487031301390908245950482) (lf 1080943083460100112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300559) (lf 1135017065582624840) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 6567806579146423091212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812127763) (lf 3342701) (lf 1812127763) (lf 1812127763)) (node (lf 67623924949035) (lf 927836086473162780) (lf 67623924949035) (lf 67623924949035)) (node (lf 134704738771093) (lf 1062965519932293132) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305913909) (lf 1153002877057531924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4228112399) (lf 102265520603164) (lf 4228112399) (lf 4228112399)) (node (lf 8523341871) (lf 954876376337989660) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 950362887414054962) (lf 1827019) (lf 1827019)) (node (lf 139105067180221) (lf 129749620686884) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1089541) (lf 3293453) (lf 8781505966376422457404) (lf 1089541)) (node (lf 130304812884139) (lf 10939727968) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 1080959575597514798) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 1062947375842476040) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918813498284261508) (lf 3293509) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834773) (lf 83570937004056) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412361) (lf 1135020364117508174) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 846753702739410956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610995) (lf 95665565057052) (lf 138001528610995) (lf 138001528610995)) (node (lf 974871) (lf 950357387842568212) (lf 974871) (lf 974871)) (node (lf 1135041811574325428) (lf 9445588731040941719572) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6509813777) (lf 13087211548) (lf 6509813777) (lf 6509813777)) (node (lf 140200551833775) (lf 1135039055815114780) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369941) (lf 1071979319478042684) (lf 8389369941) (lf 8389369941)) (node (lf 9445872510601273245884) (lf 1062952873400696870) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 8781713131959281877052) (lf 2617368583)) (node (lf 61026049777679) (lf 774698303697944592) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1135006070466150452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1071971067906097160) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3391829) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058197) (lf 837753100017549336) (lf 12685058197) (lf 12685058197)) (node (lf 101553901283135817486237712) (lf 1144052852273938552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 70926084186217) (lf 9445804899425009385484) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 918834384642424860) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076798002143725928598) (lf 116011630624804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872528070710259515480) (lf 855777391849848868) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 29140078338053) (lf 107213927415852) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 837756398552432670) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537232) (lf 1062965524495695952) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099734106334) (lf 846770195413827626) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2885804043) (lf 3359023) (lf 9445669822222513602628) (lf 2885804043)) (node (lf 11745468561) (lf 6715398548333900709904) (lf 11745468561) (lf 11745468561)) (node (lf 130305886822541) (lf 954865382027067450) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 6936642381429482881036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 12819292311) (lf 837756396002066460) (lf 12819292311) (lf 12819292311)) (node (lf 696403) (lf 950340894631034892) (lf 696403) (lf 696403)) (node (lf 1153054011731837136) (lf 846754802251038734) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1946378251) (lf 83569326710808) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021037) (lf 1144016568389681180) (lf 139100906021037) (lf 139100906021037)) (node (lf 761939) (lf 129756532932646) (lf 761939) (lf 761939)) (node (lf 16846315707) (lf 103361072824356) (lf 16846315707) (lf 16846315707))) (node (node (lf 32438747488267) (lf 107214598307894) (lf 32438747488267) (lf 32438747488267)) (node (lf 8412670170696942895236) (lf 9371729710346070769708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 936825693675814920) (lf 1990891) (lf 1990891)) (node (lf 8658083937) (lf 1098971775352242218) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8707800049377184710706) (lf 1335429)) (node (lf 59927477723179) (lf 116554675683363) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754491495030974873608) (lf 819750796135940142) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449944167) (lf 140746078584840) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 3244351) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 711652306021744664) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 954875277631717452) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834702) (lf 765688909446594572) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 94566053412892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704470204565) (lf 1153037512479866892) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 6936777493816350752788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 999886538786652302) (lf 112163272884252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705591) (lf 1135020364117164060) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 1153037515030003762) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 1153051255569743908) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 8707746011679214305340) (lf 1409392645)) (node (lf 15906218125) (lf 138546787385411) (lf 15906218125) (lf 15906218125)) (node (lf 13893197963) (lf 1080959576134516782) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 882808885621522440) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648401540) (lf 3457353) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987412501) (lf 6862900447727854010392) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 1135023662652194900) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017710) (lf 9445579719443640451084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 837768490630152220) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777863) (lf 116008409694228) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 9445669795834234535956) (lf 8523800631) (lf 8523800631))) (node (node (lf 237585) (lf 139651063988252) (lf 237585) (lf 237585)) (node (lf 1144019321196298414) (lf 1144052852273938460) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8389369885) (lf 1153024867290570812) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1062963868517138470) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 108861718642823) (lf 3211559) (lf 7674728344649111994430) (lf 108861718642823)) (node (lf 12819226795) (lf 837748699420655632) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 1135006070466347060) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 1071986461069115400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3539285) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 927825092565123096) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 132505178595529) (lf 116009885581320) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577380161132323242064) (lf 936826793187639310) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10671546515) (lf 79169333723152) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 1080963973643681820) (lf 68723570860061) (lf 68723570860061)) (node (lf 8120901717) (lf 14966128676) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 1071950177184858148) (lf 8523849851) (lf 8523849851))) (node (node (lf 10773348923200854310916) (lf 95668451147822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 8855337962174994251806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 129757338239080) (lf 942187) (lf 942187)) (node (lf 9445881518900173848766) (lf 9445579735936314867754) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13624254603) (lf 3195187) (lf 1062963868517335120) (lf 13624254603)) (node (lf 16174669969) (lf 819734303461523472) (lf 16174669969) (lf 16174669969)) (node (lf 8707800064226900869260) (lf 1144016568389992506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 801717702841630732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957263) (lf 3228003) (lf 5435957263) (lf 5435957263)) (node (lf 12282405017) (lf 954849988058529820) (lf 12282405017) (lf 12282405017)) (node (lf 1990867) (lf 1004396184787566604) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 7674728318260832927758) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579283) (lf 86863767650332) (lf 10671579283) (lf 10671579283)) (node (lf 138551150198964) (lf 109957605818396) (lf 138551150198964) (lf 138551150198964)) (node (lf 1007699) (lf 950363986388828202) (lf 1007699) (lf 1007699)) (node (lf 70926889558125) (lf 1153024867290284068) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 90068884478223274941366282) (lf 927851487487967304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893181639) (lf 9297969755648862617644) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 846754799297871880) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 9445795908718429044778) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 846774593460338738) (lf 90117)) (node (lf 129205167055019) (lf 1135017070347386952) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503777927) (lf 954857685445673004) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 1062930883167813640) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3424565) (lf 9445795929609149972560) (lf 13624500363)) (node (lf 131953073684624) (lf 8855355968876922372112) (lf 131953073684624) (lf 131953073684624)) (node (lf 44535523106831) (lf 927851480844189768) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167116) (lf 76972793561100) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956877) (lf 3228009) (lf 9731956877) (lf 9731956877)) (node (lf 34638710399027) (lf 1144001175226662940) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632900) (lf 1004406080392364044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 765693303332306964) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 107213926793244) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341807) (lf 927853678659469340) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608356753915930) (lf 116009886089258) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658419772) (lf 1062957271447273508) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597575) (lf 3211529) (lf 9445795913116475555890) (lf 1597575)) (node (lf 59927477723149) (lf 116561319755860) (lf 59927477723149) (lf 59927477723149)) (node (lf 972891882211819716) (lf 900815589428756526) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135255904018630) (lf 936842186350477320) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 112709673787531) (lf 3473729) (lf 112709673787531) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 837753097467166744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 954876377143345230) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 6936777489418304241676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648939) (lf 837765192095219740) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002017000365523092) (lf 1004407180038225934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 9445534687845413175316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080612377) (lf 6442737692) (lf 2080612377) (lf 2080612377)) (node (lf 105015911309487) (lf 1135023662652096540) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956932425629850) (lf 1004410481660166204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664395965) (lf 1098971775351734310) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 8707800054874742849596) (lf 4630814725)) (node (lf 25841409253391) (lf 1135039060579942512) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 837768493180338228) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1098981670956531720) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 3440975) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11363464594523139899412) (lf 6862963498122637312024) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 62128917192781) (lf 1144046255204073568) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 8781587004781436207116) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 98962489376796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728663) (lf 116009885581348) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 9445831925420820168724) (lf 17114783927) (lf 17114783927))) (node (node (lf 794641) (lf 1134996726899245086) (lf 794641) (lf 794641)) (node (lf 8657559613) (lf 6715398556030482104350) (lf 8657559613) (lf 8657559613)) (node (lf 778319) (lf 1099000917376532542) (lf 778319) (lf 778319)) (node (lf 141304358985967) (lf 7674647268860702900266) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9740205143286557491204) (lf 3162411) (lf 9002947961154144174142) (lf 9740205143286557491204)) (node (lf 16040452239) (lf 79171279880208) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323589) (lf 1080963973644025910) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 639588115316588556) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 3391835) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579116744491030) (lf 1134990677303361560) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579089) (lf 114354779979784) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194349) (lf 6936741461720796839950) (lf 16175194349) (lf 16175194349))) (node (node (lf 1253401) (lf 107212048171024) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 918836583665713180) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 140751649374244) (lf 8120901705) (lf 8120901705)) (node (lf 17114833147) (lf 936846584397053988) (lf 17114833147) (lf 17114833147))) (node (node (lf 10846928735012479320070) (lf 107214464090164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377215173) (lf 1080950779504492574) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1153055659186454644) (lf 1925349) (lf 1925349)) (node (lf 70927023841377) (lf 9445615764733333897258) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548871) (lf 141304291885296) (lf 9445579740334361378866) (lf 548871)) (node (lf 8633913990596238000266) (lf 954875284275494988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 1135001672419639340) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 103358119837704) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3408183) (lf 1153051255569743976) (lf 24740957921293)) (node (lf 63225610002451) (lf 79172891050000) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644900102929465358) (lf 109959216627784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 1152998479011020812) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114358941237388) (lf 3195245) (lf 114358941237388) (lf 114358941237388)) (node (lf 33539064422427) (lf 837764092583575580) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510599237829) (lf 950373879980359692) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727597867093) (lf 936830091722522644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537050976269) (lf 107214463729692) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 112158239719452) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 1098994318964588586) (lf 2056413) (lf 2056413)) (node (lf 141304224768245) (lf 1071971067906097188) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1335443) (lf 3178765) (lf 7674701321951836094524) (lf 1335443)) (node (lf 12684992683) (lf 131948912312387) (lf 12684992683) (lf 12684992683)) (node (lf 118761216090308) (lf 954858784957300782) (lf 118761216090308) (lf 118761216090308)) (node (lf 108807751488355205487820872) (lf 846774590507466760) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552868493) (lf 3178821) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273685835922) (lf 954846689523630104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 113257751511118) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191861423) (lf 7010609501709550452748) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393259) (lf 954858784151683100) (lf 138001394393259) (lf 138001394393259)) (node (lf 680007) (lf 122605478903828) (lf 680007) (lf 680007)) (node (lf 1135041812513849524) (lf 8707709960891962720276) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 253977) (lf 131952334995484) (lf 253977) (lf 253977)) (node (lf 140200551866543) (lf 138546787385372) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389402717) (lf 122608163815484) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 882808885621522470) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 107762072780933) (lf 3178789) (lf 1071960072790016060) (lf 107762072780933)) (node (lf 61026049810447) (lf 6641512492847125954576) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 954862083492184116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1098986069003108360) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431691) (lf 3244369) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443154611) (lf 783709904489005080) (lf 16443154611) (lf 16443154611)) (node (lf 53331750363153) (lf 1135039055815180400) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084202601) (lf 8781713105571002810380) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3691175955) (lf 3383707) (lf 3691175955) (lf 3691175955)) (node (lf 4094124077) (lf 1144013269854748700) (lf 4094124077) (lf 4094124077)) (node (lf 2023623) (lf 122608163455012) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 140746078601252) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 417827) (lf 94568939520044) (lf 417827) (lf 417827)) (node (lf 565315) (lf 6863008537417445982238) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 116011630919748) (lf 2089183) (lf 2089183)) (node (lf 141304358887615) (lf 7010609518202224869418) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006739467) (lf 3309867) (lf 936856481612562500) (lf 1006739467)) (node (lf 131404458745999) (lf 1143993478645252112) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 900822186498523194) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 8781289767206029213708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842271574514024582) (lf 3440993) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292339) (lf 783713199668314140) (lf 12819292339) (lf 12819292339)) (node (lf 1080978823360118928) (lf 14160822280) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248952557) (lf 7010609502809062080526) (lf 17248952557) (lf 17248952557))) (node (node (lf 14563877013) (lf 819744752580083736) (lf 14563877013) (lf 14563877013)) (node (lf 95509714816837451367415836) (lf 1080966172666970140) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14564368537) (lf 122608163455014) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 855787287454646308) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811120685952352403462) (lf 900819991971561526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 9372026940224896368670) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 801717702841434120) (lf 1925351) (lf 1925351)) (node (lf 8658083961) (lf 9002947950159027896362) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 9002866889763781591090) (lf 1106053)) (node (lf 24741897609229) (lf 1144026468625399884) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 7822230230848925761582) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 129749620129800) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674757) (lf 3440955) (lf 9445831973799331790956) (lf 42334217674757)) (node (lf 92487031319405306755432466) (lf 9298239956233342550032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967695) (lf 9372081006510169096264) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 6936741460621285212172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94902964506261946789871642) (lf 954857684640038940) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134705007206597) (lf 1062972117002059788) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 6936741465019331723284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421577519247) (lf 107214866432028) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 113256140750876) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 1004407182454145074) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 140746079141924) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3326221) (lf 9445588753031174275132) (lf 872488965)) (node (lf 130303739125901) (lf 8053850179) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 95665565466670) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1071954575231434760) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325524299827) (lf 1134990677302804504) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434569) (lf 1144027563506466894) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452463) (lf 8707709956493916209164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 1135002771930857500) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038938879508502) (lf 950362885400789012) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147507) (lf 8707745989688981749780) (lf 8121147507) (lf 8121147507))) (node (node (lf 794655) (lf 138549404860444) (lf 794655) (lf 794655)) (node (lf 140200551833759) (lf 1144046255204073500) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820701) (lf 1099000917242314812) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 1071960072789655590) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 9445795918614033694780) (lf 2617434119)) (node (lf 61027123585039) (lf 783705503086903312) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114897932) (lf 1144013269855109172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 1098992666072973320) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938927759) (lf 3424597) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443220149) (lf 900803494800850968) (lf 16443220149) (lf 16443220149)) (node (lf 114912858317001) (lf 116007872069640) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 9445831921022773657612) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 3506559) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 927841584031383580) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 116012436029476) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259417176) (lf 936842186350477348) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 55528894341157) (lf 900827139535339566) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9371783745845017919518) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1062972121565462608) (lf 843877) (lf 843877)) (node (lf 9445881521099734106302) (lf 8707709972986590625834) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597722763) (lf 3457327) (lf 1153029265337155652) (lf 9597722763)) (node (lf 16174669997) (lf 6862972500923845558288) (lf 16174669997) (lf 16174669997)) (node (lf 130306960629901) (lf 1080966172667281466) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 8707529812508821061644) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898509) (lf 3539297) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577454263) (lf 900806791724777500) (lf 16577454263) (lf 16577454263)) (node (lf 679955) (lf 116007872266252) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 8707709957593427836942) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 107212585041944) (lf 3959660571) (lf 3959660571)) (node (lf 139100905971885) (lf 918844280247222300) (lf 139100905971885) (lf 139100905971885)) (node (lf 761931) (lf 950357389318963242) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 1062952873400696868) (lf 16846250171) (lf 16846250171))) (node (node (lf 58827831894059) (lf 102265520914490) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670172895966150788) (lf 7822230229749414133804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1062926485121237000) (lf 1925315) (lf 1925315)) (node (lf 70926889590881) (lf 1153014971685994538) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9002947954557074407474) (lf 1597573)) (node (lf 59926403964941) (lf 116554675683395) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485861384) (lf 819750797746552878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 103358119854088) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816485367955) (lf 774702701744455704) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532684431) (lf 1080976068271931468) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834670) (lf 8707628891700623392780) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559987) (lf 1135001672419213340) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406084) (lf 1153044109549633548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676543674628493180980) (lf 7010564470111323176980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 999903581552459926) (lf 113260637044764) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705583) (lf 1144027563506122780) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728667) (lf 1153044112099770418) (lf 1728667) (lf 1728667)) (node (lf 141304224653501) (lf 1153052355081388068) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 8781532987974186729532) (lf 2483134469)) (node (lf 130304812884109) (lf 138551552344160) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634004080183119200394) (lf 1135002771931463726) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 936852081955274760) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3490121) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 711652310450946072) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434513) (lf 1144030862041153620) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 8707718963693170966540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010609527555859234970) (lf 900818886352863260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023641) (lf 1062965520469164052) (lf 2023641) (lf 2023641)) (node (lf 7986798647) (lf 1062930883168501780) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509797393) (lf 918841536971112478) (lf 6509797393) (lf 6509797393)) (node (lf 1144019321196298398) (lf 7379472335485979164702) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 1153044112770859068) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 1071971067906097190) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 9445615775728450175038) (lf 40133852274697)) (node (lf 11745452175) (lf 900799095143366672) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871749) (lf 837769592691966006) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1099008059235991560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955787) (lf 3359063) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 8855364980474223640600) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 116011093688328) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577380161132323209296) (lf 1062927584633061390) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12282159251) (lf 107212047613968) (lf 12282159251) (lf 12282159251)) (node (lf 4094074925) (lf 100063611633692) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 129756532932644) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 1098971775351734308) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773348927598900822020) (lf 107214061436974) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 918821191845249054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 1099008065611399276) (lf 876611) (lf 876611)) (node (lf 9408965512754617893054) (lf 7674701312056231444522) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10403045515) (lf 3277107) (lf 1071971067906293840) (lf 10403045515)) (node (lf 1417361) (lf 837748701971038224) (lf 1417361) (lf 1417361)) (node (lf 8707854109071898132620) (lf 1135009369001230394) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 846753699786424332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957193) (lf 3309923) (lf 1140957193) (lf 1140957193)) (node (lf 1499289) (lf 86867861291036) (lf 1499289) (lf 1499289)) (node (lf 1728659) (lf 950357387305697292) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 936826794798612494) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 89620801110044) (lf 10671579275) (lf 10671579275)) (node (lf 138551150198956) (lf 1080973869248479260) (lf 138551150198956) (lf 138551150198956)) (node (lf 679963) (lf 1004407181917274154) (lf 679963) (lf 679963)) (node (lf 70926889558077) (lf 936853181466918948) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 90068884532266470469812234) (lf 954873085252239432) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 819749696624312364) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 936826793187459080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 9445804915917683802154) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155653) (lf 141304359002353) (lf 8707709977384637136946) (lf 155653)) (node (lf 6862972516324592599178) (lf 1144024269602144328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 954857687056285740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 1153002877057400840) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3506485) (lf 9445804936808404729936) (lf 1155085)) (node (lf 1466419) (lf 927820694518611984) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 8855365006862502707272) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 1062926485121433612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114908697059469) (lf 3260777) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638710399019) (lf 783720896249823260) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762089264516544363790356) (lf 950363984375562252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 801722100888141844) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946329101) (lf 95668450738204) (lf 1946329101) (lf 1946329101)) (node (lf 4228341791) (lf 954875276826345500) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 1062965521945559082) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 1153029265336860708) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1204363) (lf 3227913) (lf 9445804920315730313266) (lf 1204363)) (node (lf 11068316684945203691532) (lf 1135023667417153620) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114362699792580) (lf 918829987938271278) (lf 114362699792580) (lf 114362699792580)) (node (lf 66528037642343) (lf 1062942977795899400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552835723) (lf 3506497) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061901273753084066) (lf 900803493189877784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 8707664920497642422284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004465157) (lf 3506545) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399648923) (lf 900815587817930780) (lf 103916399648923) (lf 103916399648923)) (node (lf 729159) (lf 1062972117136277518) (lf 729159) (lf 729159)) (node (lf 139104664330421) (lf 7010609506107596963860) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080612369) (lf 10939531292) (lf 2080612369) (lf 2080612369)) (node (lf 105015911309471) (lf 1144030862041055260) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 950373883201585212) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 846774590507466790) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000375941) (lf 3293467) (lf 8781587031169715273788) (lf 10000375941)) (node (lf 61026049810471) (lf 138551552344184) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 837768494790950964) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 1153024867290284040) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370651179753903570950) (lf 3457359) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11363716799950764785684) (lf 774702705234247704) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750395921) (lf 138546787582048) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 9445669791436188024844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087250813060) (lf 3506557) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 1080962874132037660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827015) (lf 122606955348004) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 103358119854116) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 1135014319085289502) (lf 303139) (lf 303139)) (node (lf 1056831) (lf 6862972508620426952734) (lf 1056831) (lf 1056831)) (node (lf 1040479) (lf 1153044112905076798) (lf 1040479) (lf 1040479)) (node (lf 141304358985919) (lf 801734199140040746) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205143287027277830) (lf 3195179) (lf 9445669818923978719294) (lf 9740205143287027277830)) (node (lf 105015105904783) (lf 1080943082922541072) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 100063611977782) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630434348) (lf 6272532573176966791180) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503578662) (lf 1143997876692320280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132505178546321) (lf 116012436029448) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952559) (lf 8707628892800135020558) (lf 17248952559) (lf 17248952559))) (node (node (lf 13745439023113) (lf 1080953530431176720) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 927843783054671900) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 140752454680612) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 1062947375842476068) (lf 16980599027) (lf 16980599027))) (node (node (lf 10847144912193109418018) (lf 1080971125033140276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111478853765) (lf 86869472444446) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1153055659991761012) (lf 1990885) (lf 1990885)) (node (lf 8658083965) (lf 936842187961401386) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 548875) (lf 17249059056) (lf 7231979458684443410482) (lf 548875)) (node (lf 8633913991695749628042) (lf 112163273048140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120437257) (lf 1144008871808598060) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 107756703219720) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3424567) (lf 1153052355081388136) (lf 42334217707533)) (node (lf 92484965266054652776169490) (lf 1134986279256850448) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 1135017065582428232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007367613317292) (lf 846753699786440716) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 67624059232299) (lf 900814488306286620) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704738771141) (lf 1004417075508805644) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 1062930883167944724) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663780156267462668) (lf 100066497314844) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 1135019264605519900) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 1153037514493132842) (lf 1810587) (lf 1810587)) (node (lf 141304224768237) (lf 1098992666072973348) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3195149) (lf 855787290273235004) (lf 1597587)) (node (lf 11611234445) (lf 131954482479200) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 936846584397053960) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112711552835717) (lf 3195205) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 83569326391320) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1135020364117311566) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485263) (lf 7231970430594467725324) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911276715) (lf 95663954444316) (lf 105015911276715) (lf 105015911276715)) (node (lf 974919) (lf 116008409153556) (lf 974919) (lf 974919)) (node (lf 1103514964915290292) (lf 9002857866071852417044) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6509813785) (lf 131954482479132) (lf 6509813785) (lf 6509813785)) (node (lf 140200551866527) (lf 139646433230876) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 1062965523153518652) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 936852081955274790) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1098981670956892220) (lf 1006706695)) (node (lf 34637770711055) (lf 684626314640162832) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344237589254090412032012) (lf 1080962874132398132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 114356189265928) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 3293521) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460787) (lf 810731502253277208) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843385361) (lf 1144046255204139120) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 9003074034455920082956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 3408255) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 837769590141796380) (lf 4094124061) (lf 4094124061)) (node (lf 1630359) (lf 116011227922468) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950943320) (lf 801734195516096548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1400995) (lf 94564442988588) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 819742000042917918) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 1062965523690389572) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 7231970447087142141994) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1812045835) (lf 3326251) (lf 8707800059272789360708) (lf 1812045835)) (node (lf 1071961176664260750) (lf 711647912404434960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629957) (lf 918836585008037946) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 9445372553860781031436) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 12282388631) (lf 810734797835190300) (lf 12282388631) (lf 12282388631)) (node (lf 1080978823360086160) (lf 129756532932616) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175177937) (lf 7231970431693979353102) (lf 16175177937) (lf 16175177937))) (node (node (lf 118757524684948) (lf 83569326448664) (lf 118757524684948) (lf 118757524684948)) (node (lf 103916399665325) (lf 102262634922012) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564270233) (lf 116012436029478) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 882808885621522468) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400875) (lf 918841538581725238) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 6641611587432091074604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 846753699786227720) (lf 1990887) (lf 1990887)) (node (lf 70927023743073) (lf 9445669807928862441514) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7674728338052042227762) (lf 1138821)) (node (lf 59926403964965) (lf 113260637192270) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 810743596881182766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 130849265975304) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3522875) (lf 9445831974898843418734) (lf 42334217805837)) (node (lf 102816619602099) (lf 9372026932528314974224) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 927853679867445324) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856700463) (lf 7010528436916257636364) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 94564442800156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510330671253) (lf 1071972719187050508) (lf 121510330671253) (lf 121510330671253)) (node (lf 64328208916533) (lf 8707628896098669903892) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 105014032031887) (lf 109962102112284) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148527) (lf 1080977167783411740) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 1062965522482430002) (lf 1826971) (lf 1826971)) (node (lf 141304224719069) (lf 1071986461069115428) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 7674728343549600366652) (lf 2483101701)) (node (lf 12684992653) (lf 13087211616) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 1135002771931267118) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1098976173398310920) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401546) (lf 3375433) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 1143997876691763224) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 1080980466318442580) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773255855) (lf 8781496932788888633356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 1144009971319816220) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777875) (lf 1004407180440879124) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 936830093333495828) (lf 8523817079) (lf 8523817079))) (node (node (lf 237593) (lf 138551552344092) (lf 237593) (lf 237593)) (node (lf 140200551768223) (lf 138546787581980) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369933) (lf 1153024867290472508) (lf 8389369933) (lf 8389369933)) (node (lf 70927023726655) (lf 1153024867290284070) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 9445804925813288452156) (lf 10134610055)) (node (lf 11142328850567594852390) (lf 810727101253779472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724082885) (lf 1080962874669400116) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722662989) (lf 1153035862406725640) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113810124972175) (lf 3473749) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154581) (lf 8855337958876459368472) (lf 16443154581) (lf 16443154581)) (node (lf 132505178595533) (lf 14160265224) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084186193) (lf 765690004797423630) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 954863182198259740) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288981) (lf 122609505796132) (lf 6510288981) (lf 6510288981)) (node (lf 13872528070710125199448) (lf 93465468026916) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10773132750418740527108) (lf 918841538044854318) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 7600959365160463040542) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1071972723750453328) (lf 876645) (lf 876645)) (node (lf 9445881521099733975230) (lf 8781496949281563050026) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10403029131) (lf 3522863) (lf 9003074065242245660740) (lf 10403029131)) (node (lf 1433745) (lf 783705506442493968) (lf 1433745) (lf 1433745)) (node (lf 8707854109071898132676) (lf 102262635233338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 9445399575458545303564) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973577) (lf 3162467) (lf 1140973577) (lf 1140973577)) (node (lf 1107989974220161174) (lf 918821190502694940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1745107) (lf 122604942032908) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 8781496933888400261134) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 1080971123154092056) (lf 3959676955) (lf 3959676955)) (node (lf 103916332548268) (lf 927851479636181020) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007709) (lf 950362886877184042) (lf 1007709) (lf 1007709)) (node (lf 9372081034555501134010) (lf 1071960072789655588) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 90067113590792198824411146) (lf 107214866743354) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302198343) (lf 810742497369554988) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 1098955282677071880) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 8781713122063677227050) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 9445669812326908952626) (lf 1138823)) (node (lf 33538124849165) (lf 116561319559252) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 837765194645454894) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 114354578309128) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136196747268) (lf 3375425) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133603213615283) (lf 783709901133414424) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297862) (lf 112158239883340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 8781415867995595816972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 3375473) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 1144008871808172060) (lf 105016045559979) (lf 105016045559979)) (node (lf 8117540287063797563540) (lf 116008006483982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 7674647256766074994708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459918) (lf 113262784528412) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672815) (lf 116554675683356) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 855787288863948860) (lf 2056395) (lf 2056395)) (node (lf 141304224522429) (lf 1153055653616320548) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3391763) (lf 9002893916859104002108) (lf 4630618117)) (node (lf 1062952877763674252) (lf 139648916504672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 1144009971320422446) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 103361072824328) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 3391821) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 711652312061558808) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395977) (lf 9372026969911710318676) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762365821102) (lf 7674728317161321299980) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954846693886673028) (lf 3375485) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 918833285130780700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777815) (lf 1062972117538930708) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 1153002877058088980) (lf 17114783987) (lf 17114783987))) (node (node (lf 794653) (lf 89620801650718) (lf 794653) (lf 794653)) (node (lf 1144019321196232862) (lf 774706003769131038) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16980353237) (lf 1004417078864248894) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 1153055653616320550) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9739988966106397196292) (lf 3260711) (lf 936853183077679166) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 918813493921284112) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 837769594302578742) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1153051255569743880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 3424599) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638307680295) (lf 954846690329395224) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595473) (lf 122608163454984) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161132188991568) (lf 1071934784022020110) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10671546503) (lf 79171279937552) (lf 10671546503) (lf 10671546503)) (node (lf 4094074909) (lf 1135007169977434140) (lf 4094074909) (lf 4094074909)) (node (lf 6510288969) (lf 129757338239012) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 1153014971685486628) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044026257412) (lf 95668451344430) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 927828391100006430) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 1099008066416705644) (lf 942147) (lf 942147)) (node (lf 2105473) (lf 8707718980185845383210) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11476787339) (lf 3309875) (lf 1153035862406922320) (lf 11476787339)) (node (lf 1974445) (lf 9371783738148436525072) (lf 1974445) (lf 1974445)) (node (lf 8707854107422429315212) (lf 7600977402648716738632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 855760899175383052) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 3342691) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482905) (lf 1080950779503951900) (lf 1482905) (lf 1482905)) (node (lf 1744981) (lf 846753701330124812) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 8707800029585975410702) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550660251) (lf 86865915133980) (lf 12550660251) (lf 12550660251)) (node (lf 138551150149804) (lf 109959216431132) (lf 138551150149804) (lf 138551150149804)) (node (lf 1007691) (lf 950367284923760682) (lf 1007691) (lf 1007691)) (node (lf 70926889492541) (lf 1062953972912341028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 90068884532267569981440010) (lf 109964249792584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512007) (lf 837764095133827116) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 1062927584632881160) (lf 1876069) (lf 1876069)) (node (lf 70926621089889) (lf 9445831937515448074282) (lf 70926621089889) (lf 70926621089889)))))) (node (node (node (node (node (lf 548869) (lf 141304291885296) (lf 8781496953679609561138) (lf 548869)) (node (lf 8633913991695816810658) (lf 927853686511222860) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1646665) (lf 1080958476085887020) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 93461307228168) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 3522869) (lf 9445831958406169002064) (lf 42333143932939)) (node (lf 32439284441139) (lf 954842292282884112) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 954873078608461896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 1071933684510392332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 3309929) (lf 14026940559) (lf 14026940559)) (node (lf 33539064487963) (lf 810742494416699420) (lf 33539064487963) (lf 33539064487963)) (node (lf 102762974726248130400632852) (lf 1004407179904008204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159669) (lf 846758097832935444) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 4093878293) (lf 107214061027356) (lf 4093878293) (lf 4093878293)) (node (lf 8523341883) (lf 112156629106716) (lf 8523341883) (lf 8523341883)) (node (lf 1810643) (lf 1062972119015325738) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 114356189265956) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3293449) (lf 9445831941913494585394) (lf 1335435)) (node (lf 11068532865973856059428) (lf 1144030866671910996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118760746303684) (lf 7822347324439237607470) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642341) (lf 1098971775351734280) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 918817891967795224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 9371900865823608832078) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 8781451896792614846476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 3277173) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 918829986595848220) (lf 138001394393267) (lf 138001394393267)) (node (lf 974937) (lf 1153044109683851278) (lf 974937) (lf 974937)) (node (lf 1135041812513980628) (lf 7674692292762348781588) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 253981) (lf 6442999836) (lf 253981) (lf 253981)) (node (lf 140200551866551) (lf 131948912312348) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 1004417078730031164) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 1153019369732063270) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 9445669817824467091516) (lf 13221601413)) (node (lf 34637770743823) (lf 684626310076760080) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458639373) (lf 9297996781644673400884) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 936853181466918920) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723237347941498886) (lf 3490127) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685058227) (lf 774702706844860440) (lf 12685058227) (lf 12685058227)) (node (lf 62127843418129) (lf 139646433427552) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202605) (lf 1062926485121990668) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 98964099989532) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 116010422517796) (lf 2023647) (lf 2023647)) (node (lf 1144050111280365750) (lf 114354578309156) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 1056829) (lf 783713203023888414) (lf 1056829) (lf 1056829)) (node (lf 778271) (lf 950373883738456132) (lf 778271) (lf 778271)) (node (lf 141304358953199) (lf 8707664936990316838954) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9740205143287027277828) (lf 3244331) (lf 9445795919713545322558) (lf 9740205143287027277828)) (node (lf 131404458746027) (lf 79172890492944) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960662733) (lf 1135007169977778230) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824868412175078228012) (lf 6936615359831718608908) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7600842271574581174410) (lf 3375457) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11437512784544503578646) (lf 9372026936926361485336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360118984) (lf 114355585286152) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194321) (lf 6936777490517815869454) (lf 16175194321) (lf 16175194321))) (node (node (lf 1677893641) (lf 89620398440472) (lf 1677893641) (lf 1677893641)) (node (lf 33538661785629) (lf 954865381221548060) (lf 33538661785629) (lf 33538661785629)) (node (lf 8120901657) (lf 116009885581350) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 1098976173398310948) (lf 16980599019) (lf 16980599019))) (node (node (lf 10847144907794593103878) (lf 107214464286772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1134993975838244894) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 76968229961736) (lf 1876163) (lf 1876163)) (node (lf 70927023808625) (lf 8707800044979138199594) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 548883) (lf 17249042672) (lf 7674701316454277955634) (lf 548883)) (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1135001672419835948) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 114354578292744) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888517) (lf 3359035) (lf 1153055653616320616) (lf 24740957888517)) (node (lf 92487031319406406334308386) (lf 1143993478645809168) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644899552838074382) (lf 1144024264971386952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 936825693676027916) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 34638576115755) (lf 918828887084204060) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311307415701) (lf 116007872823308) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306044981) (lf 1098959680723779604) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1302559) (lf 107214597963804) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1144026463994478620) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 1153044111562899498) (lf 1827027) (lf 1827027)) (node (lf 141304224768189) (lf 1153035862406725668) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 8707718990081450033212) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 8053850147) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 9371900848231422787630) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 97863514603528) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774698310208405636) (lf 3227973) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834789) (lf 1080947480969052184) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523155985) (lf 1144027563506270286) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773485231) (lf 7674692288364302270476) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 3424633) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276699) (lf 1080959575597105180) (lf 105015911276699) (lf 105015911276699)) (node (lf 581655) (lf 950352989795991572) (lf 581655) (lf 581655)) (node (lf 9298262528114529304756) (lf 9445579723841686962196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253969) (lf 10939727900) (lf 253969) (lf 253969)) (node (lf 105015642808479) (lf 131949449314332) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241820749) (lf 1062972120223285308) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 103361072824358) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 1153024867290644540) (lf 2617319431)) (node (lf 61027123585063) (lf 711647907975233552) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827885064449117683724) (lf 98964100350004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 1062963868517138440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 3375445) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 819738701508034584) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192721) (lf 9372081028500401651824) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084202577) (lf 9445795892225754628108) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 3691175943) (lf 3441023) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 900819985864507420) (lf 8389107771) (lf 8389107771)) (node (lf 2023575) (lf 122608297689124) (lf 2023575) (lf 2023575)) (node (lf 13872528070710259515496) (lf 846770192460890148) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1466531) (lf 107213927219244) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371765731446508404766) (lf 1630403) (lf 1630403)) (node (lf 8657838161) (lf 116012436226128) (lf 8657838161) (lf 8657838161)) (node (lf 140204310388927) (lf 7674692304856976687146) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2885787659) (lf 3391789) (lf 9002947964452679057476) (lf 2885787659)) (node (lf 1433773) (lf 774698307187736592) (lf 1433773) (lf 1433773)) (node (lf 121509793800333) (lf 927843784262795322) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 6272559594774731063308) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388723) (lf 819741997224149020) (lf 16577388723) (lf 16577388723)) (node (lf 1080978823225868432) (lf 129757338238984) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17248952529) (lf 7674692289463813898254) (lf 17248952529) (lf 17248952529))) (node (node (lf 1269787) (lf 89620398997528) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 1135009369000722460) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311240331416) (lf 14160822310) (lf 119311240331416) (lf 119311240331416)) (node (lf 17114816699) (lf 936852081955274788) (lf 17114816699) (lf 17114816699))) (node (node (lf 32438747504683) (lf 954870335600754742) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412634141899923931268) (lf 783720899605282860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 882782497342062600) (lf 1892547) (lf 1892547)) (node (lf 8658083953) (lf 1062942977796407338) (lf 8658083953) (lf 8658083953))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8707746006181656166450) (lf 1204357)) (node (lf 33538124898317) (lf 113262784675918) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135164195684672269221896) (lf 6863008546213539004462) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 134156258156740) (lf 134148203511816) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 80999653353768227677749252) (lf 3244349) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617462112403) (lf 1134986279257047056) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 8855365009061525962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 7674611223571009454092) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403094675) (lf 3244399) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1080958476085461020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705007206549) (lf 1098994316951322636) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389300) (lf 9445498659048394145812) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 105014031999119) (lf 109964249595932) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148511) (lf 113257751363612) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 1062972119552196658) (lf 1728715) (lf 1728715)) (node (lf 141304224719037) (lf 1099008059235991588) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 882808888037507132) (lf 4630585349)) (node (lf 15906349229) (lf 138549404860512) (lf 15906349229) (lf 15906349229)) (node (lf 15772278987) (lf 1144009971320225838) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1153019369732063240) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 3424585) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 6346391613663047041048) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192783) (lf 116556286394452) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 9002857861673805905932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 819754091852234780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827033) (lf 950373880517230612) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 9002947938064399990804) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509797401) (lf 139648916504604) (lf 6509797401) (lf 6509797401)) (node (lf 860289795624386718) (lf 139646433427484) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 1153037515701092412) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747998) (lf 936856480001851430) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 9445831947411052724284) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 819734300642738192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323595) (lf 9298239976024551850036) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 140746079141896) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198713999) (lf 3490133) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460757) (lf 918817893310365720) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858316945) (lf 14965571592) (lf 114912858316945) (lf 114912858316945)) (node (lf 70926084153425) (lf 846754799298052110) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12282175639) (lf 89619861569552) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860077) (lf 100062001020956) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973385289) (lf 14160822308) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 1062942977795899428) (lf 2056315) (lf 2056315))) (node (node (lf 10773348927599370608674) (lf 954870335063883822) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 900806793335734302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1153037517043269712) (lf 876647) (lf 876647)) (node (lf 9445881521099197104318) (lf 9002857878166480322602) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11476770955) (lf 3162419) (lf 9445831951809099235396) (lf 11476770955)) (node (lf 1974447) (lf 810727104206766096) (lf 1974447) (lf 1974447)) (node (lf 8117504253868195217548) (lf 1135009369001033786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 765688905285795852) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898505) (lf 3195235) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499317) (lf 927828389891653660) (lf 1499317) (lf 1499317)) (node (lf 1728707) (lf 950352989259120652) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 9445579720543152078862) (lf 16577896691) (lf 16577896691))) (node (node (lf 85231410240267290920763402) (lf 1135014318682636312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1135011022429913260) (lf 954873077803057180) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 761883) (lf 1004406082405629994) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 1098981670956531748) (lf 2072701) (lf 2072701))) (node (node (lf 90068884532267570048622626) (lf 918844288233209928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302181895) (lf 810742498980167724) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 1152998479010824200) (lf 1990851) (lf 1990851)) (node (lf 70926889525345) (lf 9003074050948594499626) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1062947375842918450) (lf 1204359)) (node (lf 59927477723173) (lf 1080980469741125716) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 8855274920576303972398) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 801734195516096520) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136398098436) (lf 3408193) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102816619585683) (lf 810731499300290584) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 1135019264605683788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 9002776796880513089548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 810743593928343580) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002018649834406036) (lf 122605076250638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 8707664924895688933396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552427150) (lf 116559171977244) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216607263) (lf 1080980466318344220) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 1004407183125233724) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 801734195516096550) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 9445615774628938547260) (lf 2483200005)) (node (lf 1433647) (lf 139651063988320) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 6863008549512073887796) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 1062952873400696840) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863536651) (lf 3359055) (lf 43433863536651) (lf 43433863536651)) (node (lf 64325524299797) (lf 9297870665461944008728) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843418185) (lf 131949449314400) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762097385646) (lf 936825695286984716) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087250813074) (lf 3391869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150620029082) (lf 927840484519739420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728711) (lf 1153037513016737812) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 9003074038853966594068) (lf 16577880247) (lf 16577880247))) (node (node (lf 204817) (lf 107212987695134) (lf 204817) (lf 204817)) (node (lf 1144019320927797406) (lf 8855211861385427648542) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16980353229) (lf 1062972120357503038) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 6936777505910978658346) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 8707800055974254477374) (lf 79791760533807327459983364)) (node (lf 12819226767) (lf 927820693310242832) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871693) (lf 9371783759039157452854) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 1153052355081388040) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113810124955783) (lf 3490135) (lf 113810124955783) (lf 113810124955783)) (node (lf 30239992635415) (lf 1080947480969609240) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579145) (lf 122608297689096) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 1152999578522648590) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282224791) (lf 89619862126608) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 1144014369366392860) (lf 8389107765) (lf 8389107765)) (node (lf 8120967257) (lf 130856044576804) (lf 8120967257) (lf 8120967257)) (node (lf 8255332411) (lf 846774590507466788) (lf 8255332411) (lf 8255332411))) (node (node (lf 30239724199943) (lf 954870335466537012) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 8855364983772758523934) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1153051261139943532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023841401) (lf 9445588743135569625130) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13624270987) (lf 3375413) (lf 8781713142954398154832) (lf 13624270987)) (node (lf 16174653585) (lf 7527172381168909221904) (lf 16174653585) (lf 16174653585)) (node (lf 8707854109071898083468) (lf 918844281589432392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 882782497342259212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957261) (lf 3178857) (lf 5435957261) (lf 5435957261)) (node (lf 12215287960) (lf 86869471903772) (lf 12215287960) (lf 12215287960)) (node (lf 64327672045589) (lf 950362884863918092) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 8781587005880947834894) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 107212987154460) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1135017065582231580) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 950373881993625642) (lf 614427) (lf 614427)) (node (lf 68727329366077) (lf 1153025966801928228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102816082665643) (lf 1080973874818842696) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503843527) (lf 900814489917128748) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 1152999578522468360) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 7010609522600271380530) (lf 8658034801) (lf 8658034801)))))))
set_option maxRecDepth 524288 in
private def p32332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a427e85011c920c34711818706150c36116910d21c2178c32583f308de168a185c5011c92383c0e2860d007e07744278929112e243418586131c9a393c3bf90b306d644f436883051ca23954723826122210c2e2808e4909fa00b400b8e0f0c1a0fcc88b843d1c9e1dfc14cc6370ccd002e0058df0801b10f41f9400b859238041638e3b0316014c70781c50596394c30682ad007e077442889191082213c494882f109a24ec480884b127223d40e782f71c9a3874155861b002e00b4086812d09fa1404724800b0bc618cc1f983f1087a101c04e8631001a1c142ef400b8a02392427e861b0316383c0e2860d007e07744278929105e213449d8901109624e442b914f013a10f41f983ed0bc2184c2038e4f0c62191c317877f0e0a3954361800a80a7383c0e282cb1ca6183415682c91c0200fc0ee884f125220bc48682c71c76073c2f285ed0be217dc37986ff0e32393470e874b1caa42648a68e4f00a61ddc3418685087a08bc11c914880a7073c15682c91c020b1c71d82cb1ca617942f685f10bee1bcc37f8e4d1c3a1c643a58e55229a393c70781c50c1a00fc0ee884f1252243484c861b0532214448c8927112e20bc425893910c6215c142871b227e37c40c5836b229e027421e8687045e09bc711830d060a0c2c7238053077209143e58e50a29f383c0e28069001201bc0f38e23047e083289fc501227d453670781c50c1a00fc0ee884f1252243484c861b10a22464493884d127624046728ce90efe1c6c27e85011c9245340058df1008e0fcc21e846f0cce426c31b8e23221b08b4105400b9c1e071401f81dd109e24a4486913d1ca2186c44b882f109624e447a885703160dac886800b0012177c329809ca21b186c70781c50856079c1c0823f221a391a8a6c62f0cd2101c21e83eaa27b1b1489e50999c1e183436186e50dd642628a5c3fd005d1c6637985f10bca383c0e2860d007e07744288919124e213c494882f0e2e1c643bb877b0efe140472a8e4f1c921bac3418685087a11c411791499be2388c0c5914780de02728a2c77b1ca942667288e4f0efe44f2673c6392131338e1638e0f0c1a394c37d8e0f0bfa182472787a10e5118ee28c872c8c1718447078031008600fc01d8e491c0237c41e685190c1513fe0e2860d057a075a029ce0f038a00fc0ea88511232249c3068ce719c645140fc85d70bb218ec0f281e70e2e1c6c029873709fe0b9c2c1888b1282238a8a2ce0f038a00248a1c1e72283186c726513f9c92011c88b513d8c6a198289dc86310ae07dc0fa85d70012079a899ce492263444c1f9481580de383c72381c5102a07e40fa8637060a44c472748159096383c01d81c503aa3874432881510b2212c707803b1c8e44cc72791398c123832899c2ad1c1e07148998e530c2238342e981e505b60b7471681cf0df639fc39482a506e2436a89bc5690aa144ce8998e0ea26b012428c8142a2670af4898c2371c7544be02490c8920724a4481512d8c7a1a12895c18102fe00ba894c1c910ae218c0f3800903f120b649d882ca24f219c40b90dca24b18e4728481190220042891c17f067d44864098010a23f1bec729511d8252446e0b182fe832f065c07151198c96168a3c8c7a50f22426a88bc4fd0a02392488ac3cd0c1711c41f943db8796182c28083daa22711b422d85a290ef24e443b51118f960ee23d8c59d08f51ea63d4858b0f61443e1e683f2a21b1f2c35c510b9232249a40ec81d1221442649c8856a20f43c40fd4817902e216a882c5df103a23f224dc3cf00ae126c3108404a1bf437c71151038c6e07da880c63f0c82168a87fc63d0d7143f60128201055143ee42c90f99276219287bc10f051943d603781fd0c6618e431b8e511c9e1b8c879c7a10d091a361208e23047e093c126868c90871f2c406481b9036210a878c93910c543be42c847f927621e223cc47f0b1211e2876c56d085120c64728830a1d720bc457c929115d43a637d82a8a1cf2434872c929109d438e304803f03b9438632680830415437e1918e3a8d1b37ec728807d0c920822344c6890bc61a3286ec1c900a2090c0f340e98c261e9a073c0e7003a03a286dce0f1c760aec70050d9809e186c0f34e4b8796010c1ed83d71c96102c2808e009c97394c2058e4aa1af020c2d150d5925e24c445050d3926622e649188b8a1a3172485e50cf80ee08b40574d078c921aea682cd051a0e1542866c64b04111dc63b987710bf542be85781a1219705ec017442b8c3607a2212c42b0a721092864c3cd0a3218541f950c78f922032323c6010e9618c2322c6470c8a168a862c8e911a3250446850c3928223a2463c4390949207e40f88c6a18317241fc843109a6127a85fc76903fe0dc41a050bd87f2128a85dc76f0fad42e621884748d7f192410646bd8d7e17ac35e50b78e860ef285ac17306a20c5a19ec64d0b450cee19e85a1067542ce31b8660a163186431c869ca15f05640bc81a0a15b19bc33e85faa15742ac5b4834b162942ae1a6836117f942a6338867f0bf5429e0be819aa14b0e04851c28705cd428614383490589427e36686c920912af655e8be503562b8255ec1c103662af284ec5c10b8632aa84dc07500f2168a84cc1c904920c140fb4e7f82320a9a706c1c503b137be706803b006a37ba706ce7f0066383284bc0450161) (ReplayFast.packedGroup 6 0x18fc37f832706721da419882a71c76388c72382ad05920b2c1088e011ca600fc30681dd1096214c49c88e510c622c46738e510dc61c6c11c8df109fe00340fa471b9c1e394c30686850d12184c21e8e491c9639320c5c12d00160c040e78e0f038a3394674818b087a444c2398e491be2183c02184ff0fa61c6c0c48e3b058e0c8c18d8237054e0df471185ed0be21bf43d2879b0cee168c3ea8927086203b435b809b1ca220ac31c91069827239445847d39c1e084c10e90de8e37383c0e2809d0e3620ba27fc06900de01ac7118dfb045e190c1e1c25b0411062e096800b0602383c0e2818b041e08dc11782391c760d047118df1007601bc1e184ff223a07ec31986391ca2393488d884f1252225c3e988f917e306241b548f9839e383c15682bd223e0a9a3e9c7770d06178430886b91ca61f2c8a244ff9c1e00ec4338929109e23e21e1c22f1c4608e46f8806f1c1e00ec10790da8317002c0e78e0f19ca33a40c58323065a190c71d8e4709fe082403b807d010637c46fd85a3043a0f0c37586e31caa394485d82530f6a2fc21e1ce3b0d121e641e144ff80160c8c71d8643065a04b40e78e0f038a08fc12e825b1c3a39446fd861d00a213fc34385e50bfa184c1538e49055a010c0ed81e70d17442442544ff9c8e1bac1e1c3c31ca9062e096800b039e383c6728e230316005427f8211042638ec6f882c70636011c02282a71c8e392470085e50be21bec006868b0d0e394c3d282c10a0202d42918279182513fe0c580311c46002c1808e0f038a13fc71d83410fa6387447c884b109e24e44948863105e447414180ed2276090c6fd81031be201bc0c48096a23b383c0e2823f04c244940fb48f9a23639323e9ce0f038a1b8c7268e51223618e4425893910c607dc1228e1c89ff04b400581cf058e0c6c1538e470bca17c437e800d0d161a1c3cd86e31caa1f4c72887b504ee2fc20c5ce23025a002c0e78e0f19ca33a40c584ff058e0c6c1538e470bca17c437e800d0d161a1c3d2879b0f221b8c2d18e550fa637c4728807f0f6a084c1368bf089ff062c0348e2300160c040e78e0f038a38ec10884ff0d121b8c7268e510c0a18e430c81fb10ce24a442788f92236001c01f85df1c021bcc1648e7ea237383c382c6051c1913fe0058e231c76062c18087051be2446c0c58e3b00160d0438284fe924f383c0e28283047e39340fa8605102913fe6f88e231c1e38ec108818909fe0a0c12f8dfb01e2294227fcdf10312383c01d806919ca33a4076810b012e01fc41785a312521e7c42784ff1ca51c166728ce921361e641e38e548317388c0c580b71be1062e70789271c7608440058301038a00ec037818b0e0a1a220c5ce0f0076249c71d8211025a002c18081cf19ca33a43bb911b223a1a1c2f885f30c820a9c2d182c9059616f47008e530316061c589511d825a002c18081cf1c1e07142f285fd054e0ab416481dd1c02213c0c38929112e0daa88dc06f1c1e00ec71d821121b70714382c6e31ca21c1431c8bed902a07ea493c12d00160c040e78e0f038a0b1c18d82a71c8e17942f886870d861bac3718e4d1caa394405b87b50c3218e41248df10d36084c48d81f7113621b2096c00b1c1e33946748025002e0474096820f124e38ec19183271c46084c10a8df1107e393a493c20f0016383c6728ce9043a084410f8df11c46393c19c883f816e11ce22f84730b451c1670782a18c0a3932096ce0f0232380401f800b05420a6c08e810d005a005c18081c519ca33a44938e3b21b62fb472781870e0a394c30887290eee1da41b588971252213c41f81dd025a183c27e91328e0b383c01f81c50c1a1c125f6c119124e436c7008e3b00160a6c086911b1c1e071487188511232210401f81870251249e70781191c0200fc005829b0602071467183230636388c723800d06160b0472987191c9e440c40ac8670e3724a442781d88e3308dc186c7a106f90c2e70781c503ba212c49c8863220607dc0fa8e4f0c7201c411b8e511bf6098c5f6418b99ca33a427e85011c92184c898400d84823872005c1cf1c1e0714005830d102a0a9415185e50bee1bcc37d80170232394c700860d007e0b040ee884f10a224a448c890d124e062c71d837506f208ac11b87771c46393c38d863709fa1404333800d1c91062e707800b039e205415286fb1ca60a8c08c8e0105820c340e2860d007e0774428891910820474086871905fe062c0b18df1061604aa40ac30d0016383c0e282eb1c8e387488b8375046a08ac11b8df11c46393c120863700de205487881f8a22f0bac888ce47078238ea886c1192133011409d4719861a002c0e78e0f038a0a9415186fb021a04647298e010c1a00fc160870583ba214448c884122391a3630d8630861b002c0e78e0f041e0a5c711821106190a5e1078297061b0dd471d42979c1e087410f82971be1002e0e78e0f058e38ec005821d0422087c6f88e23052f393c029c0770c864432005ce0f0596394c30682c91c0200fc1638e3b055a073c0e281dd109624e442b886300a6002c14b82ab05b60bac7238e1d061a388c1168077221a0814346864904b639446fd861d0c8f01440f5430d84820c140fb81f50bae00240f542979c1e071430682ad007e077442889191082073c086811d052e0c2c0c3812c861700b400b802519ca)) (q (ReplayFast.packedGroup 6 0x387416e85d70bb618cc11f8e0f038a18e431a8e231c9e073412d822f0c1637ec02881eb10b224ec40981e506020c0c1058e3b00d200440878e0105ae08c20f2c23f1c1e071470e85d7001638b40018e4705ba18e4711825b1bf601440f58859127621e431a8e4f045e176414782ad055e0c3471d41e381e20262003c00722823872003c0031c8e08fc0058e2d1c1e07140f28e4f03ee394400388fd1136218443684ff03c507de0018e47047e002c7168e0f038a09741318e231c3a37ec27f82dd00a2219c40b81ea800f079472780031c8e08fc0058e2d1c1e0714003893b109a219443c84ff1c46096c6fd8e1d00a20b740f5885b1252226448b81f71caa08ec18083031c761e5c115837a8477002c71680031c8e387416e8e0f038a0a34107821f1c761e5c11d90f71c020b5c1be428d801638b40018e471c3a0b7412d8dfb047e383c14682af1c7610ac3d9819107410a360e2828d000a077227fc1c5061e0854881400783ca393c0018e47047e24540038e5503ef1ed4363869a800f393448a81e51c9e08fc70781c50d8a1a6c3d9842b1c7607dc0038043007e177c7248e010de6185416a863a88571e5c40441e583ca3872198c7b50d961a6a11dc2ad06f907960018e47001638b43088e4d0c1607dc71d82370f4208ec711830f047e383c0e282dd03ca215c42c89391276212c43281db21ea07f415a8df100d201c47008dfb008a0a7e08180ae8477000c723823f001638b470781c504b609743218dfb1c3a3944342805105ba1b0c375842b1caa216c3da8929122e1a6a0fbc0031c8e002c7168e0f038a0abc0fb82111c46096c6fd8e1d00a20b74215868b03b507de0058e2d1c1e0abc0018e47060608fc0e281dd109624e442b886303ee078e7118e1d04b60b743238dfa83ab07ac00481fc825b08ec09640039c3a08fc0058e2d1c1e071412c8e23053e393c3048637042a0754198828709fe24a443381f9000600240ec868b03c513fe0e2884f10b6076400081e28663383c10a8609038a440c89d8867127224a4425885b03b200048a1429f866238ec12c8e23047e383c0e2829f0602097c1308dfb1ca201c431c861d224e07f2198c2591c46002c7168e0f055e08440ea429f801638b470784ff03aa0ab415b8e530f420de20eac2591c46383c0ea8331109637ec49c826b053e394227fc2591c46002c7168e0f038a083c12f82611bf6394431c861d21ba215c42c89391276212c47b84ff0ba6394c30686f503b6001c2ef45d38f420dea27fc00b1c5a383c15682b706ee1e84729423184621e841bb41d59c1e07140ea81d70062010c01f803b0c1218347248e011be2393c729847121910fce04085a2817309643218206816b02d400a80b887871ddc1bc4327839e0c9a14fc639053d0dae31c824b00e207e2198c051048607141b581e70ba6175c0eb833106150dae0e2885710b224e449d884b10ca075c2ea830a864f046416790e8861701c412181f8853f091430e9128831701f41e141879c1e08440e28ce703ea394403882631bf500362eb81ea8017002c88b800c8017003470e82eb1c8e002c14f82950602073c70781c519ca33a46718323064e0c947118241030e062c72786372206219c43689291136213c488830b1be208d41b583f3008a0df405b81430b7a426a1f9ce0f038a380401f81d886d708d421e86670eee0df2185ce0f038a391c70e82412206219c494884f007607620c5ce0f038a3394674823703160c2c6f8803b09fe20540fa430b88e604b20c5ce0f1c021c6401f8e5305820c2a0c3c00d05d6391c00583231c460a54707820f042a393c1be879b078a3952096c045016e1e441be400d8016383c0c58e4f001a087c10a90de801b062c7278e0f025a1c6c729860d00160c040e2800d1be200ec0c38e3b0646388c31b806f17d9061e707800d1be200ec0c58e4f025a1c6c729860d00160c040e288f90efe07744278929112e2fc2006c18b1c9e383c096871b1ca618340058301038a003411a822d1c76388c47c877f0c6e0fcc0ee884b109e24e44948863121a225c0fd866706d601a4038843d1bf6040c0588045030e38021f9c18b1c9e00341168e230c6e04b438d8e53046a38ec47c8e0f0c1a002c18081c5000607ec4338929109e075a006c18b1c9e04b438d8e530016073c7078ce519d200340188043007e392470083cd059239fc2f286ff0fa638ec47c877f17f21ebc2df85bd07e51f4e164832506fa050c2de832f8b46426c3e9400d825a1c6c72981cf1c1e3394674832f001a0ab447c82c1054e38ec70086ff008a050c09d837d02d616f42d1909b0a361f4e22e80b6801b383c096871b1ca6183400581c503ba00347118323065a4442006c84f12522434425893910c6062c7278e0f025a1c6c729860d00160c040e28637220607ec11f800d00e2391c6fd831b020638ec141877f0d8642ca197c18b1c9e383c096871b1ca618340058301038a0c9419b832f1c76388c72388f90c6e00340ee81f7066343c4425418b9c1e04b438d8e530c1a002c18081c50662062c0c08325066e05f41978e3b1c46391c47c8211001a1f4c0ee884b1272218c67381f51ca201bc0388df11bf608e40818263015e004c07147d39c1e00c4021803b1c9237c42388239016d1c6e0e782cb0df60a9a198c12d00160c040e78e0f038a) (ReplayFast.packedGroup 6 0x246442045df9272177a408c9391021238649c8912906b24e441a45df91ea177a46fc8fb0bbd237647b85de8b0723842c1484591c6160a299c8dd0a6520f646f853282ef21140bb4113907a044a8c6c61b03d3071c0f44ce38b82338a8c5c32d040e17c410280250551462616586fb02360bb415348998ad216ec44c518782a6066a3dec5c50f79146e2de851aa29b15b48a150bd89b242f2436c76322990f6e0e7886c808301041ed436b83920daa0c5c1cd031543a60e790e8a19b073486650bb8b9642ea463c5c9118d1afe0e686be87d70f341f543f1879a0fc208fc4fb023d08160e682048a4713d4291451d89ea1472290c4f50a4110ee1e8843a87db0f341f643ef879a0fba24fc5c9093d10161e78404841b07341064207839a081a105c1cd041508260e6820889431724250449d8b921272251c5c9094512962e484a48fb7172c3ed47d18b961f423ebc5cb0fad0aa60e782a88557073c15542a7839e0a9a151c1cf05450a960e782a49cff073c73f419f8b9a067a0ccc5cd0331066e2e6819a8fab172c3ea47d98b961f6288dc3a522351c0639e870080a7073402950e1839a43828c2c15102d906862e681a0a3070fe426d8428889710bc2255181886211ea8bfc5d9005d45f6069917b82fa0ea40cec5cd0339394e7298750a2f316ac3ac873522e5146e27a87210a35213e390871d10ad19ae3358e4c8bb3173442743698e2613c42dc83690f0a049c2ec51778192033401751738abe1fcc8b951758e6e1d428b9d0f70f0945c686a83c8a2df132436d516d914e0f228b5c7670eca17ea8b4c58d0b421eba45bc931116d459e339866b0bf5450e0a9816ca17b1aac85e4949834e450a488c911129145963b183b52299458e38f872310ad45863a9892b22bf252c2e289490f7122463ae85c507321ce43dc442b885622428aec75d073238028adc5cb0d4e1f443eb854b0e860edc06b891491df17341fc84db11dd456639b87529be315ac6f841f78b9a0ecc0fb51578b9a1a9c06a87d10a96245285ec5cd21794556054802ea17b038485e450589e2141240cc6dd125e24c448f40118022239440c4df18e4a37c228fc4f50b7a147a118c5cb0461454e2a6816c9247248c49948d791e2235a45fc94b117d0a563b4836f052945462e2873522a120560e68814a2a31a4c36d87bd0fa624728a6c5cb2299453e2788559024e1c442d98506913313d444c429189ea0a4289fc1bd227d453640286a90fad248e36d8921924624828a4c5bf0cee1e9a8a2c5bf0f4d146e1f1851a852f0eb42e58296a28706f45de51418b9a0a5a853c5cd214d44fe0da8ac49be313d42de8df0a27716fc3d64875915221d2899c4d921a144c64a88873924621ca894c6770b7e1eba892c4f51be143de3a8893fa1ee24fa88fc60b113d447686d8750a23717340af817d0341445e2de87aea22310c42d15107826200ba881c6a9101d43de4a0892ca1eb1d6c38690f386a61e122e9c5cd0ba508c61d38230a1df124c07350df8ad6234a86dc8d1125943263888750a1871cd427f50b585ce222e18b888b21472504448488992962222357c6af1c99394e3e9892a9ca30fd446dc94b11b614ca726c73d0e8217ea28fc56b0a3d229e45488a69c972544462c9231189392633b84e308f5391e39285bd0f5538b638687509c3b1cdc8514e01850e42d26fdc5cd075a429a6f8c1370a3d33a62b18ce78c521d4a671c55d099217425fcc0d521812fc627c85a297db426c01749278eca1eaa48ac4dd09452236498888c9223252c488430386062522488c89d079123f63b6876b0bf51c0627c876b0e0123e62e5876f075a1f6a477c0d5093d234e27a85bb0a3d22c627a851e91330f7428d489789ae10c423b487b89ea146a43cc8f111dd21b608c82a290d31a3c36d4865850e402a431c6af0d6617ea42ec75b069e1e1242dc2871ffd0a5614a833e90af1a7c35185fa909f05ec0648198909323bc47888a4902b190c104481391ce1f4e4a589488f231da438cc5bf0cee1eb2150c36505411bce2e28739071a1ee2323c739071a13fa31dc3f90851182e4a0893e8bb3250c2ec85068bb7234c3c289311285176649888d28ba70e940af90a689ff17143ac87e505421ee449f842b928225321e1d0c3127d0e864a08848861f23bc47889348607252c44e42a18fca1d643c2429782a6429a0ecc04303b10a462dd83dd0a390a3603088571272208211dc6490d7108c63b781f78e861f520f2c6010e9618b20eac5f10bea04741544187808a02da006c045213602ba005c1ff06f9001e43b884a800b0ab41e140038006391c11f800b1c5a383c0e280071ca60adc30686f5001a0c0418783031c4638ec0e6825b04ba37ec70e8e5100a20b7430e81eb10ae216449c893b109621e41488005021e077470082d1052d003670e81871c46002c71680071ca61bd470782b70006391c11f81c505ba0a3c43d891910ba21a40068dfb04c6394431c861d03a900360388051001a07f20c3c00b1c5a001c72986f51c1e0adc0018e47047e071412d825d1bf6387472882dd00a2187414790ef03d5001e70781870542001a0c3c0031c8e08fc0058e2d1c1e071431985d71c3a0b740f28e5104ba098c0fb8e231bf6393c187805100e2184437181eb10b224ec43281f5030e083c8798e3a83cb002c71680031c8e))) (q (q (ReplayFast.packedGroup 6 0x4ae6324825d04114ade00c80ae81d316f439080e910f53d0e15b8f42861f0c3c3a952b5982a07bc62152b38c92081a958cb4716da0a1c5ad52af989e31d41438c64a55b192412e82069f8f3f1c956821504263a92956cf65043639e27e3cfc71e9a08847485019a0323f0c10a8f62a55700940a152a9a136465c05752a7808a050a952c019003639322dbc5b7012a0632951c1bb153d4a862de86730e421e9a94fc7d70fb21d0447e529d8b52174294dc5a90986174294cc5a9097a174206dc0df01b600ba94bc04700e602c294ac5ef0be61aea949c5e30d75213e3d6884f0f554a463088728a51f0a9437f86fd0fa94a3639486150a394a2e00980b0a51310e40175287894612842a6859f03410a462b48290a50b190421d52838ad210a28cbc045008e14723dfc69707ea10bc8cb87bea2ef499c8bb484f8ec619ac4275177a2ee4a06933819f033a0574865527f9c9a1f6293ec07301c91abe3ea86af0fad49ee317927991c6215293bc75d22bd49d62ce8474a4e705f40ce52718a7a1534213526f89c21092936c40101a2127a935d267054549a62f8872ca4671cd4919526782f205640cd5265a4020f5a931cbab0fbe2eb2871c17921c51d463a8893f0f1149862df925f8d021eb292ec71124b7453c0938351050e221292cc62f24af01848aec827120d10ae8ae842b1121495624984eaa4a710bc24552498cf21eb28c8c769067d3c6e2ce87d6911705748c84397850e0e5c4459248994f0abc78d4c2f994e1a54617525181a6067a41ec83d0ea539462e18e50a49f19e43d4524d8eb6195c3c35249829a4922925c5f10d0d49261cb8e1ca48f1fcc2d590f691af1cdc46b52458eda1f6a921c507110b22141625241a1ca20ba91fc4e5084943de38690f6a47b17b4396490b8c52242a91bc55f246d48ee024910ea4731ef440985d0a46f15642b38adc97d7169c2834ae795ce06b45f55235850e29e2919c7e92461457e8af85d0a463169c8e2522f8e2216bc8e2522d9bc21dfc6f2522b87aa1412729c7591ca61ee2914c751061f0c3c2e84c698e6a1cdc63452278466205246bc5590e1616c48e2488591ae221287bd0f721e948961fc84d90851488e39187a8a44319dc85c515fa2be239a0a2c5bf0cee11d209fc145002e04fa90fc70b0ea1487634987bca43710c407084a4a433124c27643698eb20da290bc75d07361ee290ac6fb0e59484e03b8208a4231354250520f87a2168a906c6a70939482e218847ca413153c0d051b3873646ca903c8fd0fa10a560be8294a40b1cd43a850f38eb643ca901c76f067d480645988548d631ac435685faa3ff184c1f751fd82f6036c0cc51fb8176066241ec83d126947e630a83ea928f0c5c44ac895128d47de21a847ca3eb1be439451f380e602ba8f8c76f0fb547be1fc849ca3db05540b651eb91ca22dc3a651e984d2341a335c6730cd5479e29d854f02d9479602383eca3c7167c23d51e1808e18541f851df85fa0dd28eec3f51261464e2d38555097a0f548c951db81a200ba8ecc3f10c2611ea06cc0d901ba00ba8ebc76906de1eba85cc4d5217145ce39c9172a3ab231447651d387f213aa8e8c63d0d0d473e1e9870310f547362a584a4a3970ecc0cd51c98cee137c23a91c78b3a1eba8e2d11d0a0d470e02383eea38301cc05951bf8a9e066a8dec59d08f946ee3a183b30fb546e61d691b78ede1f528dad16b0b4546ce34987baa36314c43a851af808a02ba8d6c57d0f6d46ae2fd84370d42127247ac6350bfe18bc33188f5120146a619c85a2a34f05f40d051a5804a04ea8d1c76f0b452046408884aa343191424c843aa33f0fe424f519d886a11da8cdc6110d09466621985a282b705840ad50c5a18a140a8cbce4b090d46564448e1ca327141446888e90ba1207e40f8924a3230564017518f8e6a45ce3ac87b8a2b7167c2525157833205f41dc51518cae1b6289ec61507dd448605d810aa1fb10c424e47318d2a1232395c7310bca1caa871c159023d0c261848582a15f1d8c3eb4ce78ffa339a46fc01111bd25062b488b08e9b25043a6494b8ec61f524a0c52d082924ee35389398ec61f42427c84f0fa124c62178486925f01241f749298862127a1cec693073a1ef248dc4570b4524661fc842082b7056c01749158b5645ca489d15722b5242e3f391509213173485743318c320cc247dc5c91229076630781d8854316e415048f18bfe44f205cc1cd01710c2e0e3830a9153009c87e4293838a438a147c1cb051d07e60e5829283cf071c0f341eb838e07aa0e4c1c903f107d60e481f483f707240fd41fd839207f21ebc3cb07ad0f661e583d88a1313c428441d7838a075a0eec1c503b912262e184888a0f13c4283450389e2140a2e8c5c10ba11ee62e287b88f7717143dd47b78b8a1eda3dfc5c50f7d123e2e1848e891b170c24644878b86121a245c5c30915076e0e281da912b22a444a48879152221a41ec8f1107922ee47888ba904b24a441248dd9276237247bc93b224122b649d88ac909b24ec42648f59276242a299c9310a652396498892e910724c4441484592822112089c941022522f64a088bc91032504440486f928221ba2c1c94b0b05223e4a5888e90e3252c438489b9136246a471c89b121122ce44d88b282ef23940bb48cd91ca233241dc8e51075209e47288269083) (ReplayFast.packedGroup 6 0x25cc0da89a8942706d44b94a05942628141ea8a268873032c21c849e97d315542e84bcf898e454248cc4d912311e2628c83f0862b0eac8db4313862a160418947838f0615d43c448138ba2204c3dd4ae7803a02ba56dc0470c264452560cd810422369a55ec5cf15592ae6324818a956f4cb46818cf5043e344a3bdcde11b76087c6b241f980ee489a0d6c1cf039a0d0a0d1c1c721b1001e18485cb04ea0a0440681a303f20c041b79313000d068e17b85cd0b960efc17e81f9035a16542c98585067e0d0416580770f56489c3bd81a2878b49e43164007800e0b446b2803f1a810eee00c80b683f317342e581f907762adc1e28d9e956f06b498f85cb078a0f1c6e2880d0dd62ae46bd8077156e081255cd31f1b7e086499c4ab784ea0c2243ec07704090eee1dd83c5979e0be42e583c510fa06cc1c98ae490fb172c2e68ab9070e2b021e2c5cb0b9a07040d58bd1070e2fa21ddd31f0b9617341e2887d07760be455b487d878a0b4c16382d1055a353c69a8d931b8600fc087860d03ba2144420931f055a17344a481290382202e0d58bbc878b0b440d6931f0b92152429b83c51a9e34d466f8309020604240b68d231b7a059c4058dbf042a35ec03b92ad040a370413c86c9090a2b6a405c3c5035a337c1688d350612059c0848dbd0a6e15240b685cb0b9a202c6e285cf157a1fac57243c58b9a172c0fcc2f7077506b698f85930b9617342c2933b267a0b4c18481f9035a0f141bd87a71036333c1de481b9b0e353a1e2c1f9267a4cec2e5836f262620246e28d65063a4d020d6d33d10160f146b281ad06de4c4a0d6d33d078a33d41688d2b030a202c6b281f91a9e0c242e585cd077a0eec13c82f9157a1ffc0d643c5a67a202c184931f078a206c3218275040d206e0fc83092676172c2e6934110360ef41dd827905f22af43ff87eb15cd206e2a285470a9214dc68282131af50f1699e880b03f24cec1b783c5063a4c4c9a043c5a62637120fcd33d05a20b4c163933b055a17341e293231aca35046cd8de51a364d040c28039021e1bd411093271bc20c0497d81f91a4e21f40c8881b15f60704094532786fe4c9c99e5323a67a0dfc991836f264f4cac5e74d878a8a151c2a48537264e341267ccd8719f208546894d87842608846c34d4599ea351410d8d5c90171e6c40553419b1e084c68d533f836a06f455d533da67a0c242e585cd05ee09d414083bf101a367c1e28dbaa67b4cec2e583c7267e33d468d821f267a344a99fc5cb265a08746b2933d8dd6203299dd31f26712ade99d8ab703822ef299dc1ab03662b1299cc5cd12924cde57481b316294cd637a81f8800f0ab416882c705a635946a08d9b1bca1bd4087860d03f2001c0ed532da65a088410e8daea667209c02e533180c2209c429532f8bd61a1a996cd4b04463572993c2211b7d333e13c880c957f06ac574480b8b961bac40541a9999e1fc466041a3a64e17340d18be7036e2afa0d1c1a303522b8a992c1ab15f54c4e2e59313264a1fec3f28cc6a60b1eac98287aea657151c2a49329858e0bd2916d22d0efb1df45e3522d834e48b20d6c5cd15fa2abc0d68ba6a64f17345598b01035a2eaa992c5cb262633443f88cc4a647172c404522d83662cb2858c6350cc536ce24290b08efb06f4575477b8ef636cc6dd87791b5d1dee916877d0ef63772990c0ef009a017298dc68b26110c262e6931a860f0c1c184531f8b9a09ec98dcbd326364c760de81b914d94c6e5e985cd18bf2bec0e18a4e97a706bc0d381b314c51c5e30686f50e2d2f3e2e68bcf07260e341c38bca979f172c2e68bd318be0e145e74bd38b9617341c0838b17a54c669208096a62f06440615307809e4c1a147c6f5051d4c560dc81c315f5332640187ef0ff233220f4c04f03d14c4e2e587eb262320043fa8cc8a61f172c406530d8c3218ba985c0ed01614c260288251260d003e0fc800f22094c1e30e81e6a60b19e4406530380a2186c0f3530180fa1afa97fc62f05cb238c43042e385ca14c417150eb807a0f5c8758098a5fb00d470652fb8c8608bc0c552f98c124bcc97bd0e70cc54bd630c860524f64bce01d8e0c992f22cc4144a0b8d2e1eea244c3f509621222504ca0b141200ba642c6fb054d32066428c810962325a63ec4c318f94bc625684b318fd31f625b84c918f9321625584bd19091a9635283ff09394bbe2dd843109aa19d41f38474a31f1f7c8c751b58b7e46d2976c55d09621742975c55d25d316ac2e851b38eba46ca973c5630c5247aa972c95112a6231443c84870a4a1742971c56b026a05b2970c55d0992457a573cae719854b7e4d68629132d4b7649088eca5b716f42df910ea5b3006401385bf016d4b5e30986150f514b5632492129e9b101c1eb4e918b7e19f43d64e799cf23d347df821d1d213d3610882131d4539e67a68f5f042e39e2969d2d31ede084c75752d3842e084474052d19f9e3a5c10e8f52a5774b4495d8e93042a39ea95dc21b25754b467598f7304263f4a74dce9b042e08747ab4e9b9d36084474252cf8206042424f52cd802a009409e52c58abe130c9624ff39fe608447c952cb946a18a44fe52c9a58e4b244ff84c313ed4b2626484bd141d4b1e51689fd0966285a962c7fd24514b0e75c82131fb14b0631e820f257f1b8c34352bd83de3f2a95dc2211e9d)) (q (ReplayFast.packedGroup 6 0x45c20a6cbd306be0534386880f0e56415c13d837c829b2f4c06881a703662e1c9f093df0ad60d7c0d981a70b8e2d5c5d38737071605349f3917119d24f8a9f3c5bb094e135c2708b9327ce2de29f4c5630c520fd4278883ca7cf158c31483f50eaa20f44a185790ae21e129f2d1710e9d4f8e5bc83dd08494f8617d93df835606cc0d38aaca7bb06cc0d38b86a7b716c442e53d9871e0f2286ad0d519d14f5e89585a2a7ab10cc101864ea3eb1cac2ce858b23ea0f9c3088474a7a716ac914c55f24514f161ae8b6ea7831c443a753a18e860bd28d8c529236103463c181b3034e03445b48bab070a0d3c3ad85b52647447c3c240d181a21e0e0d381b3168503460d993c106be16d43869323031e069c62f93c516ae0e2c3c18ba727424f4a065c4e50d4e43441fc80cb01a2108c1f2802ea7a709fc58a478386be1c3432b8782a75b14a49d653c183664f029e8c49b0aa11d56314856311ca1d549e7c52d19d14f360d58aaca7970f4c21253c982424cf29e3c657174d4f160d38bad04620e9c3a1880f27871b948f853c1834e2eaa879d0f327794efe1a483c8a77b15642d78502a7771d0c1d391f0a773184c1f5474d8ac61d32489c80512254ede8b89158a23f447c1e453b586064b2a9d9c5b510b94e5e391871f0bf544c6898825691ab22fc9cb474d8a06235446888b9125a1d329d8c76f26c20d04326843aa75f1dc42d153ad91ca46c2176c2ed0aa14eae2f086baa2970f3c8a55395a2d64e529d4c6130841473e41688228eab239445b8755239e10529d3c74307621f6a4c7c42f131d4e960d1804f05194e8e391871f10c5440e3ea91030fb54e8632e8782a73f1c84458539d8e4219fc3d7539b8e4219cc3d7539989b64342924c763100a49229cbc4ad01824d629cac7ad0f561c7485450f3918a23524a3c94721e54e4e2f385f70e511d1e2f785f70e8e4d526c9c5ef079e17cc1e88d92a38b15648e253919aca350415a8d9aa71f4b5c1f5538d82320aa22f4c5e90bea1a1a37bc6f70e5217843a3524b810608322f2c5e52495114e321820a889f113c2b98452a717046416482a6892312442d153898efe422a9c3c5e30be21ca29c2c5e30be21c9a9b9c22d26e54e0e29b85a2a70318443098522a6ff15642b18c86a6fb10bc255869725ca1ef29bdc3fd08514de63218206a6ef15a4912537589564a729b9c0770165476e06591daa6e31004252536f8ec61eb29b6c0d7094144de2e483f9226d4dae2af85a90e22431291fc3d3247d4d8e9b1893ca6d30e6c8af51d3884e474c21253678c2648ea21cc3f90871431625e83d5218a17429b2c4a1094a0fe427753638fa6463a9b0c5cb0ede435c1a052698bc649a29afc7110a0d4d760f78318a6b70e0c34a83c90db62484451478586be1c343c247838792447c3c1481f8d2a4d6440f86d8a6b31a54929535780260054071481990321d4a32ac2a905e9194e32a865311b93b967798edb04223b929aac3cf09ee15429a9c65b0db14d3e9a784ab16e94d464ad81c31351029e4bf81b31351028605080a7005d46162b5813123094d3e25484bd17254d364d281b312f5317e5e98c5e819f033c9a1534b9da60adc75453498536047a9a3c5350a8605b208fc151023d4d160aa8058a2a714e48a9534387fa016218ac3ab062a440c8f8533d8ada05b299dc55921914ce626384c3095a2a12996c94d21460c5a4c7c4f10b5e2112033c99f134200ba032c98f131a00ba000c0650002019a3a7c74f0a4e1d52995c92b0fa649da725c691138b1ef472592529387270c4e2802ea23b158c2d783d50e224472993c3a9214d4c4e25f9312a6471cd41c984fea33f136c8cf53138b5e0f54989531f8ec61f54357853b01d14c4e2b38ce90c5224b449988d1117214140b3841aa5f31d0c39e82a6a45f159c091922ea5e30e1c1c08b5ea5a7057c1d7819ea5a3035c35a84a2a5970d2c1e445c58b8a1f4c46d85790f7148ae2d7922aa58b06fc55dc1c114c5292652481af03662932524cabb03862922926c22125f148ce2af9232a39316d4926439782ea0e5a673c55d19cd44562c4911499bf16fc8e44c818c86337a63ecc7d19014a2625b92f0873b1ce41ce415982b20662279c56722b1044e2798112a4ef1fac93b4be98b4e2fa23c4c6150f11472e0af91ca852b0e9414a41d9838a076205cc22f017149e637e85f10bda1aec37f87da8a3715a428d52778eba0e1c3dc429d853a1c023dcc7350f71489e25184a108024a228d0cce3099223b449086dc91fb1d0439e88fd10ae1f5a89bc4f5226d447688e8502a2a312c41fa8486a22b01fc8d050d982fa17343b485bf0b4537160be81989b870d3c92649e9879a0f3c2b4842093bf370c4ef870b13d1370e388870d1449365e6cb8d5d056e37722edc7130bb537062aa85b10e161fcc2edc5db0a0d36f6385908e9b4f0f342fb85e70ad6147443d81370e51367e39a92769b271ae42524d878b421eb26c0c5a9258935ee9658a2c9a4713946914d35879a0f3c2b684269a574b4c96844838906236a693d2bb043e3a6a67ac3330b45281e3a18cf4828b13540a249f9940e12ac25e89f8940f281c25889f6828b0f341e881449a470f341e7856d0845344e26e8d0587a20f3c90646798cf20dcc3d44ccf9006333a67ac1570aa1337e1178686999f17ec3ff8a34944f) (q (ReplayFast.packedGroup 6 0x7ea61dcc3b0ff61fd46194c3b9876200461a4f19a636076a1dfd157077d3c3e3f993d29e0b2f940de8afe98bf200418740d18fea03425e9cbd3263a317a74dcf051d363c6415e82af1e413c167828f0f1eee0ae47af4f0f85620afc7b34f059e0a3c1c1598f0e9e333a6c78c82b71e593a6e16082bb056a402273bd2bb1d36088c10c8e76a9571834160803f03b521ae063883b10d552a630281da8013079c00481c8a94f057ca3794a58b420682a51c56d2296108a5e7c7e1179d506e0c483c882ab05540668198a33b15b42dd83dd05221384a0d84230262452c051919c9c9712b47254a4d837a06e45264299842a0a62951c1b9037a29da525cacd2546292a91aca7b246a29daa50d4a129463c441588f68a9470aec1578f22a9433de479782b52015527e722840f207d52761fd84268167009c00c80b2859f0b3c73f4ccd999a1fbc4018cc6999b32fc3f88ccca9371fac3ff88011985526615183db023605b2a4bc117030516b62d385a90b5a2e12a4ac7f30fd22ee2923c737248d52463f99490861f157c187549380fa0832a48c70d27a5140e1d6817d236e42ec2a78ab9034104ae09581290b66140a64bc603081e000464b83d6a91f250c472921ea91b01f4102548b89f613d40a154898df60a92a43c763100a07daa42c04d006603bc03054838bfe186c20886d30c5d520630181a307ae22b442c51258ad64492025c569009551fe325820aa8fb51746cc528d81a6446a8d6c8bf0fa646b2469c56b0b764a3446940e3893a128420080e2a8f7192c10354798e721fc48af54778b7a1d8c3d35475822e04eaa39c4f509f21cbaa38c391243951be3a187daa35b1234245852d235951b62a68198a8d7054c0cf54698ede1f42a33c40f07ad07d603881f4a8cb015402b855102d60bfa1b3c12706ce39c227fc52709fd510e3268208a48f157c9234c938ff6324a668c7fb19a14dfe010802701c54d662569358a58b06d49624dc38ff2370a88ac59f22292fae2aa8beaa5c31554a21524b8abe4dfa915c557245547b62b691ec82b305e40ac41cb8c9a492a007c1cb001d4aa627a92a88f7f1fb497044a989521efa918c559246147ae2b191ea9b8716d46e151cda39a1f62327c4330c9d2a563f88803152950d6830905f0d8a417287ec4310ed206b433b84d521fa19d43d78615286910861fd842099271fc46494cd18fe23342a31c3ab23e1176e2d585550bb551861e883cd08f9517e3ac8786a8bb13ec27c82a6a89b1ad4a26545b87fe127aa2cd0c104c650e29b8c43126e143f63b986a1029b172421884d5029a43f29afc55f26bd1c3e38788de82c3136c0b0443989b610e21cfc39f231d43d62d590f4a41f13dc90754578d4e4842a2ac6210d75514e6d282111afd51467ae8f9904363a2aa27c67709be11d2a26c0d72897135ca24c4310941511e34087aea88b1c448ba535f8b4e4d7a8e3c47908f614648e354438b4e140a9fdc75b0cb24feaa20c43109aa11ea908c43124214ebe27a85c90862135435293aea22317248884bf187d2147233ac5c90862135435290b90cea19b45f8543f8a960162a1ec62f07ae50ee4568900a87310c426991eea86f0eac35754358b921a945f853afa5de4eba5f8c5fb0ee22fc2906c43109aa4832a19c4dd241939262df8e48a86318a48d05421a8422532a17c763274d2fb62a1815517d950b61ff8550a8570d9c2db52338e2248ca9bec5a926f904be0a8812f02d950a63b188050e31458e3b18805281a458c3e849138ec6244aa13d09b016d4a863b18805254223f2a12c703240923f647e87d4a84710c49365421a1460c62887c613221d4b462b591ed0a3a0fa401748d587aa28323c1c1a711aa0a043c181b3174e0bf417d8b570e6e0e2c6748937114e09ec96883c88f1301243c44c178716305aa0fcb5507aa2d42a0ec89b10c145be314916ea2c31cd48b053d98b7e02ac34093e2a69304bc9a448d5834e06cc9ef941305f62d5c39b82fd168609d459688d5173a4cec49b88a727b209ec96848d5965a0a045d3856d04f64b44937918327b22e1c5c988d51139506e2b68135009550660d38b78860f0c1c17354178e3209fc1ba541584c64e9aa09c1a703662de2968cb4306b62c520b0c3f925a1033e0b080cea823073c0e6833aa79b1c749e649418b7a250288bc725222d503e8a482d30e315036402876322914f0e12f87da8d57035c35588faa1a710548698ce8874f1d0c1d393c30461468e21a81812345502e2e4843125de1a943b885a3281349b48955407a30a00baa02c6130c2221eaa01c045027920f62b38737107924a626b8928a8030a1416248839106224a9ffc69504ad1cc61fa8730a7fb0fa423b53fb86ae1e1a9fcc6eb0d114f2e9e58504a7ef15b49fac4e108514fce17e8aac81a34f7c17e80d0a7e318a455253ef849607f29f6c03503b54d260bf9348a3b3476423b51e588ca47929f5c70b10b94f9e3a183b12205305e1c78c16a7c710c426b847aa43f156490f53e1871e0e2c59050f387aa43cc8ee404b87ca465c02551dd895247729e6c863274d49be1ee926e8f0706cc9e640d18f0606cc0d380d11755171e25986da829b14fc2d140d181a24f8438681b3034e2e745ab85590716171c8ba40d197a603440d381b3170e053427193e10e1a2d5c1c585c722ea158c9f145c786be) (ReplayFast.packedGroup 6 0x349c73b5509870e5422a87c1bd00cd54360de89b8aa1706f44b455098eba1a443dd49a1837a2682a83c1c11475483e0e089a8942f1da4907499d933a285a9edc60b27b526760de899ca41f17340be920e8a4315ac29055058b9a057c9aa55038b32164c2a855018c6a182433090e725f953fe11582049b0f16346c3531184f22f4a668cc37070631e2326d31119a2331a2a3c5470a82193410283290b4553f62de887aa9f71d0c40640018202104400054f9826e0a42945c073251649f2a7bcb25164e0f5459554f5812a023452947df8fbe394aa79c70324514ebe2df9110891b123458e51ad961645f45824c1189922fa2246c48d071a0e4458494d5160912369d7866b162a1234a6a85d3160a2c2c8d98955114e070454d82f9277e2c1a246cc111612123413a81531302260c3358b0507721a4c0cf9177017603549718b11162612dc8d6448d8cd645f4582839d0d26254446281c1153652c405d80d5162212dc246848b0a4a15f42b99478a9e324448d954ef896e1a448d6546b85f60ee2a33c2fd153539262ce85a129723922a00c1990b3e23ba9d7c281162d4eae3149160a6670dbc3c8528f885210941f0914aa4b700cc9995231899a0e444854521826e1482910c7110e6e48c2605c73926f92c6e58d81bd1815453e1da90b381a651aa84bc26305052f060a993268d171a2c0d14bbf8c7a4eac8e84bbb977e2f043148bbaa027096ca4643518e220d4219ec33d068940362df92208a0f16c428342cf8df60b3a7e0c88921492216039909686a3453c1a881271109155e01b94668a0f155c2834c1183822a6a607c04907d92b1e2dd93ae958b05ac0b485509293224c44682e291b300a40168183241d221e222924c90b70e0442d480b8f5a0b4c3d3466b90161f744a48c1124b630243ff866b05fa2b12335c7630faa1d0c5fd8c0710da2fbc1c489cb139e4a84601866b11fa30243eb877717ea1c445638b15024e0d740d3914f177a23640be8503110e50041a24ac79812300c5fa87110bfa2fec9478bfd25660a1c7e09011202642cc30a890d1ec2403487281d89293252460487f5181525263fd8c0e90171f7460894f1181e1d8c4a482fb03ee202ca778ac69293252417e8ac510022b1c0db8b189293252492dc801037a2c624a4d4f1181e30443ee8bf51812273c4e58bfb0ffe301c4a483ad17fa53cc601871124b62c52a79c375109f16f43b1884e9293252458a54f18ff61fd46044c0f981620046074ac5958a06d458a480b9002202c5624c11a9e230444008c0ca9e31fac3f88c08a9df06ac5e054ed86360b1c15254eb863e0c8423954e98486014486e94e7818620ec42f52bf8c7a4afa071c0e301cd30e64008c38a9cb209402e486b8212119405a432f808e0cba0fec86b03f9538e30c862f11fe442412281a2a9c315ac43d54df8dde203a97fc61b081e00dc30394810346196c97f5335821e4cd214fc073053d0b9630d82e48c5718043a5862aa7f31e6c9fc54dd94aa1c3453454db81b224229aec34b26b9480630783d924020762a6cc7ff0f05535e8e585a12375535606992d2a9a71d743dd51ada35a2fa2247c57d091d53468b688f289131fa42af84b129a2122445f88c511ce25442e885750f7153462af87350afa15cc8af4e538e161cd472952bb8b7e1a0495d51cd82fa168a8d4c33723513c6e78d91cc809704e402554cf8752469a631c5bd0b452d666318b5886770cec1a0817f1909318e0de8c62a6fb1fc41c8937ca99b167c2c684e107c202a423b529788ca4a5aa65c4930d79519e3019466a99305f43b783ad0681002630e8639048a0022a63d10921e243742eb830aa98b3f447d782431de13eee7f482431f750b960f382e50c59530e3f587350f7953062078f809bdf00dc6f754bf8b760f7423a54bda0aa3f641228fb4a75b0ed407087db0b3a1684252854d0341430e2d8870b218503463bb80d0a38b1f8c5355195a8ba39fc37f85a2a1ef1c448e250b5a1c2190c1f9820aa01318dc8044c17839e07341a242a989f20aa25e5c1530331279e3ad870d06be0a1c39b89e70aee1e1487b893d0a5246524f3c737062e42d49d68892928f1c4c4a349df93be279a5e2c07f01c92f0e60b8bc517960e0c5e14bc587020e245e24a078b96281a60bc385182d4e1622490eaa3374e148cd53ed8c0a0ad40ed4a238c1a4fb24f3ca2313ce1c4c52254558aa21914a2a4bed82a22fb2a5dc6ef050512460ca8490a13f52ec84f90410d8a410aa5dd04520961b4c82854b982060662a5bc17b03314e2605a85bf2135488e9c4908e8ce719cc91146a18d4247baa5ac03503d21a2c70654b38c12088497954b182a6371294ec8bf0fa624c429687b687870f0c94e532d850e4cb4448435582e60d549ae54af8cd61b8c49c43578eb60d5c9ae43598eb60d640b98316950f05f454354ad83ee4f4e2d091ca891f14b42475199a33217ea543c3a9217d298654381bd14c1251e3ad828706a6251a8d6d1ad11cd4ed69da8890a63b0c0c448531ba0a63de410a8fd8a41348243ed52bb8ed20dc43d65157814a02b4017512782be066a1bbc76f0ec60dda804d12706153dde9c08523116211c42b491c284d71f2c13586bc9ecf110420683d69e5b083c34344d18d9212142684cb3996620046574ccda9363332149c21f05253c8603781fb8c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x289e2cb9114944b020ca214a219a0a059250ecd1302c905160a28164942716ec9684a1185f604fa065cd130195283e2c493b0941b16f48e34a09828a43f240fc4ad103d171639a85c4940f1ff4a184a058fea38b2501c18126c11e163fa878494031564a2249ff8b7e513a4fec5bd273527ee0a992e322ed27e6307926503b127de0238adb08e24a0c8ff42cd859a0c9408e90e893eb0ad415c8f9c93e316ec5f849ef8b9a168c2a1819a93cb073400a802900fa4a024efc7390f7d275630492fc9343150c2d1499d84d24c02202c407080925d69ef933f1532070457d49738d6a4eb23e0c3b50d6a038478d93ad0f8248223a3c6b502a60ed407093ad03421b062a5915a8d6f1d8c40287d68bdf41f484186c5210905960b28553831e069c05344f78f062f4a0b2c5ef144e1adc4d0816502a617bc2e69517133a0f4427b8a3f0e6a1fac2e98bc122821d1c4ed837f0aa615ac2b689ed0d2e28744fe89511ca6231451d91dd12e91ade4d0829702cb17bc0b289f48bdf26840b289730bde27542e685f902a615ac2e987468bef16f450b45ef8d6e27544e99517133a006c2f985f7005a00a42f785e70046279440487272a1a06f44da80670e16277c11f86970d8242524efc53d13bd27b634b83910f7927961e884f721b21adc4ea950d2a42545c39a899d26fa14f40de89dfa64e261a35bc9d50b9a06f42e9874702a61ada4eac9d51bf6153c8dc88f90dca203a4ebc3ad02fa46fc18a49d587a213dc86c9521075a49cc4e9899d2a2e157c9ba88e7117e12ac05d92530d1e26fe4df88f893a72004a8b49c7a37226fe2a78dfa9377169c3889228934325fc0de89be93170e4486142a18e161fd439a948f0541191e1b2864692eb4364506484990924a6a4b9c1bd1325236625585a90a4e14b42e891d512611ede2d4842f25ca4a743db88e70a4e174246ac879253521ee39a855f0eba1fa49b4485da91e4faa3a4c4ab29e505960b28749037a34d435b474982ca26a469a8a12882f105ca8e45218372298220bc1bd26a10f363f7950882cb545ca8d852102ca105c2de83cd0e9215ac6f8851d10f60484381885d11aa1d3c0de92de91ab006c0168029004624ac49687d3110249dc0de89b91316281c850806490bb14840b285bd079a1d242b5887b0e0614740908df12a36105c6bd89e310ba281c3a789f1125a220485047498bf2289a35bc1c112d117e60e0950a882f17cc2fb85f90bde179c667841714810596a8d951702ca1ffc20bc80114590596a8d88d92592139ca8b924b133a170c1e686b713fe28b45108a0f07ea13c45f485a723260f54862936b11ce23ac835874913ca22dc46d841702ca0bf44ba46b7aa36236496484e70a42545c925899d0d6e1d8c4b9868f0d2a548c1e6862920d623544d0929b07aa23ac4eb88e5274e25dc4f749a1803600b40148023141227545f493a711d627b447289778e6e339a4b9c9732592139c925899d079a25dc314906b20f61f2c3e3905d070a0e0446a89a1137627b4a8282fb0add268694d91d523b9235646a8a1c92ef4b2427389fd13f627dc5f488e7117e25dc4ce9253060217cc01485ef041a274c35d8fba92ef27f44fd8be911da24849a9826f138d25ce96484e7133a41f46bd862913f627dc5f488ed124225cc9a99085138e09bc94a4973a0fa17cc2f386950d8a274c841826f0d0d1ade96484e7133a0f342f985ef0d6e203484290710d22281246cc8d91342287246cd5232a361484a8b88d91352169c4b989ad100216fc1e683d10c5225dc4e8c47d021211d24bbc651234125ce2df83cd00360f4401484ed2a29236629085bf2a360c044ce85f30bee17e42f785e7069a06f46bd92c7145a333c42e85cb0ec623640dc81b512c625cc0a9935b13b60ed4928485d8bee17e42f385f30bde28b4667899d147e1adc406869121191486a8b85f70bf2179c2f985ef133a546c407852112ee333c393885d1af628ec6de8a1c90bb17dc2fc85e70be617bc4ce951b101e14844bb8ccf0e4e0f3442e8a03144a18a4839908f0a02277c79e82d1209e0d344da485d933a546c407852112ee12dc92585f70bf2179c2f985ef199e006c0168029004616ac2e888e90c162174385950e92ef27fc5208a2d14862884258880117d21c2c9ed88e88a4326741e6897713fe29045168a43096220043ad85ab25d623a4305885d0f0a1c0c4f28521038225d24bbc99d079a0f442f985f70bf217bc2f38ccf12ee28d45008a45096e4bac3ad834f0b5623a43058dc30f0e4fec508865113a216eca308475015613b24bbc5f70bf2179c2f985ef199e0f344fc834d1b4e16eca8f8977037a35ec4b9904f272654ac16982d10a4525dea8389769b4f17dc2fc85e70be617bc66784e7259241f40de8d7a93f317dc2fc85e70be617bc6678da70b7626a496f89f909ce41f26d3d20f1b4e25a29c9c2ad0e1a4e4c84781c11af554ae0e089e2907b052441e55299f323b3c1098ff8aa4f0e1c861552581a62f2aa91c997037a27f2a8dd51b037a0a04a8d81c312b554860de8998a6bb0e0c9ae551f8b76369aa8ec963037226a2503c4f7079e15ac503551b935206e41408962aa3309fc3355517946a06f44d8467b89be19eca5f54a78766529aa8ac47708ea1a040575513876654460af819ea94b0ecc0fb815f294939de2aa90c49a4f) (ReplayFast.packedGroup 6 0x5d44008baa82eb1d8c3b78b3306f205d2521c27f14d128e60e18a6882eb1d8c3b78b6f07061d5c1e4889d111e28e481983b30f9a2c047da905502ea091418c4a398ec616843e29127160206bc3c18a6894471d8c2d083b105f62acc0d59127160128460af80d3034124161a493c491e30d941a78b38855313ec154480b871a1de648891728c5718ac8358dd08e970bf44ba47178b3215043e8864c807300ec01c8d288deb13d429f853508524ee2315c4431b990b1ea1d862e821f043c6a141d78c0a186c317404190a6304c020410f99b2360c315810f03ae1bd2087cd830c56336401a82c710aa238c302810f0e9635fc38b8d890c3218bc3628d8504721bd23a5c62b19b200d4163885511c6043c07e8cf704723614a418d668e2f360c3158cd90e2e03d469047178dce360c31580ed19b2495438b86f581f633da315ccd9006a0b1c42988271062043c10787791afe18ac6c4874b0dce336420381d719ee1bd421e809b00d6348408392188deb33642078d7d03ae101c27a85430a6a303c697816d02ce4452315ccd9006a18141638853104e215447187791afe2074087820f0c321d2c37a8d8511e21b143bb94df0c551de6208874b80c2013c6b34717821e083c21e846513f235f237ac4f5080e103c6be8463277118ae6c6859909f213d42c3862f03ca101c2078d8b1afa18548fc87270e5a118c40542c7821e083c70686051b05075e27a90fc821f18ac087860d19b200d46c187171422076c42a88e30e96359c6c18cd9021e183401a81d71422076c4259109034608fc4298827009e18ac2cd8543050603b437a806100ba33dc2038411058e35fc083819903562eea3a5c6c322c51bd6076810922b60182163c221043a36143cd8d7483af18ac6c182c70e9624146bf87791012361431586e51b1218d43698717021e18343d981d7211e35d437a884b10aa23844718699096218ba0ebc10f09ea2c6c5f981d70efe35d2482c62b0dde1de6407862a8e971d2c31542c78c560b1c3a5c6eb101d1c5e30d8d668deb52aca598d2f19ee177e16890fa858f361408782c70efe35d43158d830c1a07142cc84f909ea150440788090dca36243ed86350c321a846b982b70dea1d2c2ef884b0e2d1d2e519870b14351c5e087860d218a076a163cd851b062c6c8478a391aea043c58d822119ee301462882c71ae60b44697803f0dea18ac30681c5101e1b946c486350c32177c42594a88c5736343bc864d0ef22ffc6ba8d8d021e1c0c2cc859709f213d429f85870eee1e9c51186c30dc645243768d891afe12746c186190e96290c3da8d790d4235cc38b910b120a18ac203840b277235f2521ccb3194212ac6634a238ef233346c6477997fe35d46c6810f0c1a1c0c2cc84f90a82161c3ea86a11ae60adc3bc87770f4e47740ed8d8310a21d2c88587168ef3043c5ff8d7509f216642a087d50d4235cc15b8d8d0ef2336462a8a2305a2212c697887714851de608782810b3215043e887d504c2363429f853505061b8c3738d851afe360c66c84290ef21d2c2088c908d17103c6c9410f9b16043c82e8d750d161bac5ffc3c71b191a2e6c5920105aa043c82e8d7509ea1a2c8cd8d8d0cd608745ff8cf6a3371e4c8cd468ba4020ab408791dd050608fc6c18cd91ace1a2ca5452019b16043c30891e589f213d4396505d85a64172087cd8b021e423c6ba8d85044233dc16990fb17fe150c29a816d14992ffe2cd85430a6a2b0ea5c812982da25d2087cd851b162ffc16982d51aea34bc01f829310a221046c582d305aa0b2c6b985990b360d0c697810f1aea47941568129069a0bf456151e5838242aa5ffcd850c1213e427a872d0c2a35f40218d830a7e14d4706885319b2109c6b38827081e013c5ff81c100c5301615682c121f634ba508c4f5055a0adc1608d731a5e2844a2e4bf38e261c3460241d78c1a13d40eb884b10ee2fcc8f282c71ae5479627a8bf305a234bc3bb8a4394862fde180837a97e72fdc3858bf2a3bb13d4021803b1afa2b6c67b51d981ea01828e3c6e30c7a1aea8b1c62f0dde456e2088d7ea22b33dc69a8d211a5e061407d8001148e041c6bf50fd880e103c2088d7d23ca35fa87dc045291541763d0905ca1eb165c27a858723b20fb2862c03519b142de8478d5b0432350a847c21f04223612846c535270522be07b8441115d41ee30e9309283a1a72063d30910be20ec06350718c3200d4208927b1c1941ae2248dc6a0bb1844a3946b98bc2178c35c4dcd888a3732179c2f105e6540a62ccc910ff6322a31dc56d0c75315e2a587cf0939125e2e4853f092e168a326c64d0fe21fac3f28cc498ab315c62a87f918b1315e3ff87f518ad3eee85b83b6839318e4122930721f6072267ac33519e9232e01980fd00c122be682840d115e232c2684f679d6a3dd41109050949b4b145268aad0386291a78dc40b13f1276e0be9202930f276c0de89869cef103c7274e53881e0f62716c6e724a936f63b794369b4f2014a5749e78fea279a6c9c0372901325e01b8c96941316fc5044d7b828a458a4fcc04313f134d601993209a27010c9004d058c0e3d9a38bc2b70e2d2fc63f990f48533182414c4a998fde51c2522c5a91ced290e15c9334948308dc9fc46a185d653b2082c105252d0a4e15d8292886f10dc350493b900a24ea516cd9302c9)) (q (ReplayFast.packedGroup 6 0x111e37d86a0835729240e081ab14d909ae1d689da83bb1b14858403d8c0e00f41eb41858d8a23d2075c07d01c900e63ed86e50fa900162a88281088e00140818107007207740818cd3020e0124678816701d61bd46888cd31a1610a468786d308222b52075c10319a601246788167020e342c1f08d0f08222a940de8ad28073040c08380eb02d900162238551020e040c002803901d701240ee403982da00e42c38103020e165c23d92fb021e01bc21e80ed01d63354109809b105e43943828cea81d7161c08181070b2e11ec07681dd00724bec087806f087a0f84075804f030a00e40378d371a5234e410984110136473c465418582ce061404c94e5105d03ae6968d6d1ade059c0c284111549001622382810aa2041c08181dd00260054024816d000a03ac08386f504d517f655684c3155d09ae08385fd1056059c0c28a9b04e2041c2cd8975033603545568aaf0312130c4018dd504d6375a415cd3b088a34da2fecce5088a33b20c4caaf153a1a5455440eb82da165c10780950312043c12d92fb1572404c24e80eb11f220346668c768313086c1098c7f1aa633546ad8d291482059c55e8d62800b15440818447020e0774024816d002a0a04002897501a620942fe81890426043a412cb8703822a9a0c4c59b12ea06140c4819b1a660c74a7f45fd830a34a2002c005020e13d421483eb0bc609ec0c540058206041c0ee803101da043c037809b105643c400241dd885243d2002c0ed020e043c37a8103190601bc0ee8cd519da00ec04d882f1066439440e800483bb03b408781070206320c37a806f0066026c417883321ca209440e81dd1aa610a42fe8d5683bb03b427a800503ba35c22fec41118a9077602780611c1a101c2fe83ea800b07ec3048299060200140ee4c838dea08f460081bd161d31fe10982171a9131de6ef82211ac5319e2f0932e888f041c2a88c7f19ca371c08185970b0e11dc211844719223102315cc9b037a2e220e4c06f04260722223c1070aa231fc6728dc7050231dc08185970b0e11dc21180bb09ea540c31584491912111c6488ca104c6319c6118c83177e207c11b83c71b4932862cb849d1baa320c3488695191e4f0c6114c91881e373a223c4470892041c6728c91081e200c8d04c91992206cc0de8af29923041c2cd819b01aa034c40181bd1bae09ac6ea8b750d2a2c92644cc8919220f540de8b7a992306f45cf4c8999120f5465a4c7f8aa20a0408181070b2e161c23b842318aa31fc67084111b9531fe206840b19d531de08181070b2e161c23b84231a16334c684840d18ab310462a8c892512320c633c0d528322f5a62acc7d098603540d98bd8988331fc0de8b72987f172c2e486bc987316fc23d4c0f80664e925f9c10324f92f965f28c310ffe30ca0cbc5bb2221015602a819697cb200c61c4aed8b7e11da4a4cec501f639523fbcfe71d82084c7c443c38fee0f0a3b5c76b0eda218c93f47cda3e6004c93e43c389860f0c8e447c5802a46923e1c15302aa45fa3abc27b0cd50e2e8e582fe82eb1d8c0ba838b169206f4628438b8b4225243e1838b0f8a461a1c5c76f0ec60de40ba88f10eae0e2c3e187cd15da2f940de8b1e97cb1f0c4a485a1076a461a576cc15188631041da838120651f363fd87f5189d1f0e0ba87298e522bb45a1438b92921d5c3b7817511e21d8c1bc8be507161ca42d0918702a61dbc3e687c3047e1db42d08bf287171d8c3b7837902ea23c43ab87cd17ca1f0c11f89490eda16845a18aed02a60e2c5f9c7c50332524ca5e438b929205d45a1838b15db06cc5764be58fea1fec0ba8c4e92931d5c17f47cd87060e2461f47578b42472c0ba8757168e0344576475782ea1ca60de81a717910e5e57681bd17910e1611f839682eb05d41af87630ede0de42d08be523960e143fa870d05fe16843b5876d0ec61dbc2c5918702a61f141da819920ae524c39587291fb213f42b58615280a3de481f9053209e0854a4f8d12870b1d8c3b7837902ea0e145f287570ed616848e582a506be4ac47ff87c520161fec5d447578ede1dac2d091cb054a0d7c3b68757037a2fcc17f91870f9a0ed46198c7518ca4abc7009007072e25225f9c35f0b721d5c6074be5870a05d41af875717ca16e45f98c0f8fea4c8a5f9cbe51127069c4494be582ea1dbc5f98be515e12fce1c2817517e630165d48bff81a22bea5f9c35f0ff606cc57f911f17e12f960688b6c870b16841c291cb17ca25d25f3c7fb0fea32fa582cb0b07062c125f2c2fb0709224e0de8be4870b0dfc0ba835f0ec61dbc1bc876b0b420a941c2889310b60bfc8c38aef037a2f32449c893070a1dbc5e8caf1037a2f42449c37f0b42066c0a982fe871716848c343858ede0e2c1c281a716991f0e3e687c3206505d60ba81a71125288e121824b1f65224e44981750ec606f45f3489382ea224c3b1876f037a31da449c175037a05d43b7876b0b42472c1528763120a0de4449828718cd224e2d091cb0ec6319c3b687630ede1d5c1c08e011ffe224c3e683b5111a401c1718c35072f09441228ee729263efa0bac76f0ec624141bc876b0b422dbc0ba82a516ba0e041438fff0f8a402c1cb8b0114462eaa5ddc88f1139288e0e085cf03862acc8008a69020e2f2a1cbc7630ede2dbc4828757072e2ed20bac763176a1d8c3b78a23120a) (q (ReplayFast.packedGroup 6 0x31941ae812706b2232c2d9914f052e30cc60d8c7502e6149c3818a49193a0244a158087181209fc65f4091a55e31d4423888f062607bc13d8c08810f30840ba8359128e1f7446582970b66220c1ae81f718ca049c63a85270e06292464e87150e1205cc957914f183630cc5178a3309e20634a158091010e30243d380bb01aa42746559359085e230446188451102428c44687610c1a0b8c298873b03be044a3d3c153033216343d582370f4d29262df8c7106ea1eaa4a3c1b9216606f44658297229e220c1ac8c33149232fca4389469493232c8a78c33052e31d41c1888306ba054c1ac8c2102ea251c1d991bb033e33c405d80d5195629246bd8c9d26b245b44644a4998ea0dd495e8c08928f31d41c18173145e28cc1ae8127184216cc52492af07922eec293889d113e1d843af87151112223c1d0888105c61834189818d058607840ef853103e200ec089c11311bd220e61081bd189d0d661ac81b921650d6687a835911261d0c6108175076600e21acc8931842232c8a7829718362b544a38c7b037a4abc6278cc5196e220c1ac494791960a5c8a78c1b184216cc0de8c7518ca313c6628173128d43d64498be7101e13f4610872b11960a5c56a837920ae06f462787131989436e17c88caa18b1a9c8994be797ce332c4018cc498f731d43fd8c7aa16706f45454c5d86e6498214ec71f0539308617e88ca9837306c62e838918412f9e3fc8be6a16346e47dd87411a0d42963a183b327a600e2850c9c70dca26fa847c6130849306e1c18381183541ae1da905d24ce0594689505d876a25cc070854f033d39563a183b30fb11db63eb876d2925284672a88f88fb31f6450887da9f8324e43388e4c9f770eb485d4ec7a37239561d6854f234d375e1d6817d068937560ae9342919706f446549bd837a069c4de4cf18d7e26746784dd188b211a42d148638d6a05944314c1f8702307a65bc1270e260b1265ad0e70531307e1c48c1e8a4f0a1c850924310fe14a42938fc0994b3ebc3688fb0990f0f547564c718d024512630c0d5289524a606a8928984f1a548a84a1b8b1a461a50cc805138d148629081bd19691486290870f837a32da290c1bd14321482092c60d05c60c4c3af87610296053c8d8812503c207c43874a198ffe37446308ca51856069c5f083890e6e06dc50c94b1052e03544068cbb0d7a309c54c89550206229ca0d8ed094331ffc63081a717c20e2439b8a1b143231c41a683c9113a227c4508889111e0e8444088e519d2321c8a681210c1a0bf4625460d869a05cc1c48287214a380416190a105c60c4c0a5814f0aea1d7c3b0860d03c207c40c6803b11bd374617d81b69b9f1cd454c4dcd819a0162652c1b7034e32942904cbd82a6533a652c1bd0ffe2f848a790b3178232ec1bf8c7115bb49dc1a6891094231d8c40740cf82be284406980cf299a24220dbc1b7036a2b72617c65b163530b6314856322c1309e6178c2d194a1a4c6134c2f985e32f2616c6970d2230b26e5d36509d534be26a900d25ae34ba1abc1730b720d5a485c4cd12152eee1c08349050e2eec1e447878abe200c2d5875b069e0f2444f88a1114a182c47288790f0e1d4c36985d097772eec18b4d7b8d020ecc0a980ab2396067c2cf8d7a9b1b472c2d0880f03ed35ee0838c3891fb0ecc3a18d8c912b499c06c819e86af4fec44a835690af50a41b9940d0e3e1c8c3b185cb028a19dc2df8d7b11fa215c2a08e4d1f7610cc32785a302f608126d2c39506a9364e0d98af89b1b461c2d08038873b1fb41ce4cb386e232ca6c5c303073932662528164988f028c8aa41b7836e06f45554b85970a06f464c46a98d520ed43eb4bc5978a311c7b882231d05311e10f82211d612f167638f91043a412224bc0570a7e168c24b8bc49693173415382a328ba1bfc8e6490586be2412478c8f116920d34623498993c206f44c44d89a4da10c46ba4c3d9b1220043f88c3c9b1330dc3f58c329b0b1a9c47d4d838382259a47dc0d509ba128447d859f28d935fe63192a6861f1cdc1874d7d89ea465ca134d619a52351c15c8d609af300d46b94d758026007405b4d73809e186c92c4d718ed20d0a696c3d11a5935be1e783d1093a05926b6cb2d15f603045c9429b8536448a6b3d47f0f59350e03b820a9a6f16f43b2871d0f5534b61e78d2d02c90eee01383ba931f170c4c74d2f8b3a1a948b54c63804a005c05b465589ea318a2f6c5ed0e8a1952696c4dd093d348600f80130285344e06c9280889f12fc1ea844e9a1305cc1cd4cf7840a5234678c08103310e6e3ae81ef0736508490b45238b7a148a576c0e524fa10d45764ced8cee02d241fc017023a20fa675c025002e02ba672c0152555338615282a30be200941054cd98b0a164c3d346b38d661d04a314cd38b42163492f4cb38ed232862df94469923157c8ba4c898ada460a641c0a909ae03540854c77900a19e262ac38d28f131163b7834495ab2b541ae834916d92b565a3834d1889292663281bd16b506ae52481bf03552af62a5853b084d290657d94d9174d280e1048a25040e06042d145098e224cec86d850893b7045ca4b836f028523d647a89db1ea2086c73e49db8442085474a48f59d763df41098fdc91972b840da8ba8830f426c0c34833840e280c104482b837a070c52846f58cfa11f22c3c5bd273d) (ReplayFast.packedGroup 6 0x35ec62288c1037a023c1da8a4d01a6021c3ff836112de2b3c56882ff0e6e0e040b992cb113a227c450888910de23946748ad302c22b64835819d033e1634a66814700962b5c17381b7131e0c4404a408f810e1ffc1b08a4d037a25c44b68acf15a22b2c39b838102e607bc1ab92cb15c6227444f88a110e2222444788bf074221bc44088e51b4a0c4c0928ce90aea15f43b0875f05122b34569814f011e2b6404a80d521822b5a04ac0951b15023e04387ff0e6e33a4569896d12e21a5412a825703c202fc0478525246e121c3928899095a2b5a047c0870e6e1ffc1b08cb70ea6189c46f9105011e21540c694ab0449053e0ef814e988b06f46224d8b8cb608a2622ccd11af62b9439d8087159e1cdc1d6817d0ffe0d846648acb07120f2444e88891bf626fc939814715720b9c1428c449af706f456f8d0585022932668ccc9227d28be39a87eb298627b45174cc984f62932092c08707060d3439b82871c3a049470042e9901e271c4ba414f829e0ba2663c911231d32de8b891748b6716cc09390f695332a641c8891090bb10c43a291b48f6f12ac3db4547a19a151a2d8c5b110b92b863ae8ae0941f167c5074c9d9ade489a64cc77327a924162f0923c91e3241447841dd8bfe077237ac5bf0de922be01b88ae9917180c72942a18542021a63ac1071c5928d62d88a3494431b3451047df8ab21f7a4dec9bd269931963b78dd6889300d4382403d889200f2627c0371a0927c62b589f0886f136421b4a278b22289a619c6a30d3e1a9c0b285fa97db098c08390ee819715a406545478a8e082242ec7f510b92f9e2a48bec892317242484ae187324cb2507c597141d04b687d812c94e7251c6684a358fea4faa518c07129d128861258db28247048c87b41858c3206124f3cfa51dce094480342d78702279a169c2d322490a4614882d711311cfe2a5873f2355232e242825120f522561c0838914e51abe472942487570ed4357400b8ede0eac622800b067d224e971889490ff126c0cf4087837a06e4043484f8cee137c3d394be810f2a2c14080868e8b17243a2942c8f4f10d414883dd09be04c4a5145f782fa1dbc1d68c170bee4a82162cda70dda2882048c805109d021e0438521037206f44658893151628d4518856b02a6176497189fb06fe02446198ae10fba33341e38be7295a0a5c6f885bd0ec631d46279143255e0484098802f019a319443f82c50e061eac3d3837498cb223c18981ef0ead2b860de8cbf012230cc4658a31146a021c29081b91516224c4fd837f18ca331c64585d305f22b8463a4c8b93f6054c97185d9077e0334a034c65837a024461988cb146228d4043852103722a2c44981530bb227ec1bf92e30ad60a5c1d98c75069a0f2444e8889111e31946439143255e0f6c805827b06e9321e0a98c7b8ad604de09b816c98cb319463a837f0ad628c451a880f108637c48a192af02620f6c18982e3005e091412180cd1dd102464658893037a06e45458cbf178253548a78c7518ca02446634c79879e0f4464c476b876a4c7a357c76b0d5d31c63f794f081230e343f7809098bb1dc419e85fa9887476c9cc49f1826a27c22e3c6950b8d191e2dc86468c8b200c3fd8a9283ab07543224c218ee24662604c131026a03622dbc69711b24df2254cd270cd510ae24f816486d331e461b81ef18190d568808684852b14f40cc4091869a149a043c1bd112602446278c21052a31d41c38369198a1d740b9812715aa021c0dc88cb151610ac3ee8ccd04f230cc2548c9d0b6e223c1aa95188b6f211c2db95188953054c7249416885706e45458091189e308414a8c75070e1d742158c6529aa30cc6218cbf09522534851835504fe3022621cc2101220a5463a838715c32b54a784295837a224c0438295199a06e41408a8a852b02446278087198e0a541c8835d0372232c2e98a8b18ca225c39c888d19550d962df814c852b06f46198893075245044654091837a0242099c58d0b424c12048c091112630846218c33072204cc1b28cc5069a31d43b483611812021c14a8c650e7206d457094b1112e09fc05d8cab101a333465f8c5d1c963272621c13306ca33141b08c09069a31d454388928267436c09944a994161eec65583038d1e23ea099c1bd1842021c51a8a3118ca1ce41c681b91196224c545815306061f743268ccd188631d43ae8279187a0ee48c39177033e1684099933d01aa322c655940f09523272621c303010e333432687dd1196224c0a981b9151617645188a3526920dbc0be827f266605546048c9d005e0254099933d2972310a181c1b91516224c4658c2118ca0e34181852718e90c0e1c687391782225c1e48c33060632aa621cc9d09fa322c9c78c869843021c0de8cc6983715b49124ac987220e3460c4a71871a0e1c62d4a4987220e345384a33812a2a02517c68f11f62b624a3c391070e3072247c3910d2e27b42478a0a918306f4572489781aa52c2446c3c906070c0c4f6488394ee29e42158a7a8c1b0e443f7860c908b06e453a473ba2fa293238ac34d06ba310a384c5bf112d18366c583c88a63038465e4527a63a0f2227fc3af224d0da63f283650b661c4c27f836886b30e441c68ac8835333240d487fb0fca330a043c0871125044e1b8924e810f06f4043809183722a2a043c883184205d44a387dd03ee)))) (q (q (ReplayFast.packedGroup 6 0x19048f7431582324a9a150cf751d6a084c7ea429d831e13da0decd37054a402a0dcc4d90e7e44da0dbc4950aa106d634b84af017a27120d3c5d305fd002e0da800a81b31cdc0a480d882e71c849e6415582be0ecc3a1932881b30e24173400b837a002a043c27517a5012e93b83871221002e0d3808706ba002c02582fd1791021e04382fb0095021e0d38086817f0a7435985bf215a475c9d18c99272d021e00581b914da09d402582fd00162f340058087017e1ffc1408be2817f002c5e48bc70712021c39b85b307922f8445088a311ca24841408be319d22f5c937800b17b62f8c025827b177a32245ee8695095a4d4a005c1bd0015023e2df8677201a50e4a2091e10f5d002e005804b011e02fc17c80bf010e1cd43f594d5075e054c04381b925464b4c933896312be16cc06c92e314c102fe13a8bc1017e0d340aa40bf978229c404387eb037206da047c08700161fac025808f06c202fc0b985d3128e0c542e983610542021a0b9c0bf108a0d8404387350fd6174c6848155837229ea05fc361010e1fac3d98153159205541dc81730bb20d440cf80cd01aa02fc18ac1ad183902fe1b080870e6a1fac17e888d017d05ce0aa8ac903720c520aac2fd02fa2b241b080870e6a1fac3d9815306ae176444b835102aa02fc44689d9182a16cc0b940bf810e312450a80be86af021c0be8ac906c21cd43f581530792227444f87d307421ee42c08575037229d453b896312be2a644f685b315122a145308ac70ad60d5c0c68369824205b2047c00b011e012a1a8c16501aa34b451642a18e6a1fac1504315810e1fac56e8a7a811f0bf417d808e85432a6448887350fd649dca6189ed18e61a3c47d8c6e836f29ec0d6c91124ed023e04781b9010e1fac3d983b91106021c3f58715230e05bc13d8bfb17ea2b845fe408f8ba605f40dc80870e6a1fac0a9808f130e276460a8a750b6617640aa81738eae30aa047c08702fa06e439a87eb02a6023c4e589cf17ea29bc2d985d902aa1d5c601408f8372023c564817306ba09ec53b417382a6371405d876902fa0dc40d680870e6a1fac54c83c9113a22fc3e9848f0c4e176444b815502ca312405fc7570b66328a047c087011e306460a8c350e1a191a047c087159205f439a87eb02a6371405d808f127a02fc5468c51146e28ec2ec81550b661d5c65c40bf82a6021c2dc875905421e146258a7713c2278c04ac5d902aa1d5a047c7eb117e1f4c247918f195a225c546400b837a02fc047804b036e06e417e8361041e002c17d8087229e459454487ff14ee0ed453c87370b6629840b98a7b06ea49ac42d400b810e453c53b817506c2083c1be8a8d27ce1fd43868a79012a1cdc0be800b062a16cc39e92f914c239fc67588d306ae2a0475b865d25223aca0dbc1b904ea2a3a05fc1bd017d05ce1d4817d0ede305c359853102ca32f42e684f50ad616f43b58c0902e6161c2d1871d0f2e308450741738a62059465e856b0b7a302445840bf8096023c5e080bf05f6012c17e874702ca0ed48a78153010e06e44af8a7b14f229dc92e889314c102fe0478c0d037209c4547408f837a02fc0258351011e0da43b082fb009606e44b682fd0096054c1078cf706c2063c043896f02e625747da904f1ef2186c1098a311d72040c77b4173912a23040438737256a054c2ec83610fba16cc1e48521113a227c450856b25c64614444888f07422204472875f02da04840db8ce912e205cc0f7942b184649bc3e7497193e631ac01780cd1ba906de63981b7186125be043804b1c423e847e88f4f009e181401a805d1042208c884884d115a46340ed873712de49742d987ff18e525be71080350a42322c2b591851f9a05b4a4c91351f7e0adc7eb496d841e477c025496183ce507434d495d8ffe2f940f78c7291830e041c48c1c912b30640f78c5a8f9f30940f78c6c86d3054c1078cf7010e29cc1b4828129362034a358fde811f0d44043817d052e174c0aa8a3f0ec2526c17e808e8ec30a041a84757a5c6501a1a8c1b9041e2a3c1418297214a083c17e8087037229ec4af8963254648d404a837506a202445304753804e4ada1abc08b14650c4605a85bb2551025653b809514f102fe02582fb06220bf405f41258e1632da05fc0bf0eae02fc0de812504f62fba092c0bf037a049413d8bfa824b0d5c05f81bd0ea60e0c38a827b1392273409283c88ebf17341e783d102ca4d5406a84a50f9e067a092c89d113e2284444888f0742220447281248ea709ec5fa40bf810e06f438a81b914f229dc53780bf0ffe189e13e8a88817f29d444a83c9113a227c4508889111e0e8444088e5017d0d5e0de81b917fa09ec53d431185fa06f414b81b9151e054c6e285d3019a28fc606808f04fe3332112c7ff0fea33020dbca2b1452049462640bf94f625744b08124812b29ec16b8a8c811f021c51e8c6902a6176462985b3197615ac97191072285012e4ba81bd011e2b44668836100960e1c043927712aa229c3f583c8811f1cec043804b0e6a1fac0478cd106c206f45658d0915a1023e2e98cd1037a0d840258359010e1cd43f58a4d15962a6456f83c9113a1f4c517404b949a012ca6a8cd1011e1b0c0258361199202540de8ae515962b441d98e55070607bc9598fcb05ee0dd204ac5d30095023e02581bd15ca429456f404b99a2) (ReplayFast.packedGroup 6 0x1a67bc806d0162414c82781d91d7200ec110843d2966214c41881fb013a027c7ec806900d6097435f8ef7073e078e12e86e717da2114a65861f237107667bc81771fb218dc10a8e450bfe10f4224885310aa304c40e85570cc640fc3698465208d05de12e8649022103161638556816302c482a806d1ef203148278fb503b23bdc97d8fd904263ae4235847102ee411c81f8c130d9a102c48381d683b33de48278fb501624154036843d2612216441688ad02ee3ae4247803b03c505de302843d08d611c4823903f008605da04cd04f00da10f472280ef01321044a4f8463208d03167bc80b100da10f4827860503b23f640628eb903f6490497940c5887a11ac23880c5208d07f6036843d0892214c4188c1303f6155c0fe41d99ef2413c30280b120aa01b497d8ef71f6a4c2442c884d03b24bcc0fed03f08e23ae20eec41129c502c60ee820f20aa414c31a806d087a3de430482211d723ed482786c5016211940fe904711963bda0fec047053d02c672280b1207d0776829904f20aa01b421e81dd121a43947bc84491c8907ee01d9146822308b490940c59e3640fa04cc03300d652148e780988163527c2ab943b0a61025e0e08aa880db413c7228097208e02c475c80fd00da123c7bc84110222149c81f8613088502c604b90471c8a3de401a806d047202d407681031dee01340588407209e109403080470c26208405b92bf11c201dc82a8a211fb102c60368239016a025c8238e45016207f45b984c305022dea04bce451ef200d403684951d72031420384e9207e183c04b821308863f6430892fb20ae413c77b9485104620a442688ad11c652a464587110c62186c7da40c580da125475c848f0dda39147bc80b109de139c076810709023bdc026904f0a4e083c10986891fb232040fd9485104220d40d980c48a4f00d498c8448892b042411c80b4888b06cc57e443f961e12ac588406d9c8a10fc82985271d7201b48238445016212545b984c917110d86303938480db149c75c8e450066414c0588f79044210fc0368361020e3bdc446882f0b674394a59443f8a4e3ae421f90528a4f414c2d981090206411c77b8e451ef2149c10782151fb201dc95c80b720aa011c457903e8b67414c05a8f79045a3f641078e450a4e00d482389d51096214c87888270b663bdc026836b20aa1b9c277840723b116ce05a820f1ef2275442590f1221208b47ec8c7520aa00247da45838dc24742298c6c52619149e7bc8e4513aa2154471904f29063ed2274cf791d7239140198613080e025c221cf791c8a083c10992bf1fb2415497d8c811dee1b0c82786050c3252148ae862e887f3de41108e450066101c21f9047209e11244298831111a3bdc63a90550d8a4bd221fcf7904421824722803301fa111404f882f21ca38321cfc0ff208d025e247904f0892025c429417788160f5a088c40b0886180c875406d8d86391424a90470dce41540368481050213a2036c635209e18642ff8e45016236d46dc8f7904422754926950125ea212c42988550b5210fc975855d0812238447188e711d61a6434e862d0fa61cd43ac887b073e14cc2c1811100da05da24ac0fd088a07f41408a7e891f01bc03588651fb10d86277904701fa111454184c914fd0d3630991c283fb104482740b181620a040fe80b10212411c0818b871b6e36ec5d384bf095a2de45c9919f0b1216742cf834d04720cbc212434da0a61eb424a41fd83fa02c4293834d09ca136c0838ef706c245ec5208ba886c32e4c59683610182271c57d434d81620a045c38eb9208e11148298443207e184c0fe80b1174e12b45c9827b257e0d320fec1fd050202c20fece4516f23ae45c380b10a4e0c045d384bf208e139c240827b162a123c044865b20a607ec34391d10c66415407681071dee01346408fd9049607f20fdd2d70ebd02c62d9827d0b66298c72280b1047203ec75c40b18b66298c5d385310a4e0c043e78eb9045a02c204bc83101f6025a058ce451fb2414c1078f79047a275439f884b10a641548788c1303f601a403880b11dee011c249903f189e411a446c06b01de025a3c2c93f0f09220e8618a6090cb4bec77b4845892647a23e7c0fb1c891ee654e81ef1535149e3dc82810a4d1ee62d9827d0a4d1dae9788b71071a2d32323c58d0b160ed432347478e8e2c8c1c08b208ec31d841c1839116e11d86591838716691d7ea4f904e8e8f0e0c1c48b4c8c8f46fc3ea45878c8e1a443498b288a4f161c5c3874716d21d7ca6a8b57070240cc1da852717591d7e5b48ba7165a1d7c13d8b148ebf083c0f7865b1fb24de48294747974e2e1c53184c7208e13bc526856d16d20bec17e8b5716865264432473f8472414c362904e86c31cfc35e90550e8e1a4c1b04747995e1a5461b453189d6411c2988c9b151212bc654473f9952330c35e90550d2e30c2298c4eb208e4ce42984715a7e22ac232ecafd15fe18a4579464797662cd434a8b9a8c4f4b0c7bc45b984263ae22dac29d15f516ce58a8b8714c602d40468eb88b0f2bec2c0c29d1751123e344848f20a514c654084eb192a12ec82344f78b6a517a26cc1cb2231123e2478cc1185e327a24acbab278e2e1a247c48f180e195c600448f8cb2197464d43a19e0e3cac1108e7086c31a44614435d8ba625d21abc4d708625024888434d8d0e)) (q (ReplayFast.packedGroup 6 0x27e2021c00f0022010c368809d94ea01560e18a2e808741244698f7100861b5450a810518ea124c5459036808719ac1378fd10c6e29ec122904b1c7a0274519843d18ea4102008c00f00223bcc7e99049048601444c780430daa33345158be50ec609bc3d684690169010e02a8a7a8023003c008804f00861b4430d85ff00aa0a0c53d820f12de27541e288552936238c1128763146618bc9308a850117101c2774055847e09bc17280b5293608943b1913a8087234c7e88ef115063dc2008ce3d0c36261c71090091bf1003e062827d0086003c824801120262ae413b8eb300aa272c5e98fbb1b5e36b45128cf50316178c37886c31ee6263c01d8e3f01f635cc203840f2072118400583eb0b7a0e7a02ac66b14a630eca7a808b0f222c9a008cef31d6609f433582770d863dcc4c7803b1c7e03bc5298d73111a10443739042801f09dc13e80c500861b0c0a08ab90de2404c180818b0c66178c03e90cd1572289433581c7178a2adc7b3861b131e29cc02787b5127a015419683330eda2f4c7dd848f01f639ec67e8d0119fe00d42d185a50a1652a4425885110a6215488488771082238c0f4800f03ca075c16f82e10bba0a2c209840f0812016c00888db0c5a05c442388cf02560632285c2ad056a0adc7388eb70a2e49a2247c98f156e142c11080331a9235cc2d18407081e3db423083eb001616f4247450b931e2adc73d8cff006a168c6b98407081e3ab423083eb125e144c28583a11d360b640b6816714950506021827d0cd609dc3618bc5131e29cc0a086e7108a2a042088d73006a00cc73d4141927e01447b3888d0c6a1f3c27440c58952010e13e866b04ee1b0c05a843d018a21f45128177219e1e44378804708d213543e68c3b0282273444a89e10d36010c778469b849a09448188db119e9050653c8df904a230ea062c27d0cd61b0c0628277028241247e98ef30c36090c86e8a5310c2226c34d86e7208603dc71f469ba092186c36190510c721a6c3e7c7b3187905064e286e704fa19ac13b86c311821f3c0a088cb01ee294a4e2c27d016a09dc41789c5285230f2545c43d09da27e620389f894a7002c5294a859f9e3bbc7b78a83a98e212c4ea4a8195023abc0778eee950303f407b8e6694ff28cc77782431f9d29ee0058b2e94f3261c0bb8e4094ef042413184930f9929d60058a6494e7382c1108dec8f6b18d43da824f09d102be10780ae87df013c1f7495d92ba399c07a8dec94e328fc3d64a6f849e09347b38ab9127d29b60808dec8f63162c3d84a3f8b1646f251ec00b155d0b1e00582c6947716348f141a182a6068251bc00b0a4d28ce2e78a2f80162e9a516c3b517a528ae4f9822494531c643c8947e818b02d421e91f3130e011c0624a2380162cb2034c00b00d12886005862c8edb401475182211ebd094e7d9876d1f52094c7704a15942a4124363904a942b1b2c368905093e7200c3ff87f91989278e7d68fcf048a411236ac6d520861b4482046d58daa1b5c82449e19ad235246d08da90087103c021466383b2278426584b50cc61fd465648af9c4222bc72049c5905e30ea062c8d30dc227144c7861b081e03124f0cc5910021fd464649cf9eea08547ea49cda0763eac1288eec939741447d8824f205d272639f8fac8283050470549c5905a40e24b8c9c5206e104471c4247848e25c24e2c40b081a38f24c7c5ff0c0a3dca469c8d32091232e37088cb298a25bc12186051c4203dc2088d78848f091c77082411dc5091e12682471f41261e7058e3f028308547104115822a05a40a049719dd63ea41218fca92df3d3c7a282431dad25b63e7904292c703d407c800292c33f2c7b58215205d257607880fb1bf1251e75a8e8d048a3a4a3b6d0bb0ed924fe7798e6704423b5a49ecf6b205e241e1108eaa911b223444a822120a2094477948fb8fa251a4a3d46e18dc23ec2469cf71042a3f42465c8c11de51a1e64986870fca323a460ced7042a3b8a1e2c605078a1122457c2451c35228e45788a31f6609047ea48af9f9640c41228fa89147093c1248fa0912b3dd41288ed691273a341108f44911b3ad41288e66895308f42544865a08621167b782211d5d20be4178fb31f42092c770482f905e288c1228ef4905f3f541288ee2905b3db410a8fcc8f9f3f3c10a8f6e8e7f41141288eee8dc33d1410a8fa08d3b0704559468799263232331ccb10ff632aa316c62d10021fc45db462d97521fac5d645278a4e20043fa8baa840f083c103461fa0023dbc15a8f268c0f222c0d04225844a32fc3fd8cca8a4f2ea43fd8bb489d318744b0448f94c64714534422590020892221c5410b321f421f7c03300c10e7e1cf8ba9176e1f8c5da439fa92a498a02ac07d04ca0152163cbaf10022e9a0fec635119507ee5498a890fe62a42004d0f1001107660588a9710022a32058c7f50ff62a2a021c60f00860f5ca1d81d6813f2e542588ba6813b182497b89d48133101c1f7406980d23912036c63d0dc608bc12e937914061da43b786b90d0901a67bc806900da3ed404e904701323f6404f8eb9042607f4827409f809e00d421e8471207e183c20683d7116620a40808060813301a405892fb04ba07e477b80991d7102767bc806900da10f4231846b207e3ae4307809d1fb2084c0fd924125f90276034806d08d63ae497d80991ded) (q (ReplayFast.packedGroup 6 0x70455847f39e8e3ee41108e8e8dab0bf436a800b05d2332458a46d58daa002c0e082fd15650b46168914c8dab232c17487f3001620bc5e98975053a2ba436a800b15d60db4578895f04fe2bf2417c7f30abe232c17481c1038624f4180837b11f6245400587f3068e0be43a38c87223e20ba48ac1530e6e16c448a8c7b14c1245600587370b62321c595800b0e6e16c44af827f173d23ee17488cb0abe1fcc0e0893d06020dec0058a4d153a245447d8aa0922b0e0c00581c1149a1d6c3f985ab0abe0d1c39b89150b621c0c555895f155e361455494d1128d257e39b83830f0d251e9ba92ed154e2264552493d80160d1c49e8297190e0be45b38b4d0e8e049249eca9b06da2a8a47dd4ad04fe203a465c74b1196034c46dc2fd1499232e1da819d033e16842a79102915f002c0d98b009147002c5d548959752224e0d98afe911b0e0c1e442e985fa0ba243bc00b17fd214640789c6908f4acc67b854f11f50ba6107837b05d242844ba42e9841e0ba41bd484597d212dc5cb484197f22aa2322c64515e920c606a89290a9a067a417cb4d146a2d5227bc7e109ed1fe60058bb48f9f002c5cc47b580162ec23c8c00b16011e1613f837a8edb097c141473f80162d7c8618b548daf18a45a746d585f22bba368c00b15f11b3e0058a588d37002c527468780162bca221c00b14b510ae21584428ce304241414669957249ca332c5c327d1198e9338d128c8b0a4457946338d222aa22eec00b07260e3457744f78cae13da1f1c91f0db906e61f181b88bab1d6439a87851409173e0058aab2a4e2a8a285c39315d513a66f38df3042a37a224ac00b092a2c92254cb31176e1a5c5cb449580162e045be8b7f13162dda248c0f7090a297a247cf8720f2088475f442b885608541098eca8827104c73580fd1dfd110e7fa8e9d04423d62215cf9504363a1a209c0f701de3b0a034c00f00d108be4b8822e878b002c5bd43a1833e2f4a125cf751dae092c7a7439f84963f3219acee304263b5a112c2251bd9027601b8c8a801f027400782c68667002c4d24239847203fc53642e580162eba163c2c70517002c3ff8803175109b60058ba884a73f3478985011fad08e675780fb1c7508be8208e3b081e40d2112ce210426382a0f4ce8d1d6237b43458eac838f3f441098f70801f1b8c00740b9879e0f4421540b3a5f631e432181cd1c9a4a7ca3480b8813b003c05981cd0c86288411792fb18f2110c2e581c7013a02e412c876f28d22f9440a8a030a76152c7268a2b0b7e231c309842709ce27241128c7d145d071e140800f016608bc51081c70506096404e41c78166003c97d8c79045e288432181cd0dda0b1413b8a25187623ec25089c90a76152c72693a90cc5063632193790ed2280a0b8c49d18ae0ffc90340b381660a0413d827517ca19ac4178103020e0a840c68d2a816702cc51580b303d20a0c5f2882f0472251c0b888a304a6110c007876312721a04338867f0a761cf43a084eb09de4a940e38ccf26fe124496d91d2838f071c07d88ae847307a4059800f04720a0a0b8c00f1ade278c07f817083d302cc0f4825f013a094e0598ccc844b1b5c367904a83f7043c63f8cfe83d309b40598a2d1999071e5488801151102ce0078277016609f433586ed1a56071c4a385cf01fe07660058a62838f30f461d81c7058902ce13e800f0dda09dc05989e319da076408088ae816730f461d867701660b120f2cf711d62084c7e841e39ed63f2c1098eaa83af11ac24a41c793b220044ee418d8d9e28ca0b8c1710cfe19140fd87f9151905c60b887f910061fbc546895f1f822a3a0b8c1fb151225947e08a948283088475c412b8016297204ed0af1455026e0098ae6801f003c034405d8cca1754334404384a218d427440118a9e50fa007c00f1f620044021827b112619aa008c00f194a004451780430212173c7d64043801e0044652809c8023003c7d8827d0cd6224c13e82770502003c7d78d6b1ad202d40088a2502ee01dc867887d0de228a402384df08d230ec7d58e1b19ea103c1298686802309f433586e1001f003c076828104ea09ec00880430daa2854084810725724ab450a8c3f144a19ac5e2893f0da201446d68eb31ee638fc0198be514de24f41968cf50eda333451589c70b7a25d40b182fd00ba339441183a1109a4fb2021c011001e09ec3358281145e010c04d81070b9e219204dc00f0022010c140827504f603b453d866b178a2234537864925724ab449e801501020cd44c7866b156e28940958dad1d6638fc50180331ae6101c208840f2086026c81c412b931e19ac55b8a2514e604ac11080331a9235cc50184070822103c422809b1ed904ae4c7866b156e289467f8e7b140600d46b984070822103c4228ead013711841f686550449010e140827514f628bc081810902ee173c39f4011801e004436a81090951004600784a9050209d453d8103021229fa007c011001e010c36a8a150136078c4ce409b942a0974141820f02ee1b5409590491d663bcc7b9898f00764bcc4298831104e026c71f412b942a0974141820f02ee1b543688ef11d623dc4a59803b10a620c44138e3d013701ac07794850136101c21e84ee8023004425440c58ec64982021c00f01390046008800f00863dcc04e86d5142a04142498c75212e40e4276843d041e) (ReplayFast.packedGroup 6 0x6ec556804b165a09d4526404b809606ec0058ba9145e0a2c0928b8706e62c5432d836f16d2269c4d18347055a0e0c0f783c9113a227c4508889111e21bc47283130452089c044809302aa1cfc39b814f09e60a2440894a882ab055412b4125809606ec1b78333024a095c3b1880510ae1aa49884257809606ec1b7800b04ab2da41a38bad070e2ea431681ac824b0bf4526827500960dcc141800b037628bc511812517520a2c2da804b0376002c1b98b1506de2da41458ba907060be4168873f16f21cdc86a92ca824b002c02581bb155a0d1c1b98b1506de2da45118495175a1d8c0f783830b7e0ccc3bc8975024a0554087873f0292173c5c9869506322de42708291173a13c42ad853306260a2c965889d04aa3fa41748fda84ab170c438825504ae0b8424145338096002c0dd834706de17f45b443198376012c511800b17261a542e1814906e62c541b78b6903de0e0c1a3856509660fd436a83130af20c642bd857f0a6515e62e185790afa14ce24388c3119214cc43a82e104a91b56005804b03760d1c1b78b69144617f61c190a3113e0a2c1e445cf8862135c936911102f605e4641802e892b0e0c638448986fe21b43a3439b8aaa158455540bd817a4ffa0ddc2fd0382070c00581bb04ea291a1bdc75d0b9d06ee17e81ba86db18a42648c5e85d31f2c7f641bb80960dcc1b7834712ea002c0e08a4d15362a8c54e896707062ac42af880103762a841e4889d1142229444787d311ca21e4465927722b2174455a82e91226201442b8aa926ea2a9a174c975147a17f438a84b7108220920ddc04b00162ac41b78aa3153a0e0c1b98a9b0f720d1c0af81bb290e2ad43ae8735073605bc0cc80bb01aa0db455441bb82be012c1b7800b15460dcc54d8a3d0376055455a41bb8eba0e0c34991b3129a2544851887326ba095c0b791fa835310c426b93e324da311a092c7630b9a43844238cf7040a02043ce89a08097012c45182e9024a012c3df4125809622bc025800b14720ba402587f9035205f409283472a4a0b4464394b1112e450424a80bb0f9e0dfc24441a98016012c1bd81a90386290a092c00b0d3a012e174812509ee0494025800b1809012e005812500961b54107837b0ba606ea025c12505d219341a3800b00962ea23bcc00b13511cfe0058b5683771f941a3880b16ad04961748125037624522eec00b16050d660d98ae8837706cc0dd87e3024a002c1a38aff05f2177466342d3801606cc57841bb92ea0496174835903760b4c00587fb068e0b448a085d3190e2e041bf8b5f176e2e942ae812485a70d6417488fa83770d6417482d30f0a29f40dd8b7086b30bf452687e105d20d1c1ac82d12282225c5e085d306fe321c00587590b5612542ae873f18aa12c45cb90c317211cfe005873f16b50d663f0800b0fc60d1c0e0917d0ba60d643bc8aa08fc31e1400582d3038629623ddc00b0de7070455142d385a60ba43dd800b12790b4e16987bb17a50b4e3dd83870fc20c041a3888305d2054c37982d30b1a251e8c3825f0331220e0e1800b1106299a3c2c785035123ee00587868fc329343ddc1a904fe2fda2c0cea104423d721b6c6972262282a0d4c36d11460ba41b681a909ef002c5d641a986da13dc17481a90ace002c2c0456780162bea27bc36d145e159c0a9836d0f761f842b3836d068e002c1c38ba9231e430c4a68b9d0c160b4c27b85bb170d1f8636a820f264e0dea3ddc36d14460e4434987e10eb20d1c48887ba8de70be416983b914351b5600586d48acf0db417483470352002c2b38b691016174c5ab456786da002c5568a2f05d206a43ac8347070e2ea42b390c324ee4eac5ce894d16f2182c14884f7170d0db6379836d115d1bce174836d0de61efe0058bb88de70db43da86f30f7e0db447d836d068e0ba40d487f90e6a002c54c8b3291f7002c5e08b6e8f7f0ba40d4836d00161bcc3fc927712a621e464382d1174630445bf46f386da002c34e45cf894e457a1e1c00b15f90db61e182f906d90f0e446836d07860be42e7464596da174c57f45cf801607044ba85d315450f0e322836d05f20d1c3ac83870382002c18085ab15621cd42af87bf0786173a322c36d05d2002c0e082f915690db617481a90c8a23ec1b6894716b10db6005836d0bba1bcc5ad829d15dd1bce3ac834712221bca1b6c965001616ac4a38b4d16b60db45848659140e0b445a749478eb2251a4b2c7590016251c0e08aa0928f0d1c379838d122123ee00582e911f62eca49ec1c314d523ee00582e90c8a2dc41b68b1d0cb216ac5db8915140e2e04168878783822ad2322c2e911f6191444682e5001606cc57e8387068e430c6438b9e8c8b0ba40d488fb05d21e1c1c385ab03661d6c005834715de2bfc39c855f21861efc1e186451b251e1e1c3834700161e1c5ad873f0382321c5504787870e16ac3ad83010016070439c88910f7e25343058dc30b9e1e1c1688b7c8b9f002c1a38ab1154a209414885ce922b002c0d98b0291f7002c0e082fd1569232e2bb857526b91b565b4836d16290ba6174800b0daa2ea2446c00b03822aba174c00b0daa0ba40e18a6685d31b543fc800b05d22c64465852711f6224c1b685ab00160d1c1688b7d122a23cc453800b16da2234598491599c609fc17248fb8daa002c465914f1125232e00586d5105f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360c00581b3178225ea032c6570057002c4d940218cae002c4d989bd0602195c2fc800b0bea00ac00c8027039e00841a789890d560bd4144806506a6022414387cb076a401c7d2838513091aae4de833313121aac00589b70e3226ba355c00b07020e1c4db82f51319195e4de8657001607340e786ab135626dc4c8817d0ed235c41a28347074a0ea44c6860d13091aae4c485f30cae002c4db8683870e06b232bc00b13561a0c32b85bd0be617e41998989137a0d242af800b05ea26341c082870382070c4b3895702a615ac1e488a112ca15ec25b89950a66266a32bc00b039a073c32b83330be6157c2fc86ab07a2287c0d989c105ea2d641c0866a8d5726241a4800b137a0bd437f86ab133d1bfe005802b0032009c010838100c91aae38882f50666157c2fc81c1079232dc9f2889f12d618a4468815313d64f249af4683801607340e78657932231944de41ef83de0d2c7ec45f9866620042f9c00b135d0bd63a181cf0766057c17a45e799a60d622c5c6ed047906b63f583490359154e4fa8f431e2114c66598358882f178494943d180162d121e7c58b24e90e660058b1e86f71da4a3d4351864e4e3437f87ae82cb3fcc82740b9801e40ca053c00b1685019e10e8f54805b2cdc59c8b3b0eba0e643f6402996b62db44488bb6804703940ac401b8016154c033801b0b7a545c4938165079e25fc50b8993082e24a401689990ef2265c48a85a911ce1f4c93b85311371006e20b80290046545c493801a8053002c01183cf02ca0f44a1986ab06a2545c068897e8047002c2f38417005a008c2f98683135a26d44cc8657101e00a2016c0670fc20592014d517124e4b7c84540238ef2019ca8f85f8803734b40b2801b005a00a401180d50f06270a033c0a70ef220444938165003600b40148023001626e44d880670e6a157c2d381c30382256c4b480d506a2535444b80b90ed60dec4c94811924e006c01680290046002c03389a90b4e029c298c9b10abe05941e883cf0386256c49480d5143a23bc25289ad1022265c3478530924f274c3bc49158aba4a621e3c3c7001d20ae0c88a30847b08f469383588cd70d243888cb6891b157c6cf443f8e6a43221acc00b087e2a6c55f8359105612345848389070246b2246c3591056174ca6a8b04887f10fc58e8359071a0e4c1c38b0915d2174c585443fa66e0d641bf882b2282453c5824359962a2c6449e8359161612340d98ae912de428458b4359891a20ac4c1898106020a441ac8b0903661cdc574896f162e10fc0e085b11536245413c892713f636141dc443f83662ba44b78b1706022c6c21f893c86b312340e08a9b0cd60d6221fc82b122650a421f466b92de2c5c3358b1b290e24f2335c66b069e0f2444f860b17e20be4583496f905612dc26184c916222c3c5fc8b0c891b07042468b1d28ce2c1c54d81b315d20a5c5858b190abe25bc17d8b0892df0d2433582870792259644e88a5111e21e42e885770aea0c5a49ec93d105512361ac87b3091a20aa49ec48d06b120ae4158b148f871f0c0ca9176924f2c444c084b9096210fc528919d161924560058b129213002c3da835f168923ee517865b1191231e98d88c71f3208647ae48c78422087c7fc44ad918e232425688cb80162e4a464c00b170d231e25b84c300162e0a30bc00b16c20d2459d43e78e420f9c30b48c380162db2457c5bd2739228e00589a50386255a441c00b135521d65a2834916d521ce3b1880c8d931b14364907c90df028c21a8c3890db33e46a2485ba682359242bc2191da9213e4278e6304463b6a427c21f043a39a2389c70b0e262d1a423c07d144a43342d1484189ea16ec05493d6824b049435d483f96762d1424a8b469023338c94d8b72901716eca7047ed966e277c5a247e58bc608323f1cc4302ca136c6b747e189b627a2152d489124e0a923dcc5bd27291e9e0058b4a8f0b002c52b477380162a820d8c00b14cd06960d281b089b3136410645078e26141a38cd36317e1181e303854d08022422303c8c7094a167c30346fd8b5248a21a9c28706a6402a36ac8630fb51aa6007904e8cf7003c80583db1e5d0ffe007900a8477127c25083ff047519ce5968693174d06c60d88ba68cd339348db462d8dfa4e2a2fec4b7099e297a2dacf6b056a3ffa2bdc4c90ea90a6e025829a88ef1a4491c43118a9623e205ac20f016907564069084837753e40dd409582fa054c04a41bb8ada06ec26f85bb07ba22640ea847723ea19ec188455ba29a04c4691815325c617642ad45798512203c03444f389e639522b2c8431061156e017914b1b9914ce06a94008a634b7424a450982a606649a290ca832f13d40cb44f1875a13c2279c68f092913c64df86692991125e281884683bb1b340ee44958ffa45ba241c7ef153105160a28718861b012c186412d809604b21bec7ed29dd0de600593e086ef03b4526437580161d821b9c5ff0a610dbe6c4809a869b012c17f40a78016029a19ec04b222d0c66025867285d3012c1bb42e18096391a16cc04b05b10b46025837c8523012c1ba428980960de212bc471069908a6012883e844f002c52041d593e21e9a0ddc9f1109d05160a28d2e819f0ebc06741558ab214220a7c7730679049615481d48127151424b40898692216a007c7dd001d012e17e800b03762ab49928d050016) (ReplayFast.packedGroup 6 0x265c32d800b1049120e2418f5504423a62241c21504363a0a1e6c131005d0e5e7de8f4b056e3e9a0d7c1b3031e002c5d481af14c60a0411340a78096029c1cb800b00962d1a1ccc3cd0d2225444629150872f012c1cb87a70e6a002c1a381c314aa17541e8848304ea0e622eac04b0016070c1408a54872f0e5c005804b0382070c2ea8a5513970a5c4e543978366012c1cb4aaf80162ce2553c00b16d12a6e4458dcd005d140e28194c8829f053c5014a9980162eac1a78b6892b7002c4ad48ef8c9208221d2c8ef15510d066b88341074a321254bc17d0752464254aca93172612cc5bc4a93899212dc5ba4a91975a1a445c94a75911606624c1c5eb0866260a3c3c7871759277e0e08aa493870704511495b86c60d2c5b74841801e36da301c60308161864a1e4771842638a226ed3dd124d0e4e2dd92ef09ba10c493686a50b921dc44ad884127f906b61a3835b150901961d7866280ab002c02a8a2f13be29d40d6806503820bf455741ad80160e1c1c6839107262dac5ac8b2f251a2bf2032ca2f001607045578a2f07a2002c5d789df03662bf403285d3035a2daa032c00b00aa28bc0d98afd175e0f444ef87f114ea220c5ac8065165e270c4a788e514022e7c4eec993012a0ee2107c20f13b9114e1078452951f083c6a14929841e24a21bdc20f06f519c6107867089e3083c27848af841e44b2423c20f108d0d6645783588f731ee41ac49af935e0d62546cc7706b12a2e10791c08edb083c3b64497841e125a3a9c20f0ea5026e107809a831b083c0c64a77841e29da062c0c506b12a2610791ae8b07083c2c14a87841e35f2099c13306b1044e089835886ab083c1aa4815841e2052542d26106b12a0e10794269503083c6bf4a7f841e318a1ddc20f07750dbe107836e94fb083c6ba4a79841e319a539c20f2711061e1078186801b083c0064a03841e280a537d3d906b129b61078cea8453083c1144a65841e3382419c20f1065294610790b490fb083c43e4a4f841e404a3e6c20f0f99151e10785469497083c5df4a43841e4742186c20f06190a7e107829e90d7083c435432f841e0cba520c20f212d28e695d835885d3083c1744a33841e52ea516ca8706b1140e10785029457083ca3f4a29841e51ea512c20f2919287e1078a24943b49241ac4a1b841e4de22f2c20f0bc917a610785e8814302841ac46798cf20d6250bc20f25b1285610792d49427083c9564a05841e4aca4fdc20f257127e61078ab893eb083c8f949f1841e462a0c5c20f031522a6454835893df083c86649eba17e0d624b4c96906b108de11b835886e30dc41ac4235846a0d62119c23306b102b60568358845b08b41ac422b84560d624f4c20f215502960528358840b083c1024283841e0a0a13fc27f06b109f613e835884e709cc1ac427184e20d62344c20f0d1102de10780b68417083c1054209841e082233fc67f06b11a16107868485a3083c1684291841e0a4213dc27b06b109be137835883ff07fc1ac420184020d624f1cca106b11a063408358815702ac1ac49e186962daa4efc00b176527768d785df19ca16ec84d49d982ce3caa4e9c10324e527360078fd89357002c4e28bb315fa006e00d82fd07a1006e17d82ad00162e9c5d7855f02a626ac3ee8b5900aa29948a78297165e307c5b588750cd60a1c5cf856b13264b8c8a187cb07b604c400d89e7139709ec14849c98ab219aa4e2c7b31019270e39c800b112227b45b58897172901960058bc12a4a2dac43a8064938352dc01749b98a422e7c5d0862916ed26de5b4828716ad114e2298d66936b295c1438a58936702a44bf4009a21200224d8c00f20a51f0e99881da8037006c3e14841803621023dcc01b0f71181e00d8606935f006c8ab40db8036036a334c01b0cd1142600d8508812b006c04a45cf8036173a0d4c01b0351198e00d86628373006c0dc4171803605c24d6c01b253d0d5e00d8356817f006c05f4173803605ca3abc01b0ead26a600d8c208757006c1d549a58036317242ec01b10b9268600d8c089333006ca6d40cf8036033a4cbc01b188d264e00d89fa931f006c8b34091803602424c6c01b272d222e00d888a9317006c5f34989803636f233ac01b0ce9261600d8a128143006c050415b8036056a4c1c01b2369260600d912a92ff006c8bb497b80364a02358c01b0d6125c600d916a92df006c726477180361dc24b5c01b215925a600d90a88bf7006c2fd402f803600ba4b2c0d516a5256e00d84e30b7613d4a054581aa52514410a85808b7316e47ec8ea1043a3d72322c64516b521964328f9104223fba432c21f04323d52355c8650d56087c1118e80927b04ec09f804929f924a695c823c924f002c57a482b8c9a0502408c1b30da11fb640790ba8fc3499c2e982a718c91de67ce82131da5064e93989ef0326429a38cc00b16f11bfe7ac821d1d3916e637f82110b711bfe7bc82171d1505060a08f791d16088c7cc41418dfe050482946ff843e087476746ab9f1208747604657881e303a2fcc61b105517560058a9e870b3d6c7cb821b1d110d4e6a98d550b450bd67bd905f042a3f6a0b7c5ab0abe1752032c16f15c10086010800b0666070c140895680432624199806500420bd41af800b039a073c4d58991130a06cc4bd8c65136e18342e9898c85eb0ccc010800b1322)) (q (ReplayFast.packedGroup 6 0x1fa639a85a70fd248a20ecc1d914d52c669398bd2962f3e6c7fd82131da10ba617487d6962b3d4c10d8e8096274124345903880833dc481b904d1e520104a554b11821202d2586cb0d162234c415d8d4696230ac41578d28961f00d478c4b0d9b22352415a8d32948f0d3c52c47bd8016291a341c7df0e160f048bc4365949a0bf40058683005907660ec800b06ca0704523436580160764053836514d21a0e0b78a6686cb076434181b30d36174c0ec868303661a6c0a993270016295c1c687390d061da43f881d903661a6c0be83470f66294c30683c900aa227445287d310f21ef44f6868f14be0d9452e89151836110a341c6830d9d10fe995843e8d07002c053868314cd2c2e0d7869a8fe3002c3f88a6292b3002c4ac4af38dc6290255ac53f0a6a4fd2555c00b17192a7e0058aaa94ab0bfc1aec35d052127fe2cd854317a629340cc934700e62a224f2c21119e525b64f28f51043a25b24f2c1e3042e25b24c1c9830426085c78349839e26087478144cf8986133c52e496d83c63a541088e7c92c3002c5db493f9ac635942d146ff8dfe2dcc2658a5c8dff131425e8a5a85430a8437f821704223a1a319c63315690b26164938c92630b6474d802c923b3c1c0b38e0a92333c0410f8edc91b3499c06d897a8d731ae452148d38fb647c451448659efa3aec10e902e8bfb1b4c3668744897721942fe84bb172510ee06a85f10875230685389e5111521962fe8a6290af3e1c10f9078907f150c29f84fb15e5016629c853d00b10f461e8896086ab3b94460821f06a9200e4b685c18b82086410f8f528b833f9c1088f888b6f381c10c8e1286ab215c7724335866a17020f2c78d06a9019e0f28067042e16da3dbcff520a208447ca47459d96414410e8f948d2336b4688821d1ab517067328e630422399a2dbc2111d0514be50f8cf507e514ae43288d2889703c407d8dfc87e7287c51483f30409019e0338e988803213c49f43d187a208641088f7c87a33d4410f8fdc873b13ec06d43998956112a183c7f10b6d00b63948307005a0a041e84307801627fa016c74505fe002c5a1800b1232295401684c3099212dc59e8b3b17f22cfa016c00b005a2d2c0ba880302a6246452a85d900420c1c59f869101aa14cc47488ed03322cec46889210b1a166c2cf839d0b9e1a3c59e84a522a61004090875724562d02183c00b123229540168b4b052e2abc40185c107322c7c3a28b3707121a543db914d024220fc59e85a911b20c1c9ba855f168d0c1e21788e711e6222445f88a712620f24297852b060d20fe01084e1233a2d043f7c5550b4e2fa447488d127951ede34a8b3b073a12ce48e8925117e21e4613857319c50e76361883e805b200c005891914aa0e6458f81530e8a2cdc010839d12a2254c46288790d222cfc605802d096e2cf46e28be901762d04259919d16750e660058745166e2f045578a9f16961fbc448895310f20e6459f89ff0d23054c00585331686260c59d43999782002c3a28a9f1696246452a8b43005b1a44557800b166e1fbc448895310f21d743618021096e1edc5f48b3d168246740168b3b0ae60e6248cc00b12312a7e005914f13ff295448cc1c316851d1617d800b153e07045a141b989ea15a43a281b9123126b6965827e8a370f7444c89ff0a361c7421985fa930747f4010800b0386245452a8b3d01aa135c218815924da320c017494196f22e744a08baa8c071b3430147eb8bc6260a246c7e909191f861d687e08fcf0e049da443f8fd610fa398c7e718591b2636386c887cf19f41f344b389661cc2316c2ef0c59073e0e786fb0bf521762e4885c891312243b5417182e226b2114c4fb0451161e2c3805482e71d8c0b94b09a2ea295a583c475008e02ba582c00b16e92be60058b7c95e70164017450ba16e043c6d682151a910e3e005838f0a162cd21c7c38f0722177223cc68108f12ba631c807127dd2b9e5e58bd295cb05f41484ae385a209fa570c35b06962aba540ca81030d083e10780b4950316f4540492f8ad6538449788b095bf25bca344add856e37aa56cc5110e552b5e05387a10f36154a350cf5d1e2e0b047fe42cda3121bec16686a103352b4e053804b15a651f20e4cad715b20adc7e48ea91c6e07247d34ad99ffa3b4c7de81c91cc12b5e81282b721292b4e6b182b71bc52b2e6cd8d65056e379248dc4671235154e2a98f691596409a568d0691efe0b04798473b97821cea563cac71f1a3d8c15c8f0a958f2b1c80d82b51e6d2b3e7c78f39056a4072566cf8f210e0b0479c4acb85823c8a564d0631ef60adc8074ac7856e0b0478e4abf835e2bda55cc96f28c51e9e0058a948ceb06bc33a8a2f17b212c45ef46758f4e19d42598bd68f4f132425b8bd48ceb06bc5ee42f58bfe040420886d31ae505768f382fe823f047c0ae8bd2823f08d414882d10ed209d414081090206057402580210ca225d417d9153268e479c9a28675132e02a42df93f702fe047c1ab832306361e9c0d7800b15f62bac5778a9307120bd23d3c0550baa46da33ac4dd0cb6002c0d78afc8bab0b943ee829d135505760258021046a057405a85d504ee0a44168817d0b7e1e9c14f87cd008e19d23d3c2911b8a054c52645d5846a0574148823505062f04526415d8096008411a81030502056414892731b8a52c41d6815d00aa) (ReplayFast.packedGroup 6 0x29344ba831b1365074e053829f052202d44ba831b13a500063cb879b014e00346ee8ddb053e0ae43c7879d00020cbc0e940018f3a1e3c3cd87971bb6029c006829f057237742d1800108ba41d215cc3250521074e3cb879b20ea029c0069089053e02d4148831b2282396c084840f084a0e82000c1630f2e1e6c053878f1bb6377484481d103a610f46e8908108160f5c45988290002396a14fc29f0572408415a8f3e85730b0415b8f1e853f3e5c78682b91ec900363cd878f0f3a1e5c05385df05220a7c6cb8187001a10f4076835d167e0ca48be832f12ea058c1b48f9107ee3e0a1aec7970f3a1e3c3cd829f0bbe029c6cb800d01da061c21e804b079a0d7409f816308420da61c982b7203e0da480b4393a1120e4c83a435d8f2e1e741ae4441809605f4a3a94e113b510867c18f9101da012c21e835d027e058c1fbcc971c250d76a70834d86ba0d321e6c2910f3a177c3c780a70f361e5c14f8d97001a01140258021030e0d5c84d832f08ca05f4a3a89db233a0f347098f911f1210441d043cd814e1e6c3cb83cd050219d21e6d019056e42021d0c1af0d0d0a7e14880450bbe012c18a8399221a0c9418d850f22820cbc6df85451bb20a7c4358d251ba610a4677819108221a1a1ccc04b062a53848864393992e396a1b4cc971c61089e9c582fb221905d60d786d082c3058436986cd1f2905867c486c51f1503462b4851b07ba1082065c73700161f740658805044e157c0d98afd01a21a1c2648ce706da24ac49b85710ae616a42d388bf114e2bd4368856b02c22baca268af707ea39442bd814707a605b41d094fc82c3002c1c48c2707922bdc1ad8a6e81a3002c06588050fba089c0d98afd0abe1cdc1568175004215b40688aeb0712058436885bd233a0f3449385a9253636044748703117a53f43d7918307a619441cc8af682c3157c3888cb706b609ea068c97d12f21cdc11f816115ee12dc06889bb0da1034625b856d0abe03b439b82ad0042467449385a925363604217830f11ce23a438187070c4a22fc45e94fd07a60e6422686c50ca6121c245883707ee01ac06140cb80161f7406587831601032e39b82ad0042002c3ee835f05ae1c340688af110922bf42b394910abe16ac6488751125a24d4468887901961a1c25e84b115ea2bdc1c9920d102214e42a683690a0d032e010800b01962bd48ce8811247e4b82065c55f00164dd422093bd15ee20448c280ca90931b0c40743178016063c4d5880d038606c452b8737139621242218ce706da24ac2bb8575052e223c52c89b506920c5a424c7dd031e26ac407880d0386002c52b89cb0362157c0a9856d10920a5c99e8a5902420d249108a6129fa1c0c65b48498abe002c0a98a5713960a5c99e8a5902420d249108a6107ba0f24424812a93970e0414b86ce8af718a42b190d2830320344e5818106fe0f36407879d0ad61f741a3800b035e175457f85670abe0f34343926f124e534494d43cd868e15ec45083c883030dfc3ee80a7068e060400581af15fe159c368855f0e220bec65b8aee8303272c40640838302426c2d180830b0104d609a83cc8813002c387880117390e161c28409042608847fb4b5f85f629320ecc00b03b12d4e2a0814e94e70ecc5394ac7801606bc5638afe968702ac5e940938126066258dc5670986249a58ad25b10bd2c0e93389748dab0dfc36a8746958f029c581856724661b42539c15f2741262655881c117511c3e3878ba08fef002c5a147f380162e2a2e2c5c51e3a0aec7b145c585620abc78544bb801612ea274c5a3127e0b0469f42df8fee0b7c1108b14891f10ac1098ff705823c52215c409058239cc10a8e6e88133a7c10a8ecc85bf3a0476082151d2d09161c5800b03b2091407f810109d109161488bd315ca0b443b487970096174c17f918706363f1c3ce838b101a09dc5e5809306fe1b9421586ef0fba002c0ec80a7158e1fcc247816b08520d1c0e183c914461cfc5d68ba916f2227412282df0ac617142048e22829b0e2c16882910ed2012c04d80b5228a16fc40682770dca2f4c572814d17e6446c5e582fe87170a445e98ae5052e012c1c5479f8102435a1d0c5cb16361d8c13782750f3e29cc12d825904ba0e843ed479f84de0b5458d879f0f262622539c23d0a1629cc54449898ec600843d6861100d226245704b1b96360a441374b4b97522d1e0e181b0968b070c3c24b43835e029c2b386d115fe48845774b1b96362f040434b1b96860dc416a82ff163625d25a1c2d104dd2d068c38bd29077217c41d9316967f21f41bd814f863a0c8c194814e967b2a143408a3e96770a843658066931f3f5c1098eb692db0dfca378bc283c725b40f142b3931e382c70b82b31c11263e4c78e35057a38aa4c7c2af056e390a3bcc7791ff91eae3d787ab131e203259cc7030cf10d960e18364945754440d547b786b600b210cc7b7139e086410f8f58930f1da451547758f161dd22dbc9870b6e087c1088e24966f1bbc37586aa966b3e3c10e8ec4928f054c4a34b2f9082358c10f8dde964f003c5934ab983422f4a1d0c54f0741080e0e6820315712cb67a3821f1f712c9e82986a9207e3ed497f8e44963f100c9a24b1d82fa2f4a1b2ca6906ca29aa4e7c9cf0f6d21964328907920e088c10f8e7c920f241c7b5482b901220aa58dcae509fd))) (q (q (ReplayFast.packedGroup 6 0x85472e42e984ce293402580b506e21cac2b58bd302a605f45e5888502d9099e11a800105a202d44ff8769228a117c86c8bd2845700040538e191c0a0b04730415d810600043bc414d933a067c1338cf08107020c11541298002029c6f2893f05823502041c08305220c340a6408385220534148831d0106096c13a8b188107287c148832b06520c74191804b00420b443d1908d02ba020c03b81110bc617ac2f8926923ca26948cb85cd0a9202dc86789d10a3204a20aec32b063a00042e58b530fa9020e14882d10f46287c19583290646012c0ae865524d208246728a2101050576148831d0b9a0e3c40d40838002029c9c883bd0105053e000804b046205748db414d829a00041748231144105361158001014e0c8c565855306560ca402582d107ee04fc27a85bd029e05344ba43f785f60c8c00080a70aa60484565832b06520c74025822b05fe450416881d304ea287c32a87f681d3000416880e90fed0f5e324866885d308ac02582ff063a0fdc1eb800104ba09dc1748ccc87ef0ca418e8b41063a00041408ccd23ce46da1ebc2d106560c7402583f70c861e9440a801507ae522c50143d78b960f5a1fbc2d1143e0cac194831d0002012c66c865519ca23bc17483d7999a0a040e943cd8002029c7548e8b056a39d21dec001014e36646b182b51a7d024e0498550875341941e09046874f411410f8f8a8727058410f86050726393c596907f161e3bf21c9c605043e1b3448c8e59009a03dc01a84110f850e16308834c86d32cec2dc435d804a287c1f989ef02fe168a1a6c6430d090d1635e82a10673002c2c343138696230a17ac6d716b10b1616288050f510b8ea608e0e85873a2c07d8e18853f002c3b5424590fe1542121ca15094107ce38e87210bf507c627a85bd0a5d07863e586bc80a7014c19c8472834f16842ca859b0b1a0cdc528409b841a1afc92240018002026a00dc1e101fe040456e8de680030004144801b0096069a0f0c0ff020237d20efc7c727a1026e000880f00022b8c5e9401b8002006c40481df01362f4a0efc0011012203c1d382888037000414481531bf62022000c00104de000414f800b06e2006c0a581c314b20e0c529414b954e0e0c511401b8486201414f800105ea091400d800b046a0dc43cb8777014e012c1a387dd0792227444f88a11112223c44088e505f60c5c5a589b70e7e269c4d18aa714460c4c17187371c3a28040ef81e103e607c46748529029646c44a091590c021c1c09083db11be0b0c01a803b1bd5090e14f824303b10bd6526829f800209ea12ac4b1157d09160058001035e2bec0e1827b0d35090e0e1800b00020dc412a421b8ac2157c55841d180161bcc5b44181824e14820a6c04b09fe0bfa065c80504ee0ef204dc0a7001606bc57780cb15fd00061488181013605340008797014e012c0e885350a86150429f858f0b3600146798d570332347410d810f06460c746b08d4d291606440248cd5084e3544207868683a3026c13a809b06ba026c13a809b05021e3c3ce930f101a07440258ae518ca0eb43f089bf0b4649cc24c927883a300044ba81810906026c3cd82810baa06bc32d86d309ba0b7c270800b0cb901e62e9804b00420c6c5a482a724e626cc03c843a83030a4404d814d00021e3c3ce8797020604240c0831b24e6047c15c804b0bbe0e6418a832f0a1e347c6a781910485060604d810303a201140c0804b004225d4a3a87c514e90606148809b03a2177c13a835d05020114084810301da05343c7879d0f2e012c01080a7296205ac0c0930f068a426c540811706ae4a3c33a8ac91db23d4c7c385f91e8d090e2a28d5919ae10a434384111aa9074608f800082d31e0c343409b82d21e3c14881d3063e27fc05a809b17a629341d493af24fa2f2a0b4c1690f3609120dbc2910636074a0b4c291063a074a0a6c7970f3605a40a6829e82d3000410a829102d206dc191810f057200043c7879d0f2e0a0408f930f065e0e620dbc169000206dc08480a70f2e08540e88243056e3fc47138feb05ea3e8a121c0a7042a07447e28e1f1f860bd47cf41b784ea05a4148879d00ee0c7450a854711a609020b4c2750f360a443cb80010442029c0db8323064a0c6c436842b069a0a040b441b78f361e5c0008221014e06dc121835d85221e3c3ce814f0b960906140880c836f33ec15b8d1680031e6c3c7879d0f2e029c1208369052200041918d9704ea0d740a7400185220da4053824100021e6c3cb838510da123c15b8fc7064a0c6c1a6828104ea05a631681190f1e1e74025816902d60bec406945d232a0a9c93c81b70fb50da612080010f361e5c14f435d9bb60adc6ca429f814e0a440e9831b063a090e7e382b707090906000879b048609140258a5504820606140818084830a448a082430f36000447a8f5704ea06bc3be82411e91090e148879b1f2200047428d5b1aba1e3c3ce814f063a08fc0e980ed22fa25d40b18e131e92013c58a81a283a72f4c8a08a4c801b090c32b40018f361e3c3ce8797001a00040538f971e1a356c6ae829f05720a44197831b0a463e0c28081af0da249cc081814c80031e5c3cd80a7001a0a7c15c878f0f3a00041608d3b1e7634f4148832f06363ccc0a68e030212040c2078425033a0e82000c0a70f2e1e6c006829f0002074c02580210522) (ReplayFast.packedGroup 6 0x68a063c0011c7e41240e98ef303e23acc035828101da1f2c8288251018e195c60784812072101c23084e6844f000400742158002074c77981f1047a3ec40288259205e0974828823f1d6601ac076883b260d031e0288251018d07c60008f73000238fc01a81d31de60134084904301da09d413d81f1142a41247d88fd30c36104414690dc841f28bc102c1b3038226ac51e41d380023dcc0e98e3f02063acc019810701da09ec4fc81f18002410c824909f082218146b98fb083a70004081823c839300044d841b782ea2f4a0d5c6e30dd61f420bac00109e105ae17c802c82bb00046b182111b6d053e00085c50c3d04a600086410c8618fc1a9812915824402094c00128a5049e0008f8f208e08447f6411f8002231c50a814080f3000400d80b50ea629b401c8bd30b9a01e4377852b100629342db84110202110c0dd90ed084a0bf48a98047028501e6000803917a61ea44638a21001e53244ad403984ee000400d8077151224c45368079016a21f401c84d50f9a2c6201cc001003602d403b89ef22522a24498887d142a29b403c86f1101200e417e90a1035503c6000877a8037000411e8277143e2adc078801b10ca047c5028205144a28a404081271056195455c92cc824f48244b6411f8036074a01cd2f90071006e000823d04ee047c102832d178a08242f189ef01e22adc5268bd305fa0eb4016882b056644a43d481f124761bbc59b842500361044221411f800208f4040807d15ce2932078c001126208f413b8a4d17a6054c17e82fb13e2429c53240e980021a4410f822319e5029e7cd821f2121024e00083c680f30bac19682ab0be2082a000c07914420002041c28117a501fe4bd819905e20ee203cc07f04fa01e203fc001058e0a041c54079858e0002025c4c7098a28ba000c00104f6024a000c079010600042c0807f023e048403c80f105a20a443b4809301060004053804b0f4a1e8442d897502d606bc0938ad301d209d414092c11e5a1df42f28b17220239fc18f83970392093c7bf4127825a047e14880930002012c8be89c70ba60bfc44b807901260a040db407f823e0a44094831b00f203c41688093014e1e943d0807f021649cc37681270c823cb49c0814f02b9049e148812905a20c943d087a50ed2049a03fc2d1052204a419287a10f4a1da4093809305a203c43d08a2700fe4a1406a80d7052204a418d8079010600040538ad10d422c5c0d782490ef904a61688ad7023f000403c80830b0101e60948079010600041078175023e3fe2107c00100f204a408f8f9882eb000403c812901e229fc053804b042a3d0416082b52126408c1668c85025b0bec4ba412980f203c453e82d105221da4041804b004200042ef8045150226042c285911b1e378410a893e80f303c416880930002029c02587a100f204b456582810bca089a03cc12905220b4456b87a10f4a3ddc0788a7f0126029c03c814f835e05d43888f0482530b4414887a50f422b5c7bb8adb014e000411580f114fe024c83b8109159a01e4212840d0741049e00080a70252083c2d140f185a20a443b48001014e16fc078812708be1e840a78ad7057204a4239820f89d2378a0a7c0f1024e11c416887a10126028c05485bf05221da400080a70bbe0e642208acb08e5049e04980f1014602a416885bf05221da402580210002029c8a28703020608dc4ba898b046208d40d7816d268e111c2b3856b0ada0d5c0a78175041e1a1c2ee8127157e2bfc25887e8846f222c6e24235800203c4049804b05a20a443b48103021202a42df8021014e262ca5881af0ace08c41de8acf02da0d5c2b5856d02ea083c343812704a908c6148809301e2012c16887690002451408194b1014616fc01081210bbe083c1f3871d026a14644e885910b3e2c7c4d4420f852200043fb8231158d076609d880b028503c6025809305220b4407882350002020c2c086770cde19f410781d8846b16fc3b480210e120124a458356841f09d404941d985a2000404185810f42216c148804b004206dc4e3823115be25bc56991c70c422b144ba41b78106000435e8339162d03c61688001010616043d0815d0cee19bc33e885b0b7e0a443b4804b0042029c56b8325063613a4334843108ae116c02a8acd084a1e9a049c001014e0d1c04981b701e208dc11a8bd305121b3c0d894ad00161e1453183810abe32dc381871128ee2982078c09301e106de04981d881e308d41484093841e020c00082c30126160407882d1041e000405387a1036e4d2a078c083000203ec3b84093841e0004161823701260a243bb82e901e203fc07d89491cba37fc18685b312190c3611b80011cba18240418e290c6e0a64330843d18ea397c3628e5685d308dc00082c3010637dc7508ecf01ea040431b86091cda3b144ea8855103a0a64330843d18ea3b443628ec884cf070c553409397a617345268153041e000416180a700960c040e98371138e174c5e0817d06360c841338d1926960f3439586f715b2145c0494267846e020c00080fb1c52397479085b310cd08d600081d9138e2c2a107c20f052208d2107ca4d0002012c13382e917a6074c2e68153138e174c5e0817d0642076418685df041e0dc439586f70ad616ec049430d86420c6c0418001014e012c9a3816d29d637442b58acf0e5604041b88e291c32)) (q (ReplayFast.packedGroup 6 0x4b4a6483b32376057c5399267106217b4092405984ea00fe00087632852008c14183b1282a0bec515402380021a0411e80ab11b6000406f876313c650a401f8059018e008c340823d015a02940558021041e29345e9807f12f62364933802d01ca12ec87491ed01c5037e06f803e80bb000402e85b51e4903860558a4c80bb017478482b11ec1017615d8ca6807f000401f80c5144100fe00086810bce031402c80c7004608f4055843d0eee00fc526812317a6068400580e10ec100fe000868100b2031c011823d015610f43bb818b139a3d7478b8ff9007e1824149885310aa304c40e805d0d8612ec09e846509da3d347f1418b80021ddc0c58f2f00123de414c803f121a439489c418b82460c140bfc2670d9d048e0008f311efe3f7c819812320cd01660008681047a02ac526800100b20314063826f28d5050e5118a53001612e4594413d80023fb48238f8f2106048c79c405980020164340823d0156236a06fc27d101901660008681047a2d0c000827d018e008c340823d101a000405280ad0042222c0558763076600b44f1948921c60bfc4d7820f02da4cf402c80df0976038e276814e818f000434080c70a620b2c6b8817d01c5048e65a8292821b100c31140e78dca09840f040c78ed21a042df80e709f605fc8888001047a02ac0638bd281cf0004298805701cd01ce0008f290da6002202bc0010ed205f41a0402380021a0411e8023021a015c84c80730a6205f46b882fb059d01ce13e80010b7e015c3408351021a08f4011802d015a050c84c856b07ce00844d7948b0b9a02ac137800b00e6031417d83170e7e2a9c4db8a2301120d243e4884328ca279a039c0010016008402a880d0ec21ea43dc8069226a52741a48072823325bc3ec407f800241ac4a3880d1b0d015e000810d00461a0411e80ab02320b54451800113c61a043d486ef079e45a42988277285202b4052888b135e01fc0cd805707720be4179850f0279046616a80010d021ea443989e2821b0004073c68101c72d0c11e40c7803e031a011c001022e13ec340823d014a02ac0718763275e008c5e940c782b2031c93e4023803e09bc01140e380021a0411e80ab01c6046408b8d7117a6499c5af83b881c70004340823d01562f4c063c15904be499a039cb6d16462dc45b0890b0d9d014e302868c80a3069c029404380161d1a01ac0011c8238ec6f68635110d003e13b800e80370144021400f803609f400781b710f9003e000827d006a006c00787b30d86002446386e5100a537c4e788030a5618d430c85b708220dcc47f88e10d3212143e6835480e300043704035803600d4a2b80b504f900d613e800100361a9c240800f0f661b0c0048035144a273c46386350dde200c29586190d32245c4818373082216da01ac07302ea4d5c057401b8002003c11e827704fa287c0a086e50dde006c250849d149e01f418880e28037000413e8277047a006c07384f1149d006e000800f04fa0504402801b04ee08f401a820711b64e1a01ac001001e05043728a1117a50026000800920a226c401a902f00771f2c372880c806b00040049051018e1b9401d8283209238fc7d88f730c36013c01a87050c0a212ca5a91090712079a01dc00100760024828823f04c609747798fb11fa606440288071021a030c41c8837102e43e418581f50bae0e040f5410d8002002482880c70dca2904779828304ba3f4c7d8803b1462186c824403b800238fc000803b01f63aca082c00100120414828403b800200ec77980f51c7d00ee000803b0012414453b9043020238fa082c6e5136100ee0008e3f00023dcc0049051018e040407a90431de60434131849310a6304c082928b207210f42ab90488013062c01d81230002412400080091d6608540008e3f018e03ec0d8419580fa065467a84d8842b000471f8f730892214c413800100123acc71f818b13621bbc7d880fb07de07c6314820e8013000401d8e3f03163dcc091810d045a212c7e980091f61048e00080c7146626c201dc0011ee608fc71f803b1f624c1c42c884d018e062c12d823d021a07c4430889b11c6217c4138fd30c72187412f902f0246414c19890488247000481c83cb115a21340278035038a1f74824860529522c4c207809d0b5e237403186310e66048a0f8c46503a7011c545418b800238fc0008f7303160004821868f2092427c3029070831700047b98035208600ec3479049213e181430c84110c5e240442688ad29520ab40c58fd303ba3ec20c5c0012092031c6d68daf00fa096c0c58a4f0506287c2f185f100f21bc4071817d108e1e5439784fd0a26027481c413b808e27d2086c001027500ee0008e3f000200ec7798f73018e074c05a843d03e221ac82490390aae043445541f180023bcc34780c72086512407b84850016297a0e9c001045a3f4c1b5886721ca04ee2249048807700047798001007640e48248eb31c7e103c09d9484807700048248e3f000200ec09dc821021b44249848fb0807700047598d3513b200047b98eb31a6a058c077804d0076031c4ac860500d607140248fb126123c6442c82ad11ee043409d41c9880e1e22063c0011f62000414080c70482333482940c7800236b413d8e3f042a07c411e8daf01da074c7798eb300d64124115902f0a5e042c06381c884570134126819129ce) (q (ReplayFast.packedGroup 6 0x3a421a3c00119bd0d0e0008e8c868300047a2433f8002352a19dc0011a050cc60008eb0865700046d54329800236a2192c0011f5d0c8e0008f708643000475b431f800240b218ec0011d550c6e0008da286230004756430d80023bb2185c00120510c16000903e85ff00047e642f3800240da178c0011f550ba6000903485ab00046d042d180021eba166c0010f510b1e00087ac8587000477742b9800240ea159c00120890ac60008e4085330004825429380023ad2148c00120a90a360009006851300047d9426780023522131c0011ee909860008f4e84bf000473d425580023db211ec0010479093e0008e0a8493000473842418002400a11ac0011aed08c60009000845700048154229800236ea10cc0011ffd085e0008cda842b00046ce4207800233720fac001067d07ae000904083cf000471e41e380023eb20f0c0011d5d07660008dec836f000471d41a780023ca20c5c0011dc106060008e1a82cf0004778416580023b5a0aec0011ccd050e0008342827b00047e7413b80023b8a097c0011f4104b60008fd0824b0004749412380023f5a087c0011bf104160008eb881c7000482340cb80023912054c0011ded028e000903280e70004463887d02810166005863303822a42011c06900b211ac23884250046004c02e806901460164039874b08d602a4065856518c102a606f82fd0151037e00090411fca08447c340cb8f4e083a054c00b01950166000800b01520174011805900ce028c065c20f0e2a07045bc8629175102a617e801280b301cc13a8001004601cc2708d2b00ce028c02e805905421b341074059800201a403984e10046109422d80590146004c01d81e305fa0bdc4ba90d90085028e034805d0046028c44185f3000202a42dc87fd066502a62358471084a0ccc3fe81270992002c4ca40a3800201cc034805d004616fc0548769019616e4051846b08be11c406f90d90002049c0b284250f4e002c17287830cb9032e054805d199a271c3a58012815301cc034805d0046000406389e906260b1c2dc846b08e2040c0938783001627840b284250cba0564549836f132d01fe000807e80e7236c009406980460174034807301520a0c40686b517a625cc2a5921a81530004218823d020604248cf85b706aa5124401852b007610441e8883103221a1a039c00100d208f402e8013004616fc40687630f5e0cf4391871f00e62f4c0848975100617543d3856d025e26f44cb82d523d901ce00080070a1608f484d880d2992002c039828305ee0ed41e88753015e218c36a864f254901ce000880d047a040c08485b702b2200c1078a9505fa500c03981671baa259c4cb4073800208f4084880302065324156827505ee14ac039804307261f2c1e8408f85fa0dda034c001004601742df936f199a231a02ec001004619dc285823d0d8616fc21e877700ba231c37786e510060864295808f00d204142ff86350cbe24344878903119a02a403c8bd30f16048c22e822f06e502a6000823d01da040c2db835508221342047c001004619dc009805d118e1b9410c86ef100609dc285823d2852001c2df8769067a426c047800b000208f42db84a9019602a4081878306aa12144cd823715ed032e000823d0f9a12441aa40698002008c33b805d118e1b9410c8277047a50a4005834b06ea2c8c5b883d10d2e032c5b2900d2422318409d405d800250a4510403f8862516a009c013007e0174140805480bb1b0c02e806881bf02a4967853f06ad004e0098069805a01a401140a382ba043a009c0130cee017202bc001044a03dc19a40138002008c2958bd30002008405180df0dca008c03c878b0c9e038c10c82771006142c11e85bf087a048c22e81250026005c0188aed00ae180c5708143073e0d52092c001047a16fc011850b01be01e43c585cd213602ba091c5cd21362c1a071c00108621a940f9808e81bf000401180a3100600b401f80550da60d6c00440a38dde0172038c001001201c4345882c80bb00fc40640598002043c0fd821713c900fe00080230b7e10f401f80df02c6038c076805d047a019c0518059299200b422b810708c62b840348159044a1e4c5a48c97207a39e415b8f6c80bb000401f80e32852008c3b185bf02120174401936f0f5e14ac10786d30d9a002410c8ae10f960cea051c00101c609d4a148023047a019c02c872909c2041c26b800b06b6197419a81b31ad901a6000835b00d101fe1db8bc303c5016602e80e30216016406a807f0e51017607180df007e008c02e802c80b30004011866f01c6037ca14827500b1017633780210cfa25bc13a87630b96028c054810308e220fc239805d22a6045c0ec802f254e2c7c0f9405d8152028c41f8473268a2b144cb898102b208a41db8bc300b901660008d2b0002019c02c820f0f4e1b349fb82a107f61aea03fc0010cde008433e896f2852008c01f80e304ea037c3b185cb0b7e10c431d926d0246019c695810b00b203543c9820f0d9a0a8424d86b10f9613e40f18ac50a3e26e403f83790cb9048e21880a30152040c9678997107e454c0ac847306ae525a071c0230042037c5e9800128520a0c1da866302a6067c52087d90e7a1d048f3896b008a08f206fc03f05fd031e000806880ff00040c0898306cd016600082c70b7100fe000942900b200fc3b185cb0b7e) (ReplayFast.packedGroup 6 0x2dac0b78ce30c5223ac47688e5124245642798b4c85471ddc1d6839f06f21fb440784211d8e0f5c0ff80d5082d06c613c81b10eee214213cc281214206c20f7c17d075a461c52641b183861b3a0b8c77700160d3c54c84c916d505be0058ba9168e002c5d4816f229e20ba0b7c0950192002c598816f175215740e08ab1052e230c1c18171099212c41728d85172d05c60058ba90eee149ca6892e882df002c5d4834f118605a614b882e826b002c5a540c980162ea404a81c10386024c00585f3176a2ac40d88297229e230c59880c9172e0bec5ad813505ca20141c5809117162e8452285530e060d2c33c8ad4826b04d42bb857f19c647546134135801612c409a88e725da2fa42ba8ba1177637c40164135911e22fc613857d26ba09ea064c2971186002c8a78b3107061d8c2f980d5179616342cd85cf1716245447988a7259609ea04ad41300162be409a8b7f02de0254064871928261a1c00581c31b0a296a09ac093001603244ca809501222ddc2ac94130d0e521c5a7873707162dcc2d79165164a04d4244880516c219ac01683190e32051c20186790b121c0c38f92291866129c0b8934e828f125c0f740c981920f1204ac0950ac104d60a380c98192110c0e18718821b0e0c28240c995f21ffc0b4809500162e0438c80c9164a453c4ef40c9871a1c642af82e7005a1ffc04a800b1702265408680c9019a09e45a7838903822a9414b8b610c2e19ac65b8b770e0604d428f410d812a002c5c09513071a0b9c01687190abe1ffc04a800b170226545a7838903822a9414b815317962d8430b81590bb2067c3358cb705462ddc38180c70e0215ac971875729fa0ef43e487cb021a25ac8ff438d831e02540058b810d862dfc0b780d50e32203c1c68ec7294a2c945b0895f169d0e364b987c10d6a1b02173c7190016070417e8aa4812b2be400587190386296c38c81b305ce1ecc049800b0d0e0e340a986c30bb2203404a8b6108562dfc1a78548812b265404a94b1112e2ddc05d837d160910ae2e6855f00160c0493b895310f24a6c5b985bf0046111c22684530b32549426c42e785ce1c621c6c14700162dec0058b6124ee2554453838701261c640e189ad0885051e0058b7b0e3206cc38c8687028e002c0e082971549051e0058719028e070c52d41478e322be40a3855b112e0b9e00589de828f1c6457c855f0126002c582855b031e05bc2b0873516fe15945b9830726ea2c94473928d085622249938b4f050a051c1c682e68acb1da400583cf0e0615942e98b4e8acb1cd438c855f0126002c8ba892b0fa61cec4f68b248ac3002c5c0455b81260a743434505869e447c6e1427980162de400581c105f62a920b7c00b16f21a1c4ef800b16f2141413c8b4f00162e040b7816a84f3002c2828b810eb22de42af85ab132a1ddc16d838d18aa1f7c04f836516ee09e44ee450580162de42828b770ab62d3c14b8b61248e145a2adc00b132a0ecc4c981c3088514160058505052e2d82282c70b00162de42af87f5146a25144a1887911ca4ba48ba809f11fa2d3a0efc59b03bd0d1e04988e70ac20b940058ba9119e17cc0e081b315622bfc8a685330ab6048417e8b970e1e2fac9ba85a70e061c4c5c585050ff20f4c1a3456180162ea42f9828b25362e2c0e081b315622bfc8ce8533108a1c3a162c7030589154e203843d07aa0dd41824549901e031a153c58d02fa29420abc3b5237e1f6a0a8c15702a20a9a2a3d25706e514c60d98ba88a57089c32689c712b500fe01f90ff289114a626184c91881148647d89e90011027e3d3800b013e2dea28dc51b076a2eb4049873b16d20ebc39f889112aa229c1bf88db277e00b228dca4d0e762da49338b5f0e7e146617e802d0546022228bc2fd0059144e0e680228a1f35647c38d5712350f5e7dd83ad07ae0e7a285c37b03f2112405a4111943e0504273811108d24462117c22701c50006000822e858b00041624507800229c21d3c001074d0ea600083a8868b00041a2436980020da2281c0010b150cd600083348a03000448342a180020a8227ec0010d5113ee0008b2689f3000458644f18002260a274c001166d139e0008b2e89ab0004313404180020102268c001123912a600087aa893b00044c7449b80022cf224cc00110551246000936e83d300040f440678002019a247c0010e89122e00085b6880300042004485800216e2241c00110c911ce00085fc844b0004112445f800214aa22bc0011005114e00085e6889b00045424449800244ea223c00108a511060008840887700043af442b80022a5a210c0010a05094e0008252881b00044f14403800228720a0c00102810ffe000892886a300041a843f780021aaa0f7c00103dd0f9e00083fe8173000405c43d18002231a1acc00106b10a9600082a4879f000489443cd800219ea0dec001037907ee00081fa838f00040e342478002091a125c001049508e60008238878f00044ae40c5800203121dec00122d104ce0008132828b00040a243b780022f121d8c00110650226000808884d7000413543a18002361a048c00101210e7e00094c88733000484f4397800252821c9c00114190e3e0008a0887170004a144379800250421bac001271d0dc60008a0e86df00044fe436b80022ada1b3c00125ad0d6e0008d2a86af000473c43558002))))) (q (q (q (ReplayFast.packedGroup 6 0x4bb42ba8a0a8147002c5cb40298296230c13680a30ff2002c3fd834f01922d6c1c080b9122200a205cc14b1186002c0648b5b0702052457f80a30ff20d3c1da80b904ee203a064c26d001605240bf8afe814709b4005882f04da058c13680a302960c4c113800b019205fea6a8b468193052c4618b5b0386299c8a787e7176d028e005827704da028c40681b315fe070c0e08a67229e2ac2051c26d112617cc05183ab0cfe191c24840a38146024c136814b019226240a982f91be200a438787d30aaa0d1c5a340c995aa031a051c277012609b4064880d176e06cc57f80a30b4e16a438787f30d020b34392817e8147052c46182e5012a13240d98aff070e1d742ae8c5516b60ebc05182f715a90326064889282ff052c461800b12c22b541c380b9075e522495883e682df09b42728b4682c7002c44941578ed20b1a0a5c00b0e7622520a4c00b0a6103660a5802d029204e40b780c901b2002c0ab816303860a04534416385ae070c140878482af002c5d582d70e7d052e17e8d050271052685281398192036418080950126002c0b7880f02720d3c54c88f10f6a0524a568b5c829318a4264800b061e169c0e08ba3190e2aca09cc0c90a9104ae249819e819304ac06c8095001605bc09c814b173a055c0a4873f01920bec55640c9825603240a5809501b205bc0058139173a055c0a4873f1caa057c0b1856f0b96067c0ef819a829328bc31485630016024c39b838122b224dc45392cb02fe2ab40df814914c619945c98a6f262623220bfc2db0602499c28c415782de0254095814b145e18a40058139173a158c064809301b20dfc1d983b50f961cfc511873722b2044c499802d1242171c5c993f3258a4c4c63088c8829704e40b780c90256052c1d983b50f96081404a809302fe23ac47281c102ad05fe264800b038624545f48a61170a2cac63082a31721055e04a86290ac6002c049915916aa2a8417e93c10059052e09c816f0126036404a814b06960d240168157099207040bf8be911d6239417b86290ac645640058aa1037a070c52b41bd82a6002c8a78b21033e0a8c4b2417f8126070426486290016267c54f815305f62d5418781c30b5a29844d98681230e067c0838a3a82af03240958204829705bc064812b012a052c31482048297002c064812b0126036404a814b063e0e0c10284c90382055c5f488ed124205fc59088691ca905fe0958139029607042e5817f0ade1dcc27f815f0e8639542cd824482ff453c17d8b4482af04e40058b5505f62a7a0a5c0d907020c7a09cc09502de024c06c817f0272052c0ab83810379055e04a80d90256024c0b7817f0272052c0e885bd0602055c1c181f1092a1a3c72a8043038609d43c241f18992002c48f81c10eaa14f42b5819f149a034c54e4157812a024c0b7815702fe04e40a5831f03a316f41bf83b3037a132400583c903822284550856b0ea906f68b88976829704e40ab809502de158c04980d9060206f40a581d107664edc39f41d181b20c0404a809302de055c09c81bd02960c7a0dec33300160ed482e851b13262e4ca6a8aad0b860fd439f8381042a20f209cc17f02ae05bc049876301b202541a58349005a37c4392833d081a19440de88c9097e37c41998763067a19443928563149a1b7440c89250a5a1cdc45d84150e7e0f4c1d98523027225fa0dec00b104a16a4503417f819204ac107415782de032409581f10129032609580930ec6036418081f701920b84016800b02de0d2427e8157037903263bb80c90ec607dc095809301b20c0404a800b02fe18a417a89b9145e0e040d8837517120f5448a8a450aa6464c82d88e70e0621d409082fd076a222416c828504f106c6441876306aa112434083ab028e29ea0bfc00b012a158c04984fd069603141ba9073283e456449a887902fe23245c485ad19c505fe1ea89151739055e14382f482571ddc0649165290e0364402838b01220dd404a817f0362002c113815729ee04ac4cf8b55170a1cdc25e82c50df904ae1139165071620141ea8147038609fc0954091900a1d8c1708021012106c60bf800b290e0e2c40280d9012a16b40e884bd03622d54204834906961cdc01686790e061bf20e8c17f0016521c1c5880501b22d44400834906961cdc01686790e0648a413f86fe8363201440083490696291459c802c82ff025406c838b100a0ccc0488375066602441c588c9100a002c5ce83d502ae0d2c13e4157844e0c12089c66b0692089a06cc095001605bc0bf83ad03a206c406c88050bee0e2c35b842102261a3c353870317262e7487988c881b305fc1d69141012605bc00581d105ce2d5c04a8a2f0e6e33a4499892112562224314817f04d60a140be876f155a0364511905d02ae027c43442e78ba605fa0d8c1d1001606c45d541d183a205fc00581b1052e1a720e8c17f143205fc0e88297075a05bc005809522fa49cc4e380d5040a070454e82a3155109e653d8a3d01b22d620e8c1ef02ff05fc0b780950362002c5b78aa7100226440e8914f164609e45b282a316d60e2c0488b6316ce4dac28b42a3900218a425985c684f30bec5a687370ec6264448980d516d62f2c1b6858d0b3616a42e78b62836306c455381ef04f21ddc4eb877721420e7c4078ec701aa42c213ccaa703630254005855d0b5609e404981b10546) (ReplayFast.packedGroup 6 0x33e0ac89c081931e0c01440b387f20252058c17327cd0246048800b14c60d940058a6303661a6c526809111b600b4059880d00ea002c53580290e6a298c2af80b10ed21fc42e98bc114ae294c524860d243a06b44a988d514b902ce46d8a4d0162002c53180b303661cec34d40b38122002c014802d14a602cc52f8a6b0e6a02c43b487f114c606cc34d817d071e306c52e80950dfe447437e8a610e0616f40a540b38122002c535873514c6157c05887690fe20c1c4f68a5d129e1abc1e740b18122002c5358a6312ae1b3c1c388db005a02cc3de80b114ba16a40d9869b02a600a42af843f091a298426786ff09564b8c03a8a5f11b242f40dc83b8816302c401440b380162aea058c09111b600b40058a6b0d9e1d741c387f114c6255c2af843f24ee29844a78a4d17a62394902870321be226404a873100ea19dc1de918717960bec4d083b8815f37c4526409197a602440f786ce8123293417d8a4d0122036400581530602298c17e802d267a0d244da831707b60f9a048c00b14c6255c06c85cb03de1b3c0578a61012229a401480b1149a157c0648a5d019e1b9408893b31286535c059411182a600a40058569026e5372067c00b12ae172c0648a5d0052024453480cf05fa5372067c55f00164ecc4a194ad0167239458440af83de1b3c0058a6312ae169c2aa80af100a0e2ca43916514ba122452b8a5300521cdc0898801005a051c09a8a8d0e92297a057c1ef0d9e002c53180d914d2291c526875b02a600a49e48dc08137002c57b407580aa02bc0498a2f001601d417280b316d6081414e81c112960f0c51e874324ce14645ac4075945e015404d83ad00e9026e0058a2f019e21d40e08a3d0366026a067ca2f05fa2232057ca2f111a06bc17e89090135020e0418028813726ac0634083801602cc5b580af15fa020c049888300aa04445cf809b16b21cdc2d887b5041e06c204dc7430766033c8e585a102f607dc04d81398046203a088ca2f233a2232059ca2f001602bc57e8055052e2232057c1b3145d020e5178055027201d6005844480d3002c5cd400f80d201d40418277001e01a451d84e314660e842ca859b0b1a19342c08b1d07e5020e13b800f00d211c433686770dd616542cd85a10b1a280c3268484801f020c057838b01660a0400740b386c600aa057c083039a0e2c23886eb146e1212041c0690b42020c309866d12de06aa041c27700d216842ca859b0b1a020c51d84e314661b9c3eb852f0479020e034807580ea011c14080ae80d304443758111010619dc03481ba8107044403486130dc619dc041876f016612144ad82268107044403482770b26166423686770c9a121497d852f033a020a088c069047a09dc140819b143e1854088847b18722f4c2dd81a1037a003c40441bd97a60684372895b09321c9c39e88f8834314ac0a0411180d208f4140827706d611845198111044e03a45268bd3108e14bc0d041bb8dc606ec2e5864d1a36359410e82288377116c0dd8717222506ee0a0846d222624fc220821d1a3101a61408471008e433c0dd83dd00d22f4c06c864d10120f420ddc471008e06ec867806900f21be430a8726837711c422e846508de42340dd853f09ea0a0403c842923c106ee22e846f0b460a04184419b850200e20bfc227087505a671782af03cd058e281835a82970dbc4974149884a025205cc00b16c9028e2c4859d058d00a605c80a30052002c59885f304da070c0d980930382299c57f8ab101aa054ca588bcb0a66067c461858d0b36168404a80d906fe173c4b087f3122a239c3e991b329a60c0c172413581b2201449d8437063225ba068d0c501b102e60a4802900162cc405c869505ca09b400581c30502299a05cc00b15fe034405c816905c902e60b180b904da00a40058b31051604d427087f3060e2edc0a588c307060704558914d05fa0bec09083db15aa4ac41e6821902df1f2c1464163817209b4240802900162cc40b482e502c6258418387f309c22d1a0b4c16f0171058e01486c3101e058c858839e82c71b0c3fc88c3069e15e2068c26d00162bfc240802901a20b9425b816301261af40ea416384da12dc05c8163001620bc005914d05fa0bec1ed8ad5256208c20b1c26d001605a20a5c3ad02fa1d8c25b85cd0902002c21e83710caa1c3c5f488e7117e494c05d94b1105d03460058aff017209b4068814b0fe612ac0b18a190126230c40285f301c642141a58ad50d461a7c4c68a8c82c709b405c814b0fe612ac014800b16621fe4293816311860e0c1a7822b01c61f2c1594163895600a40058b3102fe0e240b1417f8ede09ac1d690610456419436f835f20be00b43bf829b05ee1c6c831414b84da173400585f30296032441741638ba62d6a0a5c70f00160e2c293826d02960e2c3fc800b038607045338ab1229a0a5c17e827f02420c4c2ed802c82970e2c3fc875b2142230a068c00b15fe02e41368029166225845108391060e1fcc068814b13da534c39c864481a3002c2f985ab0b4e2ed4068870e8297254c43c87d304da00a40058b3112c20c1c3f98a210b9a052c25c8a67105e09b42e685f30192054c3878555068d052e00585f317d21744387821b019346740dd40b984da00a40058b31012a0364258855d12c228841c880b922a215f42b98812817322fc46288e712a2)) (q (ReplayFast.packedGroup 6 0x41c207861b05062bcc11f8293260e07a431c94e310b2217c43086cb109a22b446e882711c6076c04e806300a61ccc91740378076005c02680110622097c307801b006637bc048803704ea015c20384e109b61f0c03086891496031c198882310520a4c3c988ad11c61864190809d0e2218c202bc095081e0cc201bd1210121006e008800100220edc00b800900ae103c11e80330036031a019c033007a1bbc01b40578622088412a403d8022000201bc227028100ce00886ed0001006e00d831105e20bcc02f804f00660254076810709b6303c2a3830d049a0ae4073830a8037025400d80ed020e136c01b803d116620a402b83ef0315015e035800b06c100de01b815d06620d0c02692ff0a8e093414980e70639006e141825d04b6015c149801b02b9015e141825b047e024402b80ef25fe062a02fc091050603bc12d830c80af024414180ef04b6059a00bc017044900ee05d83c6802f00ec00880010dda081c10b801704ea205450d80570d1202bc23391a280af081c10b803581e6063200bc03b25f605ca008c035002208f41138035002e0244008800900be0504274807f0442015a03fc25f01fa093a02bc0570209017e01a8017012200440048283018e097412d805f00fe03bc149801b8686006c36283308037271400d407f806a0044200405f806a004401dc00903b208841274035802e00d4007828308ca024401d825b0226040407a82c2807700d4232801701220044245810108ad00d605a80178502005c084801100ea00241cc817708ae1b4c22f40178022002403a865b006a00ec16687dd047a00a4406876302220edc362801714261e0c0ba89268077004400480750cb2196c55580af047a00ec08384e109ae100406c87cf0f220644060850104b248b201dc00907ee1b4c1db4035818e203c03a8011001208f401a87690f16284c0a086c7002d00d630a8075002200240638795006a005c36283b6806b08f41b583ff04ba284c324803b0102280c0fa82cb23c9005e149822104c5004601a805f002e04dc03a801107ca01be04a80290c52019a008c03500de01d430981191e5a005c27a80dd01e604dc02f813d22024b042f491ff0ad2031c3c988b1022e1f8c097893d095a0d6c083841d0a122b1400894fb130209d403f412f9be225d40bd914b1535046606e805f0045037601a854880df00d409b809100de1a242318238815f201c063406f806a0a0c00b84f50c2603cc05785cb0ec601bc520876d0fae1f6c3c9853b0a9e22c402488db004204645e9910101ba05e44cc40af806a03cc02f8017026e02bc30980210026333453c85e5090a25c407bc793095101be0488137078d017e00b8035026e184c0e692fb0c86320423183dd012a017c048828300de096412e811900a9017e30980351902118c97d81370215005e01a81370c26005c04a83f107d60054231805f25f6190c104825d0416080c02a806f018709d4048406f899a06dc07b84cd0585017e04a835b044a10440334031825e084c1a14017806a04dc30984070272118c2c1868914f217a47968c81221e4d9c07989710c8207ec1128015002e00c409e85a30276097c02f80fb0121017e12f826100de089415080ed020e0cd412584d1009a017c41090f1106a2ba40618301031e060a09dc6891902089403384070c0a04ec124814701da041c06383350f26013424e82c10f85051e640812500ce089430286890b060a84141823f0686068ca71885906d221343c994ab093904ee03382250d12101c27882130276048c3c980c68277084ca55884b10a6442441394850276041c141823f034604ba09ec33b046a084c19f4139826e04f401a8147018e04dc08592fb027103de07b80ef03c105ce1e38090829716642c985a103c9051e01a81370c264b0464082a106b6051c3668066828f083c06340358dda00d209bc61308e2095c56d8137028e1bb44fb41478ad21a2453c85e901e625c4063930f150d04de56d84f504ae11c402386130a8a0fec20e80350d1217a40798971150504b62138094822316fc16840f38f32031a075c32b0636103c10340cb842e0b54207832880e3137c04a4041962221ac0848041047e28cc33884df02fe0252020c10914da2c4422c8469087a075c004886b00e205dc8678031008a010406584fb0122015c08840418656079c194832505320c8c0d38041260e182442c884d03b60ab415a8241235243a2038c45f00e2122a065c6c505620a2497f82b881531d8c1684079825a103c17f40578dde00d6140800104ee1b0c13e800f00ae025403c8015008e00d43758815044e135201ac00907ee0ffc1db8411006901e68ff913d00f1015e000827d001e024402b81d30471015e000827d001e024413b80a9016a015c06583f7080203dc07981d88197443c00a881480af015c0b140a9880e02449bb856926f6051c11380eb0dd6032c07180f7015103ae113800104fa003c13b800901d61b9408f410f8a5e0ec2075c091000209dc361810f01d604dc2094147800209f400780b4827b08e404840eb836e078c15981eb06e617fc47f94e3221204f498480eb058504de04880f701fa062c0b3815d0bfe077402393730275043e0c082b1036e07f40874035806a093a09ac6e9100d033e0a980ce822706dc07c810e822306fc51e81a51355000621280010129) (q (ReplayFast.packedGroup 6 0xe405a823d0077073412e825904b6181c04340398a2610c401c84d70046097412c825b094a152c29f803b0c0e2f4a01dc4d70b9200cc00a8987275e1f6c01d880d058d00ee1538bd2807310c4011825d04b61282002c039009602540028091096a13342658033145e19dc00790b9119500e60258095000a00e40484005800a0a04025803b00e90016140804b094e0014437802313f601541db84730105015614084a70206512404f4005800a00cc33e828102961da4025809500ea13244f480c6800b015400682810096129c003809f275e10c429a85430a8214fc002849e80ab167c2ca859b0502012c253803300aa008c40a806d26da027a02ac5950b3600cc253807b2136042a025c04b0046012c02a8ab5009601e40198a1f06f601541408083001a001c289835d031a0fcc0d482c721b21f740148783013612dc2b34007800e1eda03cc27500ab012c2538079050651642898055001a12ec00587b7017e278203cc00f08490156025827728b212ec02a4053a11e3cb2027c5e914f217941fc803321a2127c52186b50b3a1844254404b809e02440258053012212bc26288cb18362932029c1c31191012e048804b00162324267862a809f00cc140805300ea12b48cf859f0b3a165c1fc85c9094e042c014832f009e0a542114053850201d425680d5009e00a201cc4cb09822322019c033094e024c2df858900721e64029828100ea12b401d91ef25820d9c2124053812202d424292fb01f203fc73640398066024c2df858d0b12014c05a8bd3149a050411e89470f2a00e41414053894e0a0403a84ad007647bc8cf843902060ffa01dc0950a5212fc4644033812616fc2c48033010a00ec0298141047a1bbc03c80ed00ea041c006884f043a088c709803d0052210c1db8f490c52123c1288c0e80f31bbc03c405380a61e6401d8033010a024c2df8367090a1bb464040538066003410e87990076021404985bf0b1a121470c8f850dda4bec76f8f9301de103c048809509b649c40cc8abd00a624e412e8a4a807700cc042809300761e6459a80e2807700cc04283f6806716fc01980b50126162403f87991d8a1bb414184eb090a4bec01d407f8b7e00cc05a80930b12050427483f7047a01e651984eb04b600ee12e9364806716fc0198a7f14fa285c0848079001a115c03b802f008e00ea03cc0330212024c3cc83a9024e09640fc40338502002c04985bf00f223ec019807f1d8a0414767810713d252c4763873b0f0e1ae43398ed080ff16fc3cc852102ea2032019c00b00f200cc57d407980ea16f403f8079102101fe03a800b012616f42df858d00fe2f2ca9280bb01aa025c5c28b8306fa02345c7409780ea002c32d80971656207c5c8409780ea002c5f488ed12424d4c2c3808d82ea022617e8ae1001901fe00580930b7a16fc2d285890736174447488bd0382209454f865b089e114404a842f074901e64ba809317d223a445e85bf0b4a06cc26e865b089e114404a842f1912026a01fc093053900ae0058bab038206cc0e18ab30f2202440158b8d007e2ccc03c8297112e1efc18387ce80f300fc599807f0f6a00ac5c684c30b52070c04881b30f2207045598b6f011a03646c682fd00f215b45ae802d11e252643e78287018e022434a816e811b1efc43d8028807f01fc3da802b171a130c2d481c3012206cc3c881c1156653548a78bc10f7e2dbc14f848d005100ae03f81b30f22070c04881c1156600ac8a78bc1015e256c138402b80fe06cc3c881c11566054c0e18091012600ac04687cf00f2318406a889709ae508c403814d02b200fc08f80a10479023603f8b330f6a023404a82a30051023603f87b5096e070c04881b30f2207045598093005645348ce84e102421fbc5d1407f8386018a03cc0d90a66054c34e406b876a32f41cf82690fd9018e140809080c303b45e9405f8ada025202bc96912d629fa029c09300ea00a44068783018e249c2b385dd013616a42af83c10e6a11da027c07501261e0c58d404d812a18a401440418f06026a01ec3c1090500ee212809510ae00ec10f82e2807739dc8364037874e41fa01acd0b043a0d4a019c093019100c67f482111f15006e465800b012d005e3ed880c8023002c5a6400d801a00440208000801b006c01b8017006200ec0b280ef04c2004412a8067001a0d0200dc037002e00c401d816501de0244133833f003600cc01e804d018e013c01a8688809b00dc00b80310076059407780c2807700ec01880370066005c008804d01220a0c02f80ef011a08fc0c5868b02cd013600d803b0c8600cc008804d04ea20540638a1f0102013c34480f306f642340298095084e14fc2a28a0280a7004407580cb0319013e321801108ce138404a80eb019606340878134809b00c4085403b803600cc01d843d0d12179401b801700620cd407780910426004417f860f1bde013403c80610f86031c4118793115a048c1ec82b704a60d5c164938b05d6446c1238275245900ee01b801700620cd4077821300220bfc6f7804d0076208c03c8060807722b42ab81c6806300dc00d801700224bec01d823f007a041c048808d00a6084c018804f05fd014e04682550682013e34581c6807700cc0088283020e000201bc01b006e057497d812500220c4412f860f038a0f2c01980171bde0d0c02780010662) (ReplayFast.packedGroup 6 0x27408e833721d102762df8005275e1bbc406808701f2136435d832d0fb1025e37d85bf0112001404f82a5012e0d9c073822d0025025e04480050e5a0bec28680e101cd02560448035059a1bbc406401f8c2a1cb2003d48921d2007c2028006806f02bc01b83a3059d0206116802280c70a5c00840578b121674168404f8142004201cc005007200aa026c4630131012e1a78010808b0014116827704ba03f4a17880d018100ce0ad80328063057c1d9812b29ad004655381c1009a00c417d8010801b025c00640438c2a0212019c0570aa100c655381c300162a9c0188b67006600ac021804b0d0600a2021c105009a00cc0158aa7001600c45b385a70086024c01481b30e6e1c2c5e888d7243e3c3c0a98121126a018c43c817125da02e406a80d080672a9c3dd8045001600c45b38043154e024c0d98bd102a600cc02780632326291415f82fd155d018e02f816c80672a9c0d98bd102a6010c005803116ce169c04b82db012616fc04480ab00c61c0c040838b01fe01d40148b230e6e48a401984b7230202e2040c08901a628ec04e80f71019011655381c1008a0132031c089006a0ef40694045801600c45b382fd0242024c5538aaf244200a2018c043012e011416d8aa70126018c2de81c1036601345e8856b1be2054c97180290abe1cdc018870322ea24d443c816d026244d404a804f0dfa4dd448a84a7017202cc0404095811202ac8fb847d005e167c0668bca806703d403782a3017100c62de815325c637c42b584f50a3e53841ed80c70ec600d43808095013200c401940c78196034a031caa7008623c40e081b3009a321c5e84043954e070c0318103154e024c03a80430052157c2a480c7101a0f2465b88a50e0621e401a929b009d04160e08aa682070b4c55340d382a6461c0cc80d3077103fe1da80fe80870b6c021837f154e07040268153038603fe069819e81db09f403a405980b201ec28e403180aa00c2045c0ed0115021e076808681fb03b427540e581da0392048c0ed050501be0378090815702ac04840f984e2024207bc4e3012103d626b809081e7042404840d381a60242077c27b01210336066809081ab035404840eb84ca0652074c3951391029e053829080a3014411940e78b7e141a071c6f90ee9037604984e681b3073446040d78bea1faa065c005026503260448392818b00141c240c3800a0d32060c005093502fe00284788177001445740b78a26051205ac089187102be00289ea8153001434240a1800a28b204fc005147102760028452813702242244097800a256a04ac00506b1023600280c4811300143404087880e13b2042c40707e1020e20383ec8103108c04a407f89a6025203dc3dd012901e61f0809480df138404a406d883a0252034c3df0129017620f809480b315a404a405787fa025202ac3fb0129014e00482bb055e3c7a027c00b16c501360058aa28097002c5b8404580162642020c1590a1100f6289885c80730d8c006403783fe050a01ac0050b7e1a040544033800a25c44b482d08063172c3a0855080334c3c32a400785de0bb2001c40b081e000a002c00704ee0a04002803300320dec01884e9058e1bb401a822e8063001c13b8a1f050200cc0fc90cf0a1602d402386ef08e9006602e80b502c5001e00c8007047a00c40038023162100c600c8007000a115a00cc007004617a42f28a79000e00640028033006e1f743c68793007201d401e81d700ae040c0068041149600c402280290f0600eca5882fd15c10116525800d03ae17944ba80590b9a05d4a5380d915c20aac02982d90252166c0c34041800a001c00c8275007100f60028019000e00e401b87dd001a09d401c807514960d1415080290f0600ec1cf89e915c2002c17e81c1031100ee9168695013500e605a84eb06b500de0038005012612140eb8126800f001c13a800704b609645e98a4d24e60222003c03900320014019828306f601d4003810903f221f416387dd006e00ec19c8175245900ee34a869300d205d40208028800f00cc1bd803b001a286c32192fb050601d401c8019000e280c2a18dc5001600a4a6c809b15d61a5468a821d1abd00d640a808106f6287c0198353006a0874686818c807700cc00680e906d614bc01e4039806605dc509864904ba30fc3b48a03007203a4006403984ba0a0c03a8c3f0066284c3b48649140627ec0408019082e05dc0028c81156a025400680290c52143c10e8d0e803300cc2e48019050601d401c837b0076011426d8095001a012c3248a03005218a4687821d1aad012e00c8283008a041c01c837b143e172401984a50a9614fc0c6852f002e0b1a022c019050600e401d837b000a00cc02292fb07ed011650f85c90476127c25086ad0a7e280a01dca1f020604241214039804600e41dd8a7f00320a0c084800d00ea001406f85c1007618f4029804c8077042408184a3193a128429c854d008a167c561403980320a0c03a803909b601ba01cc00506b5006613a80390032097412c825b0096372c2cf819d17a5006601d8039012602d400c8033047a12145e985e514f20152025c25d04b2096c9438bd2807700e401d804b04ea02d400284ef06b5012e01d8039000a012c06b84db0872013c05b82de809700ec01c8033016a012c2f28a790bd2024c5e9848500ab41743c680f68097)))) (q (q (ReplayFast.packedGroup 6 0x4201dc6c3018900de36180c2806b0c04547403386022a62017c6c30175002e361800a804f0c04a4c40238d86203200ec02b0a920bf400e401fa0ba0182006c01f08d60034002809329be121200fc00d003e09dc0028023101e0f42011c075004300144f9400d801a007c00a825904b649cc030401f802a024437686ef01260f4406e807301e2050450f807708d227bc67a819300c100761af802c802f0d8c0154015807203ba009c01301de09f400a809300da01741e9806103860bec0a983330e7e05b417e8121009200a401680410e6e055400c807b230a036c07e401586ee03ba009c27d008a009c01d802900ea18a400e81cd0ac6005401084a707a6118401780ef006600d4011805b0026005c00f8042806b01d40148093116a22dc45c87d3123e24cc01a86db22b200ac39f887700ca363400584f6806700ec01480750c52024c25380130ac60f4c381803723d600ac47592e8804f00a403a8093094e0f4c022846307d2004c3818033004e001c04780ee806b055c248801124ee13da013c02900ea18a404991eb11d6158c015854925d21e043a68018802700a403a86290126004c01594df2446152200ec0290ac6005404984a707a60074023823d0a06194403a86290dba249448f88bb11ca4f3c20a401d807608f4079846526150056077827d002a00ec0458465047a01f40138015003a012c1bb402f901e203401b8034804309f401f802f009200ec01e8465047a01f410081c901de004c01083c68097033c0304045811603ba01fc04908c21454041402f805e00f6077827d011500be024803b005e119422a80ef04fa08f40e680870b92018406c8237073a33d2017c049007603bc01e8465047a0734017825904b625ec030402f809200ec077803d08ca08f40e6820d0d7e178c325808509ea09f40439111022e525c01780db26e100f604580992616140c13b87e48077184c02640378c2a010c04c8725000d00ce31492e707c5008e20c852508350086025802a803709dc03a400b801619ca00cc00b1739005e0058aac8013184c0544007800e001413e40078112001c00c80b500ae02fc00b8029005a01d4004890500f6032431484cd1f0e07ac15d8f348013001c00c80bf011202d402b86150866005c0168075039e002426681c9029d00260038019016a10d42198025004608340448a3b0f6202fc02b8615039e07d41bf85bf23021aec0f6870301461f7400b8029005a01d400d81610012053c3698052801301d40148017004a008c0f68089000e006405a80570e0610d4219820d14761ec405f8615039e07d41bf80a30fba16fc8c0801b00f200840f986bb0b2200b4002843d022a04fc69082fb01ca00241df4025800a09ba00cc0050101005e00280ee800f001413e802d012a008c0038089000a005c04d808d199a0e5c00c81c90049006600b809b0eca02540118089000a006403d8025845a28fa00dc74f125621c40e188cb017a288a00bc095004a0014011822d01de001c381802d005209bc00d807f101a4c3c3ee8075094e16fc044843d00660024683890500f6144400b4009801600dc1bb803f05f600f4362803b001209ac15781cb0e8e36548088ea501d6112a01ec03d055e0ac407d8292807b38cc07d8ea6806f00dc0c28e8701f6385201bce8501f6384a019c74f1266248436e86db0c6a00cc70880fb1d0500ce00287770c1205a433390e713a9009698780950f1600b401180070b7e13e43cf880d000a09bc0778377005202540118021007e007c934820d052e4c5200fd1851309006e2df8089010e0724905401780aa04b2009c035101a0b32003c5bf0112001c00b809f06a201640098095002e1bec00cc089014600143968367045a1bd200bc007002e017c1bb806e802f02543c5800700e201fc00280130036116400b8019261e3744a2e82a929f61bec0ff832d101a1cb420b87da803702548c480890b7e006c23e8013012a001c038807f00de0014096854b101a007ca4480450395007e2cf85910b2e07fc196945523e1006e04a80070df601ec00f4017815a0294010859b0b2a047464289af29f600ca003c095000e047487483370025001e04b80950b7e022400b85990b261da43b3876301c60d44016801b0a3a009405b8905000d00960498075005218a427e8f3d05763e4a00dc005002e1da404a90e902360094a4485930b32025c30a803d0036021c077401b8b7e001413984d90025005e04d801708aa006c37780188037025430a9214802f028404d8097012a1bec25385bf0042005c27a87210a3a065c9878327059e195417d89a9085a006a00bc0a10136025c04a86fb0b7e0224002809d027e0c9c1678315006e0544a7d847d0026165c2c88431065a515400b409d814200b403a809b012e025437d8005261e20340149269120a18a400988a9015602742a790c725f205b458140ab9a720ca415d8d5681431bbc04d4097812a1bec25385bf004214d429b80970f160284396856b0156047484680d7275e10b42fd801b06ee03da00dc0290e06024c0108075101a18a43a7892b117e006c05786b301625222057c00b00ea0fd424381890d2a270a055c0950df60284396856b0052025c3818093094e43a4642837701ee01d4406862927761d3c34789228143025404b878b0a7614dc29a86fb000a17842f180131152) (ReplayFast.packedGroup 4 0x400980b300be04b200cc029144601841bb8063000e003c17e873f012600b4074828706920064118856b004d000e0188034800300040218002806b000c000804080230044001402f821a000a005c00b0005008e6e7800280432f3c001401da462000a00dcdc30005005e000912e801f131c001400d8db2000a004c0230005001e00088c8800700e40764001800600040764003802a001c00e40018006000400d8007001a0524034800904ba00dc01088490bde029c36486cd21150026001800d029201a41e9800100360054007804508e200bc03386cd0541000e000801b002a1334006800301be096c4b18efa8007003400080030002006c00a84cd001e005c000825d0036003417480090731005e000801b002a1334007800d002e00d41fb80098c86002201ac00104ba096400d8015099a003423883c12869005e000800f04b2096c00d823f001a3e046e38dc91df241647db821f043a4c0c8368ebd10b2190c01d803500a211fc8379015057a0b74147400f801a0d6c22b84711f023f8410882e88003001c00b8015007e003c0068000808b0404245400d800e0054006801d803a0dda006c00d01d9001e003808f00290076361801c80871b0c04540418d8603f201fc6c301210026361800880230044361806a801f003c03a403d8e76)) (q (ReplayFast.packedGroup 2 0x18427b8029000e00f493b894d0c16006c012802a80030004001801f0069000e000837700c2000c027801080070004003800f00c20ed4001873f004a00cc1c0822a80070bec1bb4001800e003c511806106ee018c1c180010766000c115834902d50006511806106ee018c0038093005e00ac0028019006a) (q (ReplayFast.packedGroup 1 0x3c0498029000213dc004873500c20ddc0a980031446002c011801d0722254402f81b51242232c010800d016600ac328816d025a005c16640038002) (ReplayFast.packedGroup 0 0xa81c3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32332 : (runProg 6 (evenMask 217) (s32332,get4 s32332 0) p32332).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u83 := (R u92 (R u88 (R u84 Z1020 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1026 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1032 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1033 84) 88) 92)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z3283 32),Z7699,(R u1 Z3 1)⟩,⟨Z1076,(R Z4612 u124 124),Z1076,Z1076⟩,⟨(R u107 Z1828 107),(R Z5483 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),(R Z6758 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3564,Z7838,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z4878 u112 112),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1996,Z5792,Z1996,Z1996⟩,⟨Z2780,(R Z6940 u82 82),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z371 16),Z3794,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1466,(R Z5071 u78 78),Z1466,Z1466⟩,⟨Z2175,Z6067,Z2175,Z2175⟩,⟨Z2942,Z7167,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),(R Z4130 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u32 Z1573 32),(R Z5164 u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2311 45),Z6428,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3178,(R Z7468 u82 82),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3351,Z7728,(R u65 Z26 65)⟩,⟨Z1114,Z4680,Z1114,Z1114⟩,⟨(R Z1884 u116 116),(R Z5539 u124 124),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u113 Z2613 113),(R Z6809 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,Z3616,Z276,Z276⟩,⟨Z1299,(R Z4909 u78 78),Z1299,Z1299⟩,⟨Z2046,(R Z5836 u124 124),Z2046,Z2046⟩,⟨Z2816,Z6970,Z2816,Z2816⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨Z1496,(R Z5103 u78 78),Z1496,Z1496⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨Z2989,Z7246,Z2989,Z2989⟩⟩,⟨⟨Z776,(R Z4168 u78 78),Z776,Z776⟩,⟨Z1598,(R (R Z5180 u78 78) u124 124),Z1598,Z1598⟩,⟨(R u109 Z2327 109),Z6574,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3202,(R Z7492 u83 83),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R Z7782 u116 116),(R u1 Z44 1)⟩,⟨Z1159,(R Z4712 u124 124),Z1159,Z1159⟩,⟨Z1955,(R Z5593 u112 112),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z6853 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z3682,Z320,Z320⟩,⟨Z1327,Z4936,Z1327,Z1327⟩,⟨Z2062,(R Z5864 u112 112),Z2062,Z2062⟩,⟨Z2839,Z7023,Z2839,Z2839⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨Z1516,(R Z5121 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2233 107),Z6232,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7289,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4238,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5219 u124 124),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6620,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3238,Z7580,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3506,Z7805,(R Z164 u20 20)⟩,⟨(R u88 Z1183 88),(R Z4762 u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1980,(R Z5693 u112 112),Z1980,Z1980⟩,⟨Z2756,(R Z6883 u68 68),Z2756,Z2756⟩⟩,⟨⟨Z346,Z3733,Z346,Z346⟩,⟨Z1375,(R (R Z5048 u112 112) u124 124),Z1375,Z1375⟩,⟨Z2088,(R Z6002 u68 68),Z2088,Z2088⟩,⟨Z2869,(R Z7086 u83 83),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),(R Z4031 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1533 32),(R Z5139 u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u43 Z2249 43),(R Z6342 u82 82),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3125 45),(R Z7436 u82 82),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z954,(R Z4450 u112 112),Z954,Z954⟩,⟨Z1770,(R Z5298 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6700,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3266,Z7612,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3313 u96 96) u112 112) u124 124),Z7703,(R u1 Z8 1)⟩,⟨Z1091,Z4626,Z1091,Z1091⟩,⟨Z1847,(R (R Z5500 u112 112) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R (R Z6782 u68 68) u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z257,Z3572,(R Z7844 u116 116),Z257⟩,⟨Z1266,(R Z4894 u112 112),Z1266,Z1266⟩,⟨Z2018,(R Z5807 u112 112),Z2018,Z2018⟩,⟨Z2784,(R Z6944 u82 82),Z2784,Z2784⟩⟩,⟨⟨(R u88 Z395 88),Z3800,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1473,(R Z5090 u78 78),Z1473,Z1473⟩,⟨Z2179,Z6074,Z2179,Z2179⟩,⟨Z2956,(R Z7194 u82 82),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z685 16),(R Z4138 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u32 Z1577 32),(R Z5168 u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2315 109),Z6438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3184,(R Z7475 u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7769,(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R Z4693 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1888 u68 68) u116 116),(R Z5567 u112 112),(R (R Z1888 u68 68) u116 116),(R (R Z1888 u68 68) u116 116)⟩,⟨Z2645,(R Z6817 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z286,Z3620,Z286,Z286⟩,⟨Z1305,(R Z4914 u78 78),Z1305,Z1305⟩,⟨Z2050,(R Z5843 u112 112),Z2050,Z2050⟩,⟨Z2822,Z6991,Z2822,Z2822⟩⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,⟨Z1500,(R Z5108 u78 78),Z1500,Z1500⟩,⟨(R u43 Z2214 43),(R Z6174 u82 82),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2994 u124 124),(R Z7260 u116 116),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4172 u78 78) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1612,(R (R (R Z5184 u78 78) u112 112) u124 124),Z1612,Z1612⟩,⟨(R u45 Z2331 45),(R Z6582 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,(R Z7531 u83 83),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R Z7787 u116 116),(R u65 Z70 65)⟩,⟨Z1163,Z4734,Z1163,Z1163⟩,⟨Z1962,(R Z5633 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6863 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z3688,Z328,Z328⟩,⟨(R u92 Z1336 92),Z4967,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2066,(R Z5868 u112 112),Z2066,Z2066⟩,⟨Z2843,(R Z7030 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z522 43),Z3880,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u32 Z1520 32),(R Z5125 u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u107 Z2237 107),(R Z6314 u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3054,(R (R Z7407 u82 82) u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4349 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),(R Z5242 u112 112),(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6632,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3244,Z7587,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z194,Z3522,Z7817,Z194⟩,⟨Z1190,(R Z4766 u78 78),Z1190,Z1190⟩,⟨Z1984,(R Z5701 u112 112),Z1984,Z1984⟩,⟨Z2760,Z6897,Z2760,Z2760⟩⟩,⟨⟨Z351,Z3759,Z351,Z351⟩,⟨(R Z1385 u28 28),(R Z5058 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2097 u112 112),(R Z6008 u68 68),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2880,Z7125,Z2880,Z2880⟩⟩,⟨⟨(R u92 Z594 92),(R Z4052 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1538,(R (R Z5143 u78 78) u112 112),Z1538,Z1538⟩,⟨(R u107 Z2270 107),(R Z6366 u83 83),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3141 109),(R Z7443 u82 82),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4464,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1775,(R Z5306 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6718 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3270,Z7620,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7708,(R u1 Z18 1)⟩,⟨Z1100,(R Z4640 u124 124),Z1100,Z1100⟩,⟨Z1856,(R Z5507 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R (R (R Z6788 u68 68) u82 82) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z265,Z3591,Z7850,Z265⟩,⟨Z1278,(R Z4898 u124 124),Z1278,Z1278⟩,⟨Z2026,(R Z5814 u124 124),Z2026,Z2026⟩,⟨Z2795,Z6960,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z417 1),Z3817,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1484,(R Z5095 u78 78),Z1484,Z1484⟩,⟨Z2197,Z6086,Z2197,Z2197⟩,⟨Z2962,(R Z7201 u82 82),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z732 16),(R Z4146 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1581 32),(R Z5172 u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2319 109),Z6498,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3193,(R (R Z7479 u82 82) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7773,Z35⟩,⟨Z1130,(R (R Z4698 u112 112) u124 124),Z1130,Z1130⟩,⟨(R u109 Z1918 109),(R Z5577 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),(R Z6835 u68 68),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z295 u78 78),Z3639,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1313,(R (R Z4918 u78 78) u124 124),Z1313,Z1313⟩,⟨Z2054,(R Z5850 u124 124),Z2054,Z2054⟩,⟨Z2830,(R Z7004 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z489,Z3861,Z489,Z489⟩,⟨Z1505,(R (R Z5112 u78 78) u124 124),Z1505,Z1505⟩,⟨(R u43 Z2224 43),Z6190,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2998 u124 124),Z7271,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4180 u78 78) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1616,(R Z5188 u78 78),Z1616,Z1616⟩,⟨(R u45 Z2335 45),Z6592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3210,(R Z7535 u83 83),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z7791,(R u1 Z100 1)⟩,⟨Z1167,(R Z4753 u78 78),Z1167,Z1167⟩,⟨Z1967,(R Z5645 u112 112),Z1967,Z1967⟩,⟨Z2734,(R Z6871 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z333,Z3708,Z333,Z333⟩,⟨(R u92 Z1345 92),(R Z5007 u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2072,(R Z5872 u124 124),Z2072,Z2072⟩,⟨Z2851,Z7035,Z2851,Z2851⟩⟩,⟨⟨(R u107 Z542 107),Z3884,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1525,(R Z5130 u78 78),Z1525,Z1525⟩,⟨(R u107 Z2241 107),(R Z6322 u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u28 28),(R Z7415 u82 82),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z900,(R Z4360 u124 124),Z900,Z900⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5263 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2456,Z6658,Z2456,Z2456⟩,⟨Z3258,(R Z7600 u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3536,Z7822,(R u1 Z206 1)⟩,⟨(R u88 Z1230 88),Z4814,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1988,(R Z5738 u112 112),Z1988,Z1988⟩,⟨Z2769,Z6908,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z355 16),Z3763,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1392 92),(R Z5062 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6034,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u116 116),(R Z7140 u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4103 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1554,(R Z5147 u78 78),Z1554,Z1554⟩,⟨(R u45 Z2298 45),(R Z6386 u83 83),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3150 109),(R (R Z7456 u82 82) u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1056,(R Z4496 u112 112),Z1056,Z1056⟩,⟨Z1781,Z5430,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6725 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u32 Z3274 32),(R Z7625 u116 116),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7719,(R u65 Z22 65)⟩,⟨Z1104,(R Z4673 u112 112),Z1104,Z1104⟩,⟨Z1860,(R Z5527 u112 112),Z1860,Z1860⟩,⟨(R u49 Z2576 49),(R (R Z6792 u68 68) u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z269,Z3609,Z269,Z269⟩,⟨Z1284,(R Z4904 u78 78),Z1284,Z1284⟩,⟨Z2038,(R Z5823 u112 112),Z2038,Z2038⟩,⟨Z2808,(R Z6966 u116 116),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R (R Z5099 u78 78) u124 124),Z1490,Z1490⟩,⟨Z2201,Z6098,Z2201,Z2201⟩,⟨Z2970,Z7239,Z2970,Z2970⟩⟩,⟨⟨(R Z772 u80 80),(R Z4160 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1585,(R Z5176 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z6530,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,(R Z7485 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,Z7778,(R u1 Z40 1)⟩,⟨(R u88 Z1137 88),(R Z4703 u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1931 109),(R Z5581 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z6849 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3656,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,Z4926,Z1317,Z1317⟩,⟨Z2058,(R Z5855 u112 112),Z2058,Z2058⟩,⟨Z2835,Z7008,Z2835,Z2835⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨Z1510,(R Z5116 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2228 107),(R Z6214 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z7282,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z4188 u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R Z1620 u96 96),(R Z5192 u78 78),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u45 Z2339 45),Z6599,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,(R Z7553 u83 83),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3500,Z7797,(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1176 88),(R Z4757 u78 78),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1973,(R Z5650 u124 124),Z1973,Z1973⟩,⟨Z2749,(R Z6878 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z340,Z3715,Z340,Z340⟩,⟨(R Z1358 u82 82),(R Z5037 u112 112),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2081,(R Z5978 u68 68),Z2081,Z2081⟩,⟨(R Z2864 u24 24),(R Z7076 u82 82),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3979 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1529,(R Z5134 u78 78),Z1529,Z1529⟩,⟨(R u43 Z2245 43),(R (R Z6332 u82 82) u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3108 45),(R Z7420 u82 82),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4402 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,Z5281,Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R Z6676 u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3262,Z7604,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3555,(R Z7833 u116 116),(R u65 Z227 65)⟩,⟨(R u88 Z1237 88),(R Z4844 u112 112),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1992,(R Z5746 u112 112),Z1992,Z1992⟩,⟨Z2775,(R Z6935 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z362 16),Z3769,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1442 92),(R Z5067 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6052,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z7152,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4121 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5160 u78 78) u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2307 45),Z6418,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3169,(R Z7460 u82 82),Z3169,Z3169⟩⟩,⟨⟨Z1065,Z4596,Z1065,Z1065⟩,⟨(R u107 Z1815 107),Z5441,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z6739 u68 68),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u32 Z3279 32),Z7629,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z3284 32),(R Z7700 u116 116),(R u1 Z4 1)⟩,⟨Z1083,Z4616,Z1083,Z1083⟩,⟨(R u107 Z1830 107),(R Z5494 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),(R Z6760 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3566,Z7839,(R u65 Z239 65)⟩,⟨(R (R u88 Z1251 88) u96 96),Z4879,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2003,(R Z5797 u112 112),Z2003,Z2003⟩,⟨Z2781,(R (R Z6941 u82 82) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u88 Z382 88),Z3795,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1467,(R Z5072 u78 78),Z1467,Z1467⟩,⟨Z2176,Z6068,Z2176,Z2176⟩,⟨Z2946,(R Z7189 u82 82),Z2946,Z2946⟩⟩,⟨⟨(R Z665 u78 78),(R Z4132 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1574 32),(R Z5165 u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2312 45),(R Z6430 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3180,(R Z7470 u82 82),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z7729,(R u65 Z27 65)⟩,⟨Z1115,(R Z4684 u124 124),Z1115,Z1115⟩,⟨(R Z1885 u68 68),(R Z5554 u112 112),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R (R Z2626 u83 83) u116 116),(R Z6812 u68 68),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩⟩,⟨⟨Z277,Z3617,Z277,Z277⟩,⟨Z1301,(R Z4910 u78 78),Z1301,Z1301⟩,⟨Z2047,(R Z5838 u112 112),Z2047,Z2047⟩,⟨Z2818,Z6983,Z2818,Z2818⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1497,(R Z5104 u78 78),Z1497,Z1497⟩,⟨Z2206,Z6140,Z2206,Z2206⟩,⟨Z2990,Z7247,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4169 u78 78) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1609,(R Z5181 u78 78),Z1609,Z1609⟩,⟨(R u109 Z2328 109),Z6576,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,(R Z7499 u83 83),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,Z7783,(R u1 Z45 1)⟩,⟨Z1160,Z4716,Z1160,Z1160⟩,⟨Z1956,(R Z5603 u112 112),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6854 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,Z3683,Z321,Z321⟩,⟨(R Z1328 u28 28),Z4955,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2063,(R Z5865 u112 112),Z2063,Z2063⟩,⟨Z2840,Z7024,Z2840,Z2840⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,(R (R Z5122 u78 78) u112 112),Z1517,Z1517⟩,⟨(R u107 Z2234 107),(R Z6298 u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7292,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4246,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1629 32),Z5223,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6624,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3239,Z7582,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3517,Z7806,(R Z165 u20 20)⟩,⟨(R u88 Z1184 88),(R (R Z4763 u78 78) u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1981,(R Z5698 u112 112),Z1981,Z1981⟩,⟨Z2757,(R Z6886 u82 82),Z2757,Z2757⟩⟩,⟨⟨Z347,Z3735,Z347,Z347⟩,⟨(R Z1381 u28 28),(R Z5049 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2091,(R Z6005 u68 68),Z2091,Z2091⟩,⟨(R u88 Z2870 88),Z7098,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z565,(R Z4032 u112 112),Z565,Z565⟩,⟨(R u32 Z1534 32),(R Z5140 u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u43 Z2250 43),(R Z6346 u82 82),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3134 109),(R Z7438 u82 82),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4452 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1771,(R Z5303 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6710,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3267,Z7617,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3314 u96 96) u112 112),Z7704,(R u1 Z11 1)⟩,⟨Z1093,Z4628,Z1093,Z1093⟩,⟨Z1849,(R Z5501 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R (R Z6784 u68 68) u82 82),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3574,(R Z7845 u116 116),Z261⟩,⟨Z1270,(R (R Z4895 u112 112) u124 124),Z1270,Z1270⟩,⟨Z2020,(R (R Z5808 u112 112) u124 124),Z2020,Z2020⟩,⟨Z2785,(R Z6945 u82 82),Z2785,Z2785⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3811,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1474,(R Z5091 u78 78),Z1474,Z1474⟩,⟨Z2192,Z6078,Z2192,Z2192⟩,⟨Z2958,(R Z7196 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z688,(R Z4140 u78 78),Z688,Z688⟩,⟨(R u32 Z1578 32),(R (R Z5169 u78 78) u124 124),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2316 109),Z6442,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3185,(R Z7476 u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7770,(R u65 Z31 65)⟩,⟨(R u88 Z1123 88),(R Z4695 u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R (R Z1889 u68 68) u116 116),(R Z5572 u112 112),(R (R Z1889 u68 68) u116 116),(R (R Z1889 u68 68) u116 116)⟩,⟨Z2649,(R Z6830 u68 68),Z2649,Z2649⟩⟩,⟨⟨Z289,Z3632,Z289,Z289⟩,⟨Z1306,(R Z4915 u78 78),Z1306,Z1306⟩,⟨Z2051,(R (R Z5844 u112 112) u124 124),Z2051,Z2051⟩,⟨Z2823,Z7001,Z2823,Z2823⟩⟩,⟨⟨Z483,Z3858,Z483,Z483⟩,⟨Z1501,(R Z5109 u78 78),Z1501,Z1501⟩,⟨(R u43 Z2216 43),(R Z6176 u82 82),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2995 u124 124),Z7261,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4174 u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1613,(R (R Z5185 u78 78) u112 112),Z1613,Z1613⟩,⟨(R u45 Z2332 45),(R Z6584 u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,(R Z7532 u83 83),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3488,(R Z7788 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z1164,Z4738,Z1164,Z1164⟩,⟨Z1964,(R Z5638 u112 112),Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z6867 u68 68),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z330,Z3691,Z330,Z330⟩,⟨(R u92 Z1337 92),(R Z4974 u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2067,(R Z5869 u124 124),Z2067,Z2067⟩,⟨Z2845,Z7031,Z2845,Z2845⟩⟩,⟨⟨(R u43 Z528 43),Z3881,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u32 Z1521 32),(R Z5126 u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u107 Z2238 107),(R Z6316 u82 82),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,(R (R Z7410 u82 82) u83 83),Z3063,Z3063⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4350 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5247,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6634 u116 116),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3246,Z7597,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3524,(R Z7818 u116 116),(R u1 Z195 1)⟩,⟨Z1194,(R Z4767 u78 78),Z1194,Z1194⟩,⟨Z1985,(R Z5720 u112 112),Z1985,Z1985⟩,⟨Z2762,Z6898,Z2762,Z2762⟩⟩,⟨⟨Z352,Z3760,Z352,Z352⟩,⟨(R u92 Z1387 92),(R Z5059 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2099 u112 112),(R (R Z6010 u68 68) u116 116),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u88 Z2881 88),Z7137,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u92 Z607 92),Z4074,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1544,(R Z5144 u78 78),Z1544,Z1544⟩,⟨(R u107 Z2272 107),(R Z6368 u83 83),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),(R Z7453 u82 82),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z962,Z4478,Z962,Z962⟩,⟨Z1778,Z5309,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6720 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u32 Z3271 32),Z7621,(R u32 Z3271 32),(R u32 Z3271 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7710,(R u65 Z19 65)⟩,⟨Z1101,Z4648,Z1101,Z1101⟩,⟨Z1857,Z5515,Z1857,Z1857⟩,⟨(R u113 Z2554 113),(R (R Z6789 u68 68) u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z266,Z3593,Z7851,Z266⟩,⟨Z1279,Z4899,Z1279,Z1279⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨Z2796,Z6962,Z2796,Z2796⟩⟩,⟨⟨Z429,Z3818,Z429,Z429⟩,⟨Z1487,(R Z5096 u78 78),Z1487,Z1487⟩,⟨Z2198,Z6088,Z2198,Z2198⟩,⟨Z2965,Z7218,Z2965,Z2965⟩⟩,⟨⟨Z761,(R Z4148 u78 78),Z761,Z761⟩,⟨(R u32 Z1582 32),(R (R Z5173 u78 78) u112 112),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2320 109),Z6504,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R (R Z7482 u82 82) u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7775,(R u1 Z36 1)⟩,⟨Z1131,(R (R Z4699 u112 112) u124 124),Z1131,Z1131⟩,⟨(R u109 Z1924 109),(R (R Z5578 u112 112) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R Z6836 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z296,Z3641,Z296,Z296⟩,⟨Z1314,(R Z4919 u78 78),Z1314,Z1314⟩,⟨Z2055,(R Z5851 u124 124),Z2055,Z2055⟩,⟨Z2831,Z7005,Z2831,Z2831⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1506,(R Z5113 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2225 43),Z6198,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3002 43),Z7274,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4182 u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1617,(R Z5189 u78 78),Z1617,Z1617⟩,⟨(R u45 Z2336 45),Z6596,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,(R Z7536 u83 83),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7793,(R u1 Z102 1)⟩,⟨Z1168,(R Z4754 u78 78),Z1168,Z1168⟩,⟨Z1969,(R Z5646 u112 112),Z1969,Z1969⟩,⟨Z2737,(R Z6872 u68 68),Z2737,Z2737⟩⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨(R u92 Z1346 92),(R Z5024 u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2076,(R Z5954 u68 68),Z2076,Z2076⟩,⟨Z2852,Z7036,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z545 107),Z3885,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1526,(R Z5131 u78 78),Z1526,Z1526⟩,⟨Z2242,(R Z6326 u82 82),Z2242,Z2242⟩,⟨(R Z3077 u28 28),(R Z7417 u82 82),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨Z901,Z4388,Z901,Z901⟩,⟨Z1731,Z5267,Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3259,Z7601,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3540,(R Z7826 u116 116),(R u65 Z221 65)⟩,⟨(R u88 Z1231 88),Z4815,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1989,(R Z5743 u112 112),Z1989,Z1989⟩,⟨Z2771,Z6913,Z2771,Z2771⟩⟩,⟨⟨Z357,Z3764,Z357,Z357⟩,⟨(R u92 Z1393 92),(R Z5064 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6042 u82 82),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,Z7141,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z628 45),(R Z4104 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1563,(R Z5157 u78 78),Z1563,Z1563⟩,⟨(R u45 Z2299 45),Z6406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z7457 u82 82),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1057,(R Z4534 u112 112),Z1057,Z1057⟩,⟨Z1782,Z5437,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6727 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3276,(R Z7626 u116 116),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7721,(R u65 Z23 65)⟩,⟨Z1105,(R Z4675 u112 112),Z1105,Z1105⟩,⟨Z1863,(R Z5529 u124 124),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R (R Z6797 u68 68) u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3613,Z270,Z270⟩,⟨Z1286,(R Z4906 u78 78),Z1286,Z1286⟩,⟨Z2041,(R Z5828 u112 112),Z2041,Z2041⟩,⟨Z2809,Z6967,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R Z5100 u78 78),Z1493,Z1493⟩,⟨Z2202,Z6100,Z2202,Z2202⟩,⟨Z2971,Z7240,Z2971,Z2971⟩⟩,⟨⟨(R Z773 u80 80),(R Z4162 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1587,(R Z5177 u78 78),Z1587,Z1587⟩,⟨(R u109 Z2324 109),Z6532,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3199,(R Z7487 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,Z7779,(R u1 Z41 1)⟩,⟨Z1141,(R Z4704 u112 112),Z1141,Z1141⟩,⟨Z1939,(R Z5584 u124 124),Z1939,Z1939⟩,⟨(R u49 Z2700 49),(R Z6850 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z300,Z3658,Z300,Z300⟩,⟨Z1324,(R Z4932 u112 112),Z1324,Z1324⟩,⟨Z2059,(R Z5856 u112 112),Z2059,Z2059⟩,⟨Z2836,Z7012,Z2836,Z2836⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1513,(R Z5118 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2229 107),Z6218,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3019 43),(R Z7283 u116 116),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u16 Z792 16),Z4224,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1621 u96 96),Z5213,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2360 109),Z6600,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3235,(R Z7554 u83 83),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z159,Z3501,Z7802,Z159⟩,⟨(R u88 Z1177 88),(R Z4759 u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1975,(R Z5658 u112 112),Z1975,Z1975⟩,⟨Z2750,(R Z6879 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z341,Z3716,Z341,Z341⟩,⟨Z1360,Z5038,Z1360,Z1360⟩,⟨Z2082,(R Z5994 u68 68),Z2082,Z2082⟩,⟨(R Z2865 u24 24),(R Z7078 u82 82),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3980 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1530 32),(R (R Z5135 u78 78) u124 124),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u43 Z2246 43),(R Z6334 u82 82),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3115 45),(R Z7421 u82 82),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4404 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,(R Z5287 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6694,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3263,Z7606,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3559,(R Z7834 u116 116),(R u65 Z231 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z4854 u112 112),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1993,(R Z5750 u124 124),Z1993,Z1993⟩,⟨Z2776,(R Z6937 u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z364 16),Z3773,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z5068 u78 78) u112 112),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6058,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7158 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4122 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5161 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2308 45),Z6420,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3171,(R Z7462 u82 82),Z3171,Z3171⟩⟩,⟨⟨Z1067,Z4600,Z1067,Z1067⟩,⟨(R u107 Z1818 107),(R Z5449 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R Z6742 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3280 32),Z7631,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3292,Z7701,(R u1 Z5 1)⟩,⟨Z1089,Z4620,Z1089,Z1089⟩,⟨Z1833,(R Z5496 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2526 49),(R Z6763 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3569,Z7841,Z247⟩,⟨Z1254,(R Z4884 u112 112),Z1254,Z1254⟩,⟨Z2006,Z5798,Z2006,Z2006⟩,⟨Z2782,(R Z6942 u82 82),Z2782,Z2782⟩⟩,⟨⟨Z383,Z3797,Z383,Z383⟩,⟨Z1468,(R Z5088 u78 78),Z1468,Z1468⟩,⟨Z2177,Z6070,Z2177,Z2177⟩,⟨Z2949,(R Z7191 u82 82),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z682 16),(R Z4134 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1575 32),(R Z5166 u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,(R Z7473 u82 82),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,Z7731,(R u65 Z28 65)⟩,⟨(R Z1116 u24 24),Z4688,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1886 u68 68) u116 116),(R Z5561 u112 112),(R (R Z1886 u68 68) u116 116),(R (R Z1886 u68 68) u116 116)⟩,⟨Z2633,(R Z6814 u68 68),Z2633,Z2633⟩⟩,⟨⟨Z283,Z3618,Z283,Z283⟩,⟨Z1302,(R Z4912 u78 78),Z1302,Z1302⟩,⟨Z2048,Z5839,Z2048,Z2048⟩,⟨Z2819,Z6988,Z2819,Z2819⟩⟩,⟨⟨Z476,Z3831,Z476,Z476⟩,⟨Z1498,(R Z5106 u78 78),Z1498,Z1498⟩,⟨(R u43 Z2212 43),Z6156,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2991,Z7257,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4170 u78 78) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1610,(R Z5182 u78 78),Z1610,Z1610⟩,⟨Z2329,Z6578,Z2329,Z2329⟩,⟨Z3204,(R Z7513 u83 83),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3447,Z7784,(R u65 Z66 65)⟩,⟨Z1161,(R Z4724 u124 124),Z1161,Z1161⟩,⟨Z1959,(R Z5605 u124 124),Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z6855 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z322,Z3684,Z322,Z322⟩,⟨(R Z1330 u28 28),(R Z4961 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2064,(R (R Z5866 u112 112) u124 124),Z2064,Z2064⟩,⟨Z2841,Z7026,Z2841,Z2841⟩⟩,⟨⟨(R Z511 u78 78),Z3878,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,(R Z5123 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2235 107),(R Z6300 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),(R (R Z7402 u82 82) u83 83),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4248,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5224,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6628,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3241,(R Z7583 u116 116),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3519,Z7807,(R Z166 u20 20)⟩,⟨Z1188,(R Z4764 u78 78),Z1188,Z1188⟩,⟨Z1982,(R (R Z5699 u112 112) u124 124),Z1982,Z1982⟩,⟨Z2758,Z6888,Z2758,Z2758⟩⟩,⟨⟨Z349,Z3756,Z349,Z349⟩,⟨(R Z1382 u28 28),(R Z5050 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2094,(R Z6006 u68 68),Z2094,Z2094⟩,⟨(R u88 Z2875 88),Z7103,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,⟨(R u32 Z1535 32),(R Z5141 u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u43 Z2251 43),(R Z6348 u82 82),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3137 109),(R Z7440 u82 82),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z958 u20 20),Z4456,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1772,(R (R Z5304 u112 112) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6712,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u32 Z3268 32),(R Z7618 u116 116),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3315 u96 96) u112 112) u124 124),Z7705,(R u1 Z14 1)⟩,⟨Z1094,(R Z4632 u112 112),Z1094,Z1094⟩,⟨Z1850,(R Z5502 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R (R Z6786 u68 68) u82 82),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z3575,(R Z7847 u116 116),Z263⟩,⟨Z1275,(R Z4896 u112 112),Z1275,Z1275⟩,⟨Z2021,(R Z5809 u112 112),Z2021,Z2021⟩,⟨Z2786,(R Z6950 u83 83),Z2786,Z2786⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1475,(R Z5093 u78 78),Z1475,Z1475⟩,⟨Z2195,Z6080,Z2195,Z2195⟩,⟨Z2959,(R Z7198 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z696,(R Z4142 u78 78),Z696,Z696⟩,⟨(R u32 Z1579 32),(R Z5170 u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2317 109),Z6446,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3186,(R Z7477 u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7771 u116 116),(R u65 Z32 65)⟩,⟨(R u88 Z1124 88),(R Z4696 u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1890,Z5573,Z1890,Z1890⟩,⟨(R Z2650 u20 20),(R Z6833 u68 68),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z292,Z3633,Z292,Z292⟩,⟨Z1307,(R (R Z4916 u78 78) u112 112),Z1307,Z1307⟩,⟨Z2052,(R Z5845 u112 112),Z2052,Z2052⟩,⟨Z2827,Z7002,Z2827,Z2827⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨Z1503,(R (R Z5110 u78 78) u112 112),Z1503,Z1503⟩,⟨(R u43 Z2222 43),(R Z6178 u83 83),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2996 u124 124),Z7263,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4176 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1614,(R (R Z5186 u78 78) u112 112),Z1614,Z1614⟩,⟨(R u45 Z2333 45),Z6586,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3208,(R Z7533 u83 83),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R Z7789 u116 116),(R u1 Z89 1)⟩,⟨Z1165,(R Z4746 u112 112),Z1165,Z1165⟩,⟨Z1965,(R Z5643 u112 112),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R (R Z6869 u68 68) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,Z3694,Z331,Z331⟩,⟨Z1340,(R Z4986 u112 112),Z1340,Z1340⟩,⟨Z2068,(R Z5870 u124 124),Z2068,Z2068⟩,⟨Z2846,Z7032,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),Z3882,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1522 32),(R Z5127 u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u107 Z2239 107),(R Z6318 u82 82),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3073,(R Z7412 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4351 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5253 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6638,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,Z7598,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3525,Z7819,(R u1 Z199 1)⟩,⟨(R Z1200 u83 83),(R Z4779 u112 112),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1986,(R Z5727 u112 112),Z1986,Z1986⟩,⟨Z2763,Z6900,Z2763,Z2763⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨(R u92 Z1389 92),(R Z5060 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2100 u112 112),(R Z6014 u68 68),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u88 Z2882 88),Z7138,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4101 u112 112),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1550,(R (R Z5145 u78 78) u124 124),Z1550,Z1550⟩,⟨(R u107 Z2277 107),(R Z6378 u83 83),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),(R Z7454 u82 82),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1042,Z4484,Z1042,Z1042⟩,⟨Z1779,Z5418,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6722 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3272,Z7622,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z7712,(R u65 Z20 65)⟩,⟨Z1102,(R Z4654 u112 112),Z1102,Z1102⟩,⟨Z1858,(R Z5516 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z6790 u68 68) u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3596,Z7852,Z267⟩,⟨Z1281,Z4900,Z1281,Z1281⟩,⟨Z2034,(R Z5818 u112 112),Z2034,Z2034⟩,⟨Z2797,Z6963,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1488,(R (R Z5097 u78 78) u112 112),Z1488,Z1488⟩,⟨Z2199,Z6090,Z2199,Z2199⟩,⟨Z2966,Z7223,Z2966,Z2966⟩⟩,⟨⟨Z764,(R Z4154 u78 78),Z764,Z764⟩,⟨Z1583,(R Z5174 u78 78),Z1583,Z1583⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3196,(R Z7483 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7776,(R u1 Z38 1)⟩,⟨(R u88 Z1135 88),(R (R Z4700 u112 112) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1925 109),(R Z5579 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z6837 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3652,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(R Z4920 u78 78),Z1315,Z1315⟩,⟨Z2056,(R Z5853 u112 112),Z2056,Z2056⟩,⟨Z2833,Z7006,Z2833,Z2833⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨Z1507,(R Z5114 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2226 107),Z6204,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),(R Z7278 u116 116),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4184 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1618,(R (R Z5190 u78 78) u124 124),Z1618,Z1618⟩,⟨(R u45 Z2337 45),Z6597,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3220,(R Z7538 u83 83),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z7795,(R u65 Z125 65)⟩,⟨(R Z1170 u24 24),(R Z4755 u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1970,(R Z5647 u124 124),Z1970,Z1970⟩,⟨Z2746,(R Z6873 u68 68),Z2746,Z2746⟩⟩,⟨⟨Z335,Z3712,Z335,Z335⟩,⟨(R u92 Z1349 92),Z5025,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2078,(R (R Z5970 u68 68) u82 82),Z2078,Z2078⟩,⟨Z2854,(R Z7069 u82 82),Z2854,Z2854⟩⟩,⟨⟨(R u107 Z547 107),Z3886,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1527,(R Z5132 u78 78),Z1527,Z1527⟩,⟨(R u43 Z2243 43),(R Z6328 u82 82),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3078 u28 28),(R (R Z7418 u82 82) u116 116),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R Z904 u20 20),Z4392,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1742,Z5278,Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z6662,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3260,Z7602,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3543,Z7828,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z4821 u112 112),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1990,(R (R Z5744 u112 112) u124 124),Z1990,Z1990⟩,⟨Z2772,Z6916,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z358 16),Z3765,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1412 u83 83),(R Z5065 u78 78),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6044 u82 82),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z7142,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4108,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5158 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2300 45),Z6414,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3153,(R Z7458 u82 82),Z3153,Z3153⟩⟩,⟨⟨Z1063,(R Z4536 u112 112),Z1063,Z1063⟩,⟨(R u43 Z1789 43),(R Z5438 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6729 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u32 Z3277 32),Z7627,(R u32 Z3277 32),(R u32 Z3277 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,Z7722,(R u65 Z24 65)⟩,⟨Z1112,(R Z4676 u112 112),Z1112,Z1112⟩,⟨Z1864,(R Z5537 u112 112),Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R (R Z6800 u68 68) u83 83),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z272,Z3614,Z272,Z272⟩,⟨Z1287,(R Z4907 u78 78),Z1287,Z1287⟩,⟨Z2043,(R (R Z5829 u112 112) u124 124),Z2043,Z2043⟩,⟨Z2810,Z6968,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1494,(R Z5101 u78 78),Z1494,Z1494⟩,⟨Z2203,(R Z6110 u82 82),Z2203,Z2203⟩,⟨Z2978,Z7242,Z2978,Z2978⟩⟩,⟨⟨(R Z774 u80 80),(R Z4164 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1590,(R (R Z5178 u78 78) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2325 109),Z6569,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3200,(R Z7488 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3403,Z7780,(R u1 Z42 1)⟩,⟨(R Z1146 u82 82),(R Z4706 u112 112),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1943,(R Z5585 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z6851 u68 68) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z3672,Z310,Z310⟩,⟨Z1325,(R Z4934 u124 124),Z1325,Z1325⟩,⟨Z2060,Z5859,Z2060,Z2060⟩,⟨Z2837,Z7016,Z2837,Z2837⟩⟩,⟨⟨(R Z507 u78 78),Z3873,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1514,(R Z5119 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2230 107),Z6220,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R Z7286 u116 116),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4234 u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R Z1622 u96 96),(R Z5217 u112 112),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 Z2361 109),Z6608,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3236,(R Z7566 u83 83),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3503,(R Z7803 u116 116),(R Z162 u20 20)⟩,⟨(R u88 Z1178 88),(R Z4760 u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1976,(R Z5660 u124 124),Z1976,Z1976⟩,⟨Z2754,(R Z6880 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z343,Z3719,Z343,Z343⟩,⟨Z1371,(R Z5042 u112 112),Z1371,Z1371⟩,⟨Z2085,(R Z5996 u68 68),Z2085,Z2085⟩,⟨(R Z2866 u24 24),(R Z7079 u82 82),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4029 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1531 32),(R Z5136 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u43 Z2247 43),(R Z6336 u82 82),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),(R Z7422 u82 82),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z908,(R Z4410 u124 124),Z908,Z908⟩,⟨Z1768,(R Z5293 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2502 49),Z6696,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3264,Z7608,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3560,(R Z7836 u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4858,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1994,Z5789,Z1994,Z1994⟩,⟨Z2777,(R Z6938 u82 82),Z2777,Z2777⟩⟩,⟨⟨Z366,Z3774,Z366,Z366⟩,⟨(R u92 (R u84 Z1453 84) 92),(R Z5069 u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2155,Z6065,Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z7159,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4123 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5162 u78 78) u124 124),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2309 45),Z6422,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3173,(R Z7464 u82 82),Z3173,Z3173⟩⟩,⟨⟨Z1068,(R Z4604 u112 112),Z1068,Z1068⟩,⟨(R u107 Z1819 107),(R Z5459 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z6744 u68 68),Z2522,Z2522⟩,⟨Z3281,Z7632,Z3281,Z3281⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3312 u96 96) u124 124),Z7702,(R u1 Z7 1)⟩,⟨Z1090,Z4624,Z1090,Z1090⟩,⟨Z1837,(R Z5499 u112 112),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R (R Z6780 u68 68) u82 82),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z3570,Z7842,Z256⟩,⟨Z1255,(R Z4889 u112 112),Z1255,Z1255⟩,⟨Z2017,(R Z5802 u112 112),Z2017,Z2017⟩,⟨Z2783,(R Z6943 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z389 88),Z3799,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1472,(R Z5089 u78 78),Z1472,Z1472⟩,⟨Z2178,Z6072,Z2178,Z2178⟩,⟨Z2950,(R Z7193 u82 82),Z2950,Z2950⟩⟩,⟨⟨(R u16 Z683 16),(R Z4136 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1576 32),(R (R Z5167 u78 78) u112 112),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,(R (R Z7474 u82 82) u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7732,(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),Z4692,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1887 u68 68) u116 116),Z5566,(R (R Z1887 u68 68) u116 116),(R (R Z1887 u68 68) u116 116)⟩,⟨Z2639,(R Z6816 u68 68),Z2639,Z2639⟩⟩,⟨⟨Z285,Z3619,Z285,Z285⟩,⟨Z1304,(R Z4913 u78 78),Z1304,Z1304⟩,⟨Z2049,Z5842,Z2049,Z2049⟩,⟨Z2821,Z6989,Z2821,Z2821⟩⟩,⟨⟨Z478,Z3847,Z478,Z478⟩,⟨Z1499,(R Z5107 u78 78),Z1499,Z1499⟩,⟨(R u43 Z2213 43),Z6168,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2993 u124 124),Z7259,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (R Z4171 u78 78) u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1611,(R (R Z5183 u78 78) u112 112),Z1611,Z1611⟩,⟨(R u45 Z2330 45),Z6580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,(R Z7521 u83 83),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z7786,(R u65 Z68 65)⟩,⟨Z1162,(R Z4733 u78 78),Z1162,Z1162⟩,⟨Z1961,Z5606,Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R Z6857 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z323,Z3686,Z323,Z323⟩,⟨(R u92 Z1334 92),(R Z4963 u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2065,(R (R Z5867 u112 112) u124 124),Z2065,Z2065⟩,⟨Z2842,(R Z7027 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1519,(R (R Z5124 u78 78) u124 124),Z1519,Z1519⟩,⟨(R u107 Z2236 107),(R Z6306 u82 82),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3047 u124 124),(R (R Z7405 u82 82) u83 83),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5230 u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6630,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3242,Z7584,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3521,Z7814,(R Z167 u20 20)⟩,⟨Z1189,(R (R Z4765 u78 78) u124 124),Z1189,Z1189⟩,⟨Z1983,(R Z5700 u112 112),Z1983,Z1983⟩,⟨Z2759,Z6892,Z2759,Z2759⟩⟩,⟨⟨Z350,Z3758,Z350,Z350⟩,⟨(R Z1383 u28 28),Z5053,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2096 u112 112),(R Z6007 u68 68),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u88 Z2876 88),Z7119,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4050 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1536,(R Z5142 u78 78),Z1536,Z1536⟩,⟨(R u43 Z2252 43),(R Z6350 u83 83),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3139 109),(R Z7442 u82 82),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4460 u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1774,(R Z5305 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R (R Z6716 u68 68) u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3269,Z7619,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3316 u96 96) u112 112) u124 124),Z7706,(R u1 Z16 1)⟩,⟨Z1095,Z4636,Z1095,Z1095⟩,⟨Z1853,(R Z5506 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z6787 u68 68) u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z264,Z3589,(R Z7848 u116 116),Z264⟩,⟨Z1276,(R Z4897 u112 112),Z1276,Z1276⟩,⟨Z2022,(R Z5810 u112 112),Z2022,Z2022⟩,⟨Z2787,(R Z6953 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1477,(R Z5094 u78 78),Z1477,Z1477⟩,⟨Z2196,(R Z6082 u116 116),Z2196,Z2196⟩,⟨Z2961,(R Z7200 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z724,(R Z4144 u78 78),Z724,Z724⟩,⟨(R u32 Z1580 32),(R Z5171 u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2318 109),Z6448,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3188,(R Z7478 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7772,(R u65 Z34 65)⟩,⟨(R u88 Z1125 88),(R (R Z4697 u112 112) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1892 45),Z5576,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u20 20),(R (R Z6834 u68 68) u116 116),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z294 u78 78),Z3635,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1312,(R Z4917 u78 78),Z1312,Z1312⟩,⟨Z2053,(R Z5846 u112 112),Z2053,Z2053⟩,⟨Z2828,Z7003,Z2828,Z2828⟩⟩,⟨⟨Z488,Z3860,Z488,Z488⟩,⟨Z1504,(R Z5111 u78 78),Z1504,Z1504⟩,⟨(R u43 Z2223 43),Z6182,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2997,Z7264,Z2997,Z2997⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (R Z4178 u78 78) u124 124),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1615,(R (R Z5187 u78 78) u124 124),Z1615,Z1615⟩,⟨(R u45 Z2334 45),Z6588,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R (R Z7534 u83 83) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7790 u116 116),(R u1 Z91 1)⟩,⟨Z1166,(R Z4751 u78 78),Z1166,Z1166⟩,⟨Z1966,(R (R Z5644 u112 112) u124 124),Z1966,Z1966⟩,⟨Z2731,(R Z6870 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z332,Z3707,Z332,Z332⟩,⟨Z1343,(R Z4997 u112 112),Z1343,Z1343⟩,⟨Z2069,Z5871,Z2069,Z2069⟩,⟨Z2848,Z7033,Z2848,Z2848⟩⟩,⟨⟨(R u43 Z532 43),Z3883,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u32 Z1523 32),(R Z5129 u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u107 Z2240 107),(R Z6320 u82 82),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3074 u28 28),(R Z7414 u82 82),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4352 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5257,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u16 Z2455 16),(R Z6654 u116 116),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3255,Z7599,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3528,Z7821,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4808 u112 112),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1987,(R Z5733 u112 112),Z1987,Z1987⟩,⟨Z2768,Z6904,Z2768,Z2768⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨(R u92 Z1390 92),(R Z5061 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2101 u112 112),(R Z6016 u68 68),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u88 Z2886 88),Z7139,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z618,(R Z4102 u112 112),Z618,Z618⟩,⟨Z1552,(R Z5146 u78 78),Z1552,Z1552⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z6382 u83 83) u116 116),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u109 Z3147 109),(R Z7455 u82 82),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1044,Z4492,Z1044,Z1044⟩,⟨Z1780,(R Z5426 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6724 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u32 Z3273 32),(R Z7623 u116 116),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7714,(R u65 Z21 65)⟩,⟨Z1103,(R Z4656 u112 112),Z1103,Z1103⟩,⟨Z1859,Z5521,Z1859,Z1859⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R Z6791 u68 68) u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z268,Z3601,Z268,Z268⟩,⟨Z1283,(R Z4901 u124 124),Z1283,Z1283⟩,⟨Z2035,Z5819,Z2035,Z2035⟩,⟨Z2807,Z6965,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z437 65),Z3821,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1489,(R Z5098 u78 78),Z1489,Z1489⟩,⟨Z2200,Z6094,Z2200,Z2200⟩,⟨Z2968,Z7226,Z2968,Z2968⟩⟩,⟨⟨Z767,(R Z4156 u78 78),Z767,Z767⟩,⟨Z1584,(R (R Z5175 u78 78) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3197,(R Z7484 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R Z7777 u116 116),(R u1 Z39 1)⟩,⟨(R u88 Z1136 88),(R Z4702 u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1930 109),(R Z5580 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z6838 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3654,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,Z4922,Z1316,Z1316⟩,⟨Z2057,(R (R Z5854 u112 112) u124 124),Z2057,Z2057⟩,⟨Z2834,Z7007,Z2834,Z2834⟩⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,⟨Z1509,(R Z5115 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2227 107),Z6210,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),Z7281,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4186 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1619 u96 96),(R (R Z5191 u78 78) u124 124),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 Z2338 45),Z6598,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3232,(R Z7546 u83 83),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,Z7796,(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R Z4756 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,Z5648,Z1972,Z1972⟩,⟨Z2748,(R (R Z6877 u68 68) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z336,Z3713,Z336,Z336⟩,⟨Z1352,(R Z5031 u112 112),Z1352,Z1352⟩,⟨Z2079,(R (R Z5972 u68 68) u82 82),Z2079,Z2079⟩,⟨Z2857,(R Z7073 u82 82),Z2857,Z2857⟩⟩,⟨⟨(R u107 Z548 107),(R Z3978 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1528,(R (R Z5133 u78 78) u112 112),Z1528,Z1528⟩,⟨(R u43 Z2244 43),(R (R Z6330 u82 82) u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R Z7419 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z905 u20 20),Z4400,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1754,(R Z5280 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6670,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3261,Z7603,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3553,Z7832,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4833 u112 112),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1991,(R Z5745 u112 112),Z1991,Z1991⟩,⟨Z2774,(R Z6933 u82 82),Z2774,Z2774⟩⟩,⟨⟨Z360,Z3767,Z360,Z360⟩,⟨(R u92 (R u84 Z1441 84) 92),(R Z5066 u78 78),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6050,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),Z7144,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z639,Z4116,Z639,Z639⟩,⟨(R Z1567 u96 96),(R Z5159 u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u45 Z2301 45),Z6416,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z7459 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z1064,Z4592,Z1064,Z1064⟩,⟨(R u43 Z1802 43),(R Z5440 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),(R Z6730 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3278,Z7628,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R Z7723 u116 116),(R u65 Z25 65)⟩,⟨Z1113,Z4678,Z1113,Z1113⟩,⟨Z1874,Z5538,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R Z6807 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z273,Z3615,Z273,Z273⟩,⟨Z1292,(R Z4908 u78 78),Z1292,Z1292⟩,⟨Z2044,(R Z5830 u112 112),Z2044,Z2044⟩,⟨Z2815,Z6969,Z2815,Z2815⟩⟩,⟨⟨Z455,Z3828,Z455,Z455⟩,⟨Z1495,(R Z5102 u78 78),Z1495,Z1495⟩,⟨Z2204,(R Z6112 u82 82),Z2204,Z2204⟩,⟨Z2979,Z7244,Z2979,Z2979⟩⟩,⟨⟨(R Z775 u80 80),(R Z4166 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1592,(R Z5179 u78 78),Z1592,Z1592⟩,⟨(R u109 Z2326 109),Z6572,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,(R Z7490 u83 83),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,Z7781,(R u1 Z43 1)⟩,⟨Z1148,(R Z4708 u112 112),Z1148,Z1148⟩,⟨Z1953,Z5587,Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R Z6852 u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z316,Z3680,Z316,Z316⟩,⟨Z1326,Z4935,Z1326,Z1326⟩,⟨Z2061,(R (R Z5863 u112 112) u124 124),Z2061,Z2061⟩,⟨Z2838,(R Z7022 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z508 u78 78),Z3874,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1515,(R Z5120 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2232 107),Z6230,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7288,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z4236 u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R Z1623 u96 96),Z5218,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 Z2363 109),Z6616,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7579,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z163,Z3505,Z7804,Z163⟩,⟨(R u88 Z1182 88),(R Z4761 u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1979,Z5662,Z1979,Z1979⟩,⟨Z2755,(R Z6882 u68 68),Z2755,Z2755⟩⟩,⟨⟨Z344,Z3722,Z344,Z344⟩,⟨Z1374,(R Z5047 u112 112),Z1374,Z1374⟩,⟨Z2087,(R Z6000 u68 68),Z2087,Z2087⟩,⟨Z2868,(R Z7081 u82 82),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z557 107),(R Z4030 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u32 Z1532 32),(R Z5137 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u43 Z2248 43),(R Z6338 u82 82),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3124 45),(R Z7435 u82 82),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z953,Z4448,Z953,Z953⟩,⟨Z1769,Z5294,Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6698,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3265,Z7611,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3563,Z7837,(R u65 Z233 65)⟩,⟨(R u88 Z1243 88),Z4868,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1995,(R Z5791 u112 112),Z1995,Z1995⟩,⟨Z2778,(R Z6939 u82 82),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z368 16),Z3793,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R Z5070 u78 78) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨Z2174,Z6066,Z2174,Z2174⟩,⟨(R u113 Z2937 113),Z7160,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4124 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,(R Z5163 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6426,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3176,(R Z7467 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z1070,Z4608,Z1070,Z1070⟩,⟨(R u107 Z1827 107),(R Z5476 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z6747 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u32 Z3282 32),Z7697,(R u32 Z3282 32),(R u32 Z3282 32)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32332 ok32332)
