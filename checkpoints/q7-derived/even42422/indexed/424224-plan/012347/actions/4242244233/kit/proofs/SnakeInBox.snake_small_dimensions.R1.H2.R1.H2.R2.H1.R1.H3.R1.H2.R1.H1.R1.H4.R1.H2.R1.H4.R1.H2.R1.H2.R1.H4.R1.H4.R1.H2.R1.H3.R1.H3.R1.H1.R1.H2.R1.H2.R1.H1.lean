import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25735 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33880673) (lf 3589) (lf 3589)) (node (lf 31052354215) (lf 13764315330584) (lf 31052354215) (lf 31052354215)) (node (lf 60661447) (lf 15346490689544) (lf 60661447) (lf 60661447)) (node (lf 62770887) (lf 16791473513520) (lf 62770887) (lf 62770887))) (node (node (lf 22722978441) (lf 202053) (lf 22722978441) (lf 22722978441)) (node (lf 8316454338906252) (lf 24472742940) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 6020685853350202382) (lf 14311925768200) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 31871310509) (lf 16798721298488) (lf 31871310509) (lf 31871310509))) (node (node (lf 6581132809) (lf 211867) (lf 6581132809) (lf 6581132809)) (node (lf 15717386773) (lf 17350626701340) (lf 15717386773) (lf 15717386773)) (node (lf 45639) (lf 7329639273875476) (lf 45639) (lf 45639)) (lf 32408720081)) (node (node (lf 41760395) (lf 28505325652) (lf 41760395) (lf 41760395)) (node (lf 66419381) (lf 17065815621678) (lf 66419381) (lf 66419381)) (node (lf 32817757) (lf 13491062736932) (lf 32817757) (lf 32817757)) (lf 6777679273082794040))) (node (node (node (lf 3412485) (lf 211229) (lf 3412485) (lf 3412485)) (node (lf 6587436553) (lf 17340433496088) (lf 6587436553) (lf 6587436553)) (node (lf 31329723081) (lf 15972892200996) (lf 31329723081) (lf 31329723081)) (node (lf 32407670473) (lf 16245742149680) (lf 32407670473) (lf 32407670473))) (node (node (lf 40705675) (lf 217429) (lf 40705675) (lf 40705675)) (node (lf 5444222897855679502) (lf 16516057685020) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15187877453) (lf 7329638200133644) (lf 15187877453) (lf 15187877453)) (node (lf 15195741743) (lf 8319482677219408) (lf 15195741743) (lf 15195741743))) (node (node (lf 27955370120) (lf 13770107686936) (lf 27955370120) (lf 27955370120)) (node (lf 5588619561984085014) (lf 17338547093534) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126687) (lf 12939141607444) (lf 126687) (lf 126687)) (lf 16271074901)) (node (node (lf 7824008685366414) (lf 12388846811152) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 66944695) (lf 17341499883572) (lf 66944695) (lf 66944695)) (node (lf 130783) (lf 22313721894) (lf 130783) (lf 130783)) (lf 33355371))) (node (node (node (lf 43330181) (lf 203051) (lf 43330181) (lf 43330181)) (node (lf 5335924988247821320) (lf 17062862831640) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8247326714725514) (lf 29977280562) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8742248285587624) (lf 13080624921650) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 23257750149) (lf 204131) (lf 23257750149) (lf 23257750149)) (node (lf 29647401) (lf 17479207775260) (lf 29647401) (lf 29647401)) (node (lf 15192072721) (lf 15961736372236) (lf 15192072721) (lf 15192072721)) (lf 32139746991)) (node (node (lf 28635902613) (lf 51167260) (lf 28635902613) (lf 28635902613)) (node (lf 14969385) (lf 8882977021943848) (lf 14969385) (lf 14969385)) (node (lf 56994505) (lf 7329778860313636) (lf 56994505) (lf 56994505)) (lf 33484556981)) (node (node (lf 49689) (lf 8736601314180112) (lf 49689) (lf 49689)) (node (lf 29233) (lf 14183617829964) (lf 29233) (lf 29233)) (node (lf 124611) (lf 8177090283216934) (lf 124611) (lf 124611)) (lf 34021431997))) (node (node (node (lf 52252295) (lf 220469) (lf 52252295) (lf 52252295)) (node (lf 45438603) (lf 17475986537500) (lf 45438603) (lf 45438603)) (node (lf 29715958413) (lf 5780425768183816) (lf 29715958413) (lf 29715958413)) (node (lf 8812479994762410) (lf 16243057784888) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27821153927) (lf 203659) (lf 27821153927) (lf 27821153927)) (node (lf 7664330277) (lf 27674057756) (lf 7664330277) (lf 7664330277)) (node (lf 108227) (lf 8600948529221644) (lf 108227) (lf 108227)) (lf 17343766065)) (node (node (lf 48049811) (lf 17343526271022) (lf 48049811) (lf 48049811)) (node (lf 50161323) (lf 33868019808) (lf 50161323) (lf 50161323)) (node (lf 128733) (lf 16789594464292) (lf 128733) (lf 128733)) (lf 65400551)) (node (node (lf 30783396517) (lf 8458287431325712) (lf 30783396517) (lf 30783396517)) (node (lf 30791799493) (lf 16521157984340) (lf 30791799493) (lf 30791799493)) (node (lf 64346853) (lf 22850596906) (lf 64346853) (lf 64346853)) (lf 17557085600958)))) (node (node (node (node (lf 69253) (lf 197891) (lf 69253) (lf 69253)) (node (lf 31052353159) (lf 20426274840) (lf 31052353159) (lf 31052353159)) (node (lf 102985) (lf 15972884860936) (lf 102985) (lf 102985)) (node (lf 119401) (lf 26324529200) (lf 119401) (lf 119401))) (node (node (lf 5921439234722948) (lf 213321) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8468586027) (lf 28499290140) (lf 8468586027) (lf 8468586027)) (node (lf 32132404935) (lf 15961199505416) (lf 32132404935) (lf 32132404935)) (node (lf 34020383437) (lf 31977430072) (lf 34020383437) (lf 34020383437))) (node (node (lf 10884489741) (lf 219519) (lf 10884489741) (lf 10884489741)) (node (lf 32930883237) (lf 16515801341982) (lf 32930883237) (lf 32930883237)) (node (lf 36375) (lf 6907564244618260) (lf 36375) (lf 36375)) (lf 32408983760)) (node (node (lf 7612941) (lf 34124382243) (lf 7612941) (lf 7612941)) (node (lf 97855) (lf 8883527583068206) (lf 97855) (lf 97855)) (node (lf 24422941) (lf 15964963917860) (lf 24422941) (lf 24422941)) (lf 33484559065))) (node (node (node (lf 9705989) (lf 199973) (lf 9705989) (lf 9705989)) (node (lf 14103629321) (lf 6415945641256984) (lf 14103629321) (lf 14103629321)) (node (lf 8177095005538440) (lf 29973610532) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31333388969) (lf 16248963387440) (lf 31333388969) (lf 31333388969))) (node (node (lf 53302923) (lf 214359) (lf 53302923) (lf 53302923)) (node (lf 32128196263) (lf 14180391872540) (lf 32128196263) (lf 32128196263)) (node (lf 15192072783) (lf 11426238319628) (lf 15192072783) (lf 15192072783)) (node (lf 6597710796861000750) (lf 8390126299830352) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40708755) (lf 17343520503832) (lf 40708755) (lf 40708755)) (node (lf 16930540709030) (lf 11979762719784) (lf 16930540709030) (lf 16930540709030)) (node (lf 126615) (lf 16787446984724) (lf 126615) (lf 126615)) (lf 16271067733)) (node (node (lf 25443869) (lf 14175560022032) (lf 25443869) (lf 25443869)) (node (lf 25683648159) (lf 16517131452470) (lf 25683648159) (lf 25683648159)) (node (lf 54885) (lf 12941557526566) (lf 54885) (lf 54885)) (lf 129787))) (node (node (node (lf 69127) (lf 215343) (lf 69127) (lf 69127)) (node (lf 31317117577) (lf 23126883356) (lf 31317117577) (lf 31317117577)) (node (lf 14651005453) (lf 29980392504) (lf 14651005453) (lf 14651005453)) (node (lf 8742248285049000) (lf 8177091893829682) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 11839114384516) (lf 201065) (lf 11839114384516) (lf 11839114384516)) (node (lf 15449483827) (lf 26868748316) (lf 15449483827) (lf 15449483827)) (node (lf 28105874065) (lf 8175025209238540) (lf 28105874065) (lf 28105874065)) (lf 8953355324476622)) (node (node (lf 7471476828873860) (lf 34142485532) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 14963225) (lf 17340707174446) (lf 14963225) (lf 14963225)) (node (lf 56988313) (lf 6274522567693348) (lf 56988313) (lf 56988313)) (lf 34021419701)) (node (node (lf 22051) (lf 6415532250651664) (lf 22051) (lf 22051)) (node (lf 35395) (lf 17069842153548) (lf 35395) (lf 35395)) (node (lf 30724709) (lf 16240110262310) (lf 30724709) (lf 30724709)) (lf 17419646122172))) (node (node (node (lf 4758337233298133510) (lf 219447) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 61691531) (lf 12529507520540) (lf 61691531) (lf 61691531)) (node (lf 8317833031813260) (lf 6906325683415048) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16806894181) (lf 16380765699128) (lf 16806894181) (lf 16806894181))) (node (node (lf 23529856651) (lf 215971) (lf 23529856651) (lf 23529856651)) (node (lf 7126927893) (lf 17482429013020) (lf 7126927893) (lf 7126927893)) (node (lf 6128983214411523140) (lf 16786376419340) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17343765041)) (node (node (lf 6414433838244998) (lf 17343528368182) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17205419926698) (lf 17487004499056) (lf 17205419926698) (lf 17205419926698)) (node (lf 128735) (lf 8386134664569892) (lf 128735) (lf 128735)) (lf 66973415)) (node (node (lf 15692245060228) (lf 16512031178768) (lf 15692245060228) (lf 15692245060228)) (node (lf 8036632798268098) (lf 8953351672225876) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342693) (lf 13491868043306) (lf 64342693) (lf 64342693)) (lf 17347443321)))) (node (node (node (node (lf 71303) (lf 220075) (lf 71303) (lf 71303)) (node (lf 15829951401606) (lf 17475181230104) (lf 15829951401606) (lf 15829951401606)) (node (lf 5911824443228325896) (lf 15347303339044) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16270021161) (lf 32779563056) (lf 16270021161) (lf 16270021161))) (node (node (lf 7048439728771716) (lf 210255) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6589009423) (lf 33868019740) (lf 6589009423) (lf 6589009423)) (node (lf 8389164252632262) (lf 16373522684936) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019330733) (lf 14319186124862) (lf 34019330733) (lf 34019330733))) (node (node (lf 28089589389) (lf 26210220048) (lf 28089589389) (lf 28089589389)) (node (lf 32930876053) (lf 13765126950942) (lf 32930876053) (lf 32930876053)) (node (lf 114393) (lf 12939141603348) (lf 114393) (lf 114393)) (lf 30729779)) (node (node (lf 5119330265992800268) (lf 17488621141116) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16539167) (lf 8738255413472308) (lf 16539167) (lf 16539167)) (node (lf 66435797) (lf 11704605889574) (lf 66435797) (lf 66435797)) (lf 17144231350488))) (node (node (node (lf 18106885) (lf 197927) (lf 18106885) (lf 18106885)) (node (lf 7661177353) (lf 8738251655375896) (lf 7661177353) (lf 7661177353)) (node (lf 104011) (lf 58486832) (lf 104011) (lf 104011)) (node (lf 33481411273) (lf 31708993584) (lf 33481411273) (lf 33481411273))) (node (node (lf 4830534739116168196) (lf 213345) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 16380782793894) (lf 17066620905500) (lf 16380782793894) (lf 16380782793894)) (node (lf 15187876425) (lf 11426257193996) (lf 15187876425) (lf 15187876425)) (node (lf 34288819943) (lf 8390129521055848) (lf 34288819943) (lf 34288819943))) (node (node (lf 11422413333) (lf 26218093596) (lf 11422413333) (lf 11422413333)) (node (lf 14970421) (lf 8738116363905064) (lf 14970421) (lf 14970421)) (node (lf 23374409) (lf 12939159435284) (lf 23374409) (lf 23374409)) (lf 33484564181)) (node (node (lf 25443857) (lf 17061789054992) (lf 25443857) (lf 25443857)) (node (lf 17480430476446) (lf 14045642004552) (lf 17480430476446) (lf 17480430476446)) (node (lf 120549) (lf 15965226037286) (lf 120549) (lf 120549)) (lf 128755))) (node (node (node (lf 37556871) (lf 198961) (lf 37556871) (lf 37556871)) (node (lf 31182900360) (lf 13765120637980) (lf 31182900360) (lf 31182900360)) (node (lf 31864494795) (lf 55377976) (lf 31864494795) (lf 31864494795)) (node (lf 62773995) (lf 15966842966066) (lf 62773995) (lf 62773995))) (node (node (lf 10615537167) (lf 203117) (lf 10615537167) (lf 10615537167)) (node (lf 32662973107) (lf 17481623703580) (lf 32662973107) (lf 32662973107)) (node (lf 28105347729) (lf 14312462643212) (lf 28105347729) (lf 28105347729)) (lf 8953355323415726)) (node (node (lf 14430743) (lf 26216546344) (lf 14430743) (lf 14430743)) (node (lf 50166443) (lf 26888683592) (lf 50166443) (lf 50166443)) (node (lf 63069) (lf 8596691142857764) (lf 63069) (lf 63069)) (lf 8742593090398388)) (node (node (lf 10280713976038404) (lf 8948807059921936) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 104131) (lf 14596203128910) (lf 104131) (lf 104131)) (node (lf 28625477) (lf 22850592810) (lf 28625477) (lf 28625477)) (lf 130687))) (node (node (node (lf 22722974343) (lf 211265) (lf 22722974343) (lf 22722974343)) (node (lf 31859235499) (lf 14591099686940) (lf 31859235499) (lf 31859235499)) (node (lf 106063) (lf 11288262494216) (lf 106063) (lf 106063)) (node (lf 12815647716463692) (lf 15969252575288) (lf 12815647716463692) (lf 12815647716463692))) (node (node (lf 27824823943) (lf 199555) (lf 27824823943) (lf 27824823943)) (node (lf 8202250773) (lf 17483234322460) (lf 8202250773) (lf 8202250773)) (node (lf 32940337813) (lf 16374323245070) (lf 32940337813) (lf 32940337813)) (lf 17343750705)) (node (node (lf 20574709896) (lf 26894712904) (lf 20574709896) (lf 20574709896)) (node (lf 17205417301146) (lf 12392884889646) (lf 17205417301146) (lf 17205417301146)) (node (lf 108187) (lf 14315683868708) (lf 108187) (lf 108187)) (lf 127609)) (node (node (lf 5298136284355380230) (lf 8882973800718352) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 101959) (lf 17486992433248) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 8600952555753514) (lf 27577895) (lf 27577895)) (lf 33881721)))) (node (node (node (node (lf 99979) (lf 206093) (lf 99979) (lf 99979)) (node (lf 7661178405) (lf 6415121007530008) (lf 7661178405) (lf 7661178405)) (node (lf 31325523593) (lf 28362960932) (lf 31325523593) (lf 31325523593)) (node (lf 6489131342348980264) (lf 25534954544) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 37558923) (lf 201041) (lf 37558923) (lf 37558923)) (node (lf 6319525391) (lf 13767268129820) (lf 6319525391) (lf 6319525391)) (node (lf 8389164117101710) (lf 10189285632012) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8460567284127916) (lf 15969258885188) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 14313150027912) (lf 26210254864) (lf 14313150027912) (lf 14313150027912)) (node (lf 93751) (lf 14177443814430) (lf 93751) (lf 93751)) (node (lf 108231) (lf 6908388878345236) (lf 108231) (lf 108231)) (lf 64874163)) (node (node (lf 15277104901262) (lf 10877012555792) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194735) (lf 14180396604468) (lf 17062194735) (lf 17062194735)) (node (lf 48719) (lf 12941557522470) (lf 48719) (lf 48719)) (lf 33356411))) (node (node (node (lf 51712645) (lf 208167) (lf 51712645) (lf 51712645)) (node (lf 14107828777) (lf 14176638508056) (lf 14107828777) (lf 14107828777)) (node (lf 53843595) (lf 28366630962) (lf 53843595) (lf 53843595)) (node (lf 33483510441) (lf 15966836650034) (lf 33483510441) (lf 33483510441))) (node (node (lf 9434638162336260) (lf 220075) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 12869161) (lf 24452819996) (lf 12869161) (lf 12869161)) (node (lf 15187876369) (lf 18805186572) (lf 15187876369) (lf 15187876369)) (node (lf 34288819887) (lf 16386944457836) (lf 34288819887) (lf 34288819887))) (node (node (lf 28628560531) (lf 27700010012) (lf 28628560531) (lf 28628560531)) (node (lf 14970393) (lf 16515252404264) (lf 14970393) (lf 14970393)) (node (lf 31769177) (lf 16237694343188) (lf 31769177) (lf 31769177)) (lf 34022484709)) (node (node (lf 14865) (lf 7047751441333264) (lf 14865) (lf 14865)) (node (lf 32305) (lf 17069305282632) (lf 32305) (lf 32305)) (node (lf 124647) (lf 8386822127777830) (lf 124647) (lf 124647)) (lf 6849983639570135100))) (node (node (node (lf 39657095) (lf 202035) (lf 39657095) (lf 39657095)) (node (lf 10492233332311050) (lf 21231582236) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31864494789) (lf 32002343022) (lf 31864494789) (lf 31864494789)) (node (lf 62772939) (lf 16791476693042) (lf 62772939) (lf 62772939))) (node (node (lf 23526186635) (lf 215409) (lf 23526186635) (lf 23526186635)) (node (lf 63794867) (lf 17069842143260) (lf 63794867) (lf 63794867)) (node (lf 16520780026000) (lf 13075524647948) (lf 16520780026000) (lf 16520780026000)) (lf 15195757137)) (node (node (lf 41759383) (lf 13770113454126) (lf 41759383) (lf 41759383)) (node (lf 49637019) (lf 17345002141774) (lf 49637019) (lf 49637019)) (node (lf 63003) (lf 13491046998052) (lf 63003) (lf 63003)) (lf 31780407)) (node (node (lf 30781297317) (lf 13763247902736) (lf 30781297317) (lf 30781297317)) (node (lf 5840189336398889988) (lf 17070110589006) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 12254917452842) (lf 62247653) (lf 62247653)) (lf 6886012573489609790))) (node (node (node (lf 27015844485) (lf 220481) (lf 27015844485) (lf 27015844485)) (node (lf 12942525941900) (lf 17339889242140) (lf 12942525941900) (lf 12942525941900)) (node (lf 6020685853485732934) (lf 11425701448712) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32408721101) (lf 16795500060728) (lf 32408721101) (lf 32408721101))) (node (node (lf 7259957204161670) (lf 213919) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15718443541) (lf 34124382236) (lf 15718443541) (lf 15718443541)) (node (lf 8600134121530564) (lf 6274108103346196) (lf 8600134121530564) (lf 8600134121530564)) (lf 6633810030940430384)) (node (node (lf 29031214216) (lf 16520106008652) (lf 29031214216) (lf 29031214216)) (node (lf 32799261) (lf 14591908161582) (lf 32799261) (lf 32799261)) (node (lf 8811378329097370) (lf 22045290532) (lf 8811378329097370) (lf 8811378329097370)) (lf 17345860153)) (node (node (lf 24607806119) (lf 23125309464) (lf 24607806119) (lf 24607806119)) (node (lf 5876288089845695494) (lf 8883536441438320) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64869095) (lf 23905461296) (lf 64869095) (lf 64869095)) (lf 17346916977))))) (node (node (node (node (node (lf 5637) (lf 33878641) (lf 5637) (lf 5637)) (node (lf 31048683143) (lf 14039194286104) (lf 31048683143) (lf 31048683143)) (node (lf 54365831) (lf 15346759126024) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 23924335664) (lf 62770855) (lf 62770855))) (node (node (lf 27017945737) (lf 206149) (lf 27017945737) (lf 27017945737)) (node (lf 16243074877580) (lf 26888671260) (lf 16243074877580) (lf 16243074877580)) (node (lf 32132931275) (lf 15961199501320) (lf 32132931275) (lf 32132931275)) (node (lf 34020383461) (lf 31172120632) (lf 34020383461) (lf 34020383461))) (node (node (lf 10884489743) (lf 213375) (lf 10884489743) (lf 10884489743)) (node (lf 5552520258781471764) (lf 17488603052060) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 61017) (lf 8596276678510612) (lf 61017) (lf 61017)) (lf 16593399697616)) (node (node (lf 81563) (lf 32263430240) (lf 81563) (lf 81563)) (node (lf 66419373) (lf 17340694577198) (lf 66419373) (lf 66419373)) (node (lf 25475613) (lf 8177090014781476) (lf 25475613) (lf 25475613)) (lf 6777925770114281528))) (node (node (node (lf 9703941) (lf 215325) (lf 9703941) (lf 9703941)) (node (lf 14105727527) (lf 17477872450584) (lf 14105727527) (lf 14105727527)) (node (lf 31327621769) (lf 16385209064484) (lf 31327621769) (lf 31327621769)) (node (lf 32407670441) (lf 16383181627440) (lf 32407670441) (lf 32407670441))) (node (node (lf 44899979) (lf 218453) (lf 44899979) (lf 44899979)) (node (lf 32123999911) (lf 17340694551580) (lf 32123999911) (lf 32123999911)) (node (lf 10892384785) (lf 8174063136557068) (lf 10892384785) (lf 10892384785)) (node (lf 17074804271) (lf 8389851421921360) (lf 17074804271) (lf 17074804271))) (node (node (lf 13380115) (lf 14044985595928) (lf 13380115) (lf 13380115)) (node (lf 33199842983) (lf 17475986571294) (lf 33199842983) (lf 33199842983)) (node (lf 114327) (lf 13076581085204) (lf 114327) (lf 114327)) (lf 16807945781)) (node (node (lf 8141337) (lf 12526286288912) (lf 8141337) (lf 8141337)) (node (lf 50159263) (lf 17478939361332) (lf 50159263) (lf 50159263)) (node (lf 114335) (lf 12254361707558) (lf 114335) (lf 114335)) (lf 66976507))) (node (node (node (lf 51718789) (lf 207147) (lf 51718789) (lf 51718789)) (node (lf 22726658697) (lf 17337741787160) (lf 22726658697) (lf 22726658697)) (node (lf 105037) (lf 28369254456) (lf 105037) (lf 105037)) (node (lf 8460291869348008) (lf 8176267260102706) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27552717445) (lf 207203) (lf 27552717445) (lf 27552717445)) (node (lf 29647377) (lf 14045636759580) (lf 29647377) (lf 29647377)) (node (lf 6056784125626454032) (lf 18824060940) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 34288291535)) (node (node (lf 12389946041476) (lf 32263430172) (lf 12389946041476) (lf 12389946041476)) (node (lf 14969369) (lf 8883526777761832) (lf 14969369) (lf 14969369)) (node (lf 65385173) (lf 8174203796737060) (lf 65385173) (lf 65385173)) (lf 33484548789)) (node (node (lf 49681) (lf 11564224630800) (lf 49681) (lf 49681)) (node (lf 66105) (lf 8458432923343948) (lf 66105) (lf 66105)) (node (lf 16661580728514) (lf 14315964899366) (lf 16661580728514) (lf 16661580728514)) (lf 34021423805))) (node (node (node (lf 6977933276680327) (lf 210231) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 61692587) (lf 23129509916) (lf 61692587) (lf 61692587)) (node (lf 31863442061) (lf 5991532002289672) (lf 31863442061) (lf 31863442061)) (node (lf 121453) (lf 16792815695928) (lf 121453) (lf 121453))) (node (node (lf 23529857679) (lf 211321) (lf 23529857679) (lf 23529857679)) (node (lf 7664330261) (lf 16520352668700) (lf 7664330261) (lf 7664330261)) (node (lf 124627) (lf 15961742692364) (lf 124627) (lf 124627)) (lf 15195742769)) (node (node (lf 41758343) (lf 26219692084) (lf 41758343) (lf 41758343)) (node (lf 50157211) (lf 34136456288) (lf 50157211) (lf 50157211)) (node (lf 113307) (lf 22045286436) (lf 113307) (lf 113307)) (lf 65400503)) (node (node (lf 12392635386500) (lf 14175564766224) (lf 12392635386500) (lf 12392635386500)) (node (lf 28641168005) (lf 17070915895380) (lf 28641168005) (lf 28641168005)) (node (lf 62245573) (lf 12942112225322) (lf 62245573) (lf 62245573)) (lf 17557083503806)))) (node (node (node (node (lf 71301) (lf 203659) (lf 71301) (lf 71301)) (node (lf 12530342776454) (lf 16513104885784) (lf 12530342776454) (lf 12530342776454)) (node (lf 14114132549) (lf 15346492262414) (lf 14114132549) (lf 14114132549)) (node (lf 16267922985) (lf 27938287664) (lf 16267922985) (lf 16267922985))) (node (node (lf 7048438653193348) (lf 214345) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6589011471) (lf 45137948) (lf 6589011471) (lf 6589011471)) (node (lf 27836386959) (lf 18287194120) (lf 27836386959) (lf 27836386959)) (node (lf 34020383405) (lf 32782739512) (lf 34020383405) (lf 34020383405))) (node (node (lf 12853769) (lf 221567) (lf 12853769) (lf 12853769)) (node (lf 32930883221) (lf 11978420542494) (lf 32930883221) (lf 32930883221)) (node (lf 60951) (lf 8314939138657300) (lf 60951) (lf 60951)) (lf 32408981712)) (node (node (lf 16005653) (lf 34142485600) (lf 16005653) (lf 16005653)) (node (lf 16543279) (lf 8953896327770158) (lf 16543279) (lf 16543279)) (node (lf 32815693) (lf 8601364067310628) (lf 32815693) (lf 32815693)) (lf 17144231350488))) (node (node (node (lf 18094597) (lf 202021) (lf 18094597) (lf 18094597)) (node (lf 7663276581) (lf 12389932099608) (lf 7663276581) (lf 7663276581)) (node (lf 8177644761352328) (lf 29974093862) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33483510501) (lf 16386402865200) (lf 33483510501) (lf 33483510501))) (node (node (lf 7118946179815563) (lf 218455) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32123997839) (lf 14592710305820) (lf 32123997839) (lf 32123997839)) (node (lf 13040393745) (lf 6626088192068620) (lf 13040393745) (lf 13040393745)) (node (lf 34288819947) (lf 16245747406928) (lf 34288819947) (lf 34288819947))) (node (node (lf 47000211) (lf 26213891100) (lf 47000211) (lf 47000211)) (node (lf 16930540709014) (lf 8737704047041576) (lf 16930540709014) (lf 16930540709014)) (node (lf 8670640303869078) (lf 19897806868) (lf 8670640303869078) (lf 8670640303869078)) (lf 16271059509)) (node (node (lf 15897) (lf 14587878455312) (lf 15897) (lf 15897)) (node (lf 34275684015) (lf 17066889363510) (lf 34275684015) (lf 34275684015)) (node (lf 54887) (lf 13078997004326) (lf 54887) (lf 54887)) (lf 66975475))) (node (node (node (lf 3936775) (lf 216367) (lf 3936775) (lf 3936775)) (node (lf 22726396040) (lf 11978407427100) (lf 22726396040) (lf 22726396040)) (node (lf 14649952781) (lf 29985120312) (lf 14649952781) (lf 14649952781)) (node (lf 120427) (lf 14317575512114) (lf 120427) (lf 120427))) (node (node (lf 14038137640068) (lf 202089) (lf 14038137640068) (lf 14038137640068)) (node (lf 10774259140945442) (lf 16519547359260) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 32401366729) (lf 8597237677450252) (lf 32401366729) (lf 32401366729)) (lf 8953355324476590)) (node (node (lf 14592727393412) (lf 21231584798) (lf 14592727393412) (lf 14592727393412)) (node (lf 31748649) (lf 24204329012) (lf 31748649) (lf 31748649)) (node (lf 65385113) (lf 11704337454116) (lf 65385113) (lf 65385113)) (lf 8883537143515348)) (node (node (lf 26147) (lf 11976541494288) (lf 26147) (lf 26147)) (node (lf 36419) (lf 17344721109068) (lf 36419) (lf 36419)) (node (lf 27576901) (lf 16377549216806) (lf 27576901) (lf 27576901)) (lf 17419644025020))) (node (node (node (lf 4758337233298133508) (lf 220471) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 16103756617354) (lf 13766462820380) (lf 16103756617354) (lf 16103756617354)) (node (lf 8318658068976780) (lf 8313700577454088) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16806894157) (lf 16793084132408) (lf 16806894157) (lf 16806894157))) (node (node (lf 27824823947) (lf 217465) (lf 27824823947) (lf 27824823947)) (node (lf 15717393957) (lf 28479367196) (lf 15717393957) (lf 15717393957)) (node (lf 6128138514200037396) (lf 19092496398) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 15195218481)) (node (node (lf 78361) (lf 14045667956808) (lf 78361) (lf 78361)) (node (lf 17205419926682) (lf 17350639286392) (lf 17205419926682) (lf 17205419926682)) (node (lf 114331) (lf 8597240898675748) (lf 114331) (lf 114331)) (lf 66973367)) (node (node (lf 85543) (lf 17061789089808) (lf 85543) (lf 85543)) (node (lf 8036082504795268) (lf 8954176305952852) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60132005) (lf 8177090820087850) (lf 60132005) (lf 60132005)) (lf 17347443313)))) (node (node (node (node (lf 75399) (lf 206089) (lf 75399) (lf 75399)) (node (lf 15829952974470) (lf 5921852599843864) (lf 15829952974470) (lf 15829952974470)) (node (lf 5912387943877871624) (lf 28362956836) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 15194165801) (lf 33583152) (lf 15194165801) (lf 15194165801))) (node (node (lf 71179) (lf 216399) (lf 71179) (lf 71179)) (node (lf 14911036967) (lf 34136456220) (lf 14911036967) (lf 14911036967)) (node (lf 7825252091006094) (lf 9776970865676) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31869737645) (lf 16243331487806) (lf 31869737645) (lf 31869737645))) (node (node (lf 28089589385) (lf 13421542128656) (lf 28089589385) (lf 28089589385)) (node (lf 12943601780884) (lf 8458014432464926) (lf 12943601780884) (lf 12943601780884)) (node (lf 111303) (lf 13488899514388) (lf 111303) (lf 111303)) (lf 64875251)) (node (node (lf 81439) (lf 10464695169040) (lf 81439) (lf 81439)) (node (lf 33324591) (lf 13768079740980) (lf 33324591) (lf 33324591)) (node (lf 66435789) (lf 8174478943081510) (lf 66435789) (lf 66435789)) (lf 33484820696))) (node (node (node (lf 37032581) (lf 200999) (lf 37032581) (lf 37032581)) (node (lf 14107824677) (lf 13764321644568) (lf 14107824677) (lf 14107824677)) (node (lf 20748875) (lf 29979867184) (lf 20748875) (lf 20748875)) (node (lf 33481411241) (lf 31977430064) (lf 33481411241) (lf 33481411241))) (node (node (lf 9434636550935556) (lf 215393) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16378768215182) (lf 17341499861020) (lf 16378768215182) (lf 16378768215182)) (node (lf 10891858449) (lf 6907838048785420) (lf 10891858449) (lf 10891858449)) (node (lf 32409243343) (lf 16248968632424) (lf 32409243343) (lf 32409243343))) (node (node (lf 11422415381) (lf 26220194844) (lf 11422415381) (lf 11422415381)) (node (lf 7664855593) (lf 12529518537768) (lf 7664855593) (lf 7664855593)) (node (lf 31765077) (lf 13076598389780) (lf 31765077) (lf 31765077)) (lf 33484564149)) (node (node (lf 49695) (lf 17336668010512) (lf 49695) (lf 49695)) (node (lf 32317) (lf 8458294947518536) (lf 32317) (lf 32317)) (node (lf 124645) (lf 16377544470566) (lf 124645) (lf 124645)) (lf 128747))) (node (node (node (lf 39654023) (lf 201009) (lf 39654023) (lf 39654023)) (node (lf 31182899336) (lf 14039999593500) (lf 31182899336) (lf 31182899336)) (node (lf 28105348749) (lf 58523704) (lf 28105348749) (lf 28105348749)) (node (lf 65919723) (lf 16241720875058) (lf 65919723) (lf 65919723))) (node (node (lf 4865508142411944966) (lf 207213) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 47539859) (lf 14183613110300) (lf 47539859) (lf 47539859)) (node (lf 32401365649) (lf 15961736376332) (lf 32401365649) (lf 32401365649)) (lf 8953285932850350)) (node (node (lf 14433815) (lf 51206240) (lf 14433815) (lf 14433815)) (node (lf 50166427) (lf 17344196835400) (lf 50166427) (lf 50166427)) (node (lf 63059) (lf 11704356328484) (lf 63059) (lf 63059)) (lf 8883330578753716)) (node (node (lf 10280715586651140) (lf 12388858357776) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 100933) (lf 8458845508642894) (lf 100933) (lf 100933)) (node (lf 28625445) (lf 12254898578474) (lf 28625445) (lf 28625445)) (lf 6886012574028586078))) (node (node (node (lf 27017941639) (lf 213313) (lf 27017941639) (lf 27017941639)) (node (lf 25412586125) (lf 22573764636) (lf 25412586125) (lf 25412586125)) (node (lf 10892381711) (lf 8174062599686152) (lf 10892381711) (lf 10892381711)) (node (lf 12815647313021004) (lf 26340263992) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 27829018247) (lf 201607) (lf 27829018247) (lf 27829018247)) (node (lf 15719494197) (lf 32241664028) (lf 15719494197) (lf 15719494197)) (node (lf 29718055573) (lf 19092500494) (lf 29718055573) (lf 29718055573)) (lf 6633810031209926704)) (node (node (lf 14863981684872) (lf 17344202864712) (lf 14863981684872) (lf 14863981684872)) (node (lf 96829) (lf 12530323844142) (lf 96829) (lf 96829)) (node (lf 128715) (lf 15964957601828) (lf 128715) (lf 128715)) (lf 17345866345)) (node (node (lf 5299825684777029154) (lf 8883523556536336) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 20746823) (lf 17350626701408) (lf 20746823) (lf 20746823)) (node (lf 29150759) (lf 15965769224234) (lf 29150759) (lf 29150759)) (lf 17347437153)))) (node (node (node (node (lf 99987) (lf 208141) (lf 99987) (lf 99987)) (node (lf 5513169417) (lf 11565298372632) (lf 5513169417) (lf 5513169417)) (node (lf 28104297097) (lf 29973573668) (lf 28104297097) (lf 28104297097)) (node (lf 6489413298765205544) (lf 16793889441840) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 40704651) (lf 211285) (lf 40704651) (lf 40704651)) (node (lf 14910510631) (lf 14179586563100) (lf 14910510631) (lf 14910510631)) (node (lf 107089) (lf 10189306603532) (lf 107089) (lf 107089)) (node (lf 122479) (lf 16244136794180) (lf 122479) (lf 122479))) (node (node (lf 14313150027912) (lf 26212317208) (lf 14313150027912) (lf 14313150027912)) (node (lf 5586648824694721558) (lf 14589760677918) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126675) (lf 7330601346556948) (lf 126675) (lf 126675)) (lf 65922739)) (node (node (lf 15281266963606) (lf 11564209944592) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062194719) (lf 14592713467956) (lf 17062194719) (lf 17062194719)) (node (lf 65119) (lf 14315952300070) (lf 65119) (lf 65119)) (lf 32831091))) (node (node (node (lf 39131781) (lf 216361) (lf 39131781) (lf 39131781)) (node (lf 14105727497) (lf 14588955371544) (lf 14105727497) (lf 14105727497)) (node (lf 61710027) (lf 15352407302194) (lf 61710027) (lf 61710027)) (node (lf 32407655081) (lf 16379155083314) (lf 32407655081) (lf 32407655081))) (node (node (lf 23257750155) (lf 197987) (lf 23257750155) (lf 23257750155)) (node (lf 12869137) (lf 16517131430940) (lf 12869137) (lf 12869137)) (node (lf 15192072777) (lf 12938067861516) (lf 15192072777) (lf 15192072777)) (node (lf 32409231023) (lf 16799261321324) (lf 32409231023) (lf 32409231023))) (node (node (lf 28635900563) (lf 28505319452) (lf 28635900563) (lf 28635900563)) (node (lf 31748663) (lf 17065010315304) (lf 31748663) (lf 31748663)) (node (lf 25473561) (lf 16787450161172) (lf 25473561) (lf 25473561)) (lf 34022484693)) (node (node (lf 25442833) (lf 7188488930737168) (lf 25442833) (lf 25442833)) (node (lf 31289) (lf 17344184238152) (lf 31289) (lf 31289)) (node (lf 118467) (lf 12941575354406) (lf 118467) (lf 118467)) (lf 6849983639568037948))) (node (node (node (lf 43851399) (lf 205107) (lf 43851399) (lf 43851399)) (node (lf 20492642436106) (lf 16513910193180) (lf 20492642436106) (lf 20492642436106)) (node (lf 31867642573) (lf 32804503668) (lf 31867642573) (lf 31867642573)) (node (lf 62772907) (lf 13081949796408) (lf 62772907) (lf 62772907))) (node (node (lf 27821153931) (lf 216433) (lf 27821153931) (lf 27821153931)) (node (lf 63792787) (lf 17344721098780) (lf 63792787) (lf 63792787)) (node (lf 16520779501712) (lf 8387368393934860) (lf 16520779501712) (lf 16520779501712)) (lf 15195757105)) (node (node (lf 40185479) (lf 14044991363118) (lf 40185479) (lf 40185479)) (node (lf 65895091) (lf 28499296340) (lf 65895091) (lf 65895091)) (node (lf 114397) (lf 14315683864612) (lf 114397) (lf 114397)) (lf 33353271)) (node (node (lf 24337795717) (lf 8458012553416720) (lf 24337795717) (lf 24337795717)) (node (lf 5840189336935760900) (lf 17344989544526) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 13491852308522) (lf 64344805) (lf 64344805)) (lf 6885977045520137278))) (node (node (node (lf 22722974341) (lf 222127) (lf 22722974341) (lf 22722974341)) (node (lf 16243074880676) (lf 17477328719900) (lf 16243074880676) (lf 16243074880676)) (node (lf 6020121941324106766) (lf 8174200038640648) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408721069) (lf 27950882872) (lf 32408721069) (lf 32408721069))) (node (node (lf 7259959083209862) (lf 215421) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8201194005) (lf 17074673999900) (lf 8201194005) (lf 8201194005)) (node (lf 7755433910044820) (lf 11289873106964) (lf 7755433910044820) (lf 7755433910044820)) (lf 32409246441)) (node (node (lf 29031213192) (lf 17344739735628) (lf 29031213192) (lf 29031213192)) (node (lf 16793233949) (lf 8458841213675566) (lf 16793233949) (lf 16793233949)) (node (lf 113245) (lf 8597928093448228) (lf 113245) (lf 113245)) (lf 6777925770117435480)) (node (node (lf 23532490375) (lf 11977602119704) (lf 23532490375) (lf 23532490375)) (node (lf 54366919) (lf 8953905186140272) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 13492926047280) (lf 61198023) (lf 61198023)) (lf 17346916961))))) (node (node (node (node (node (lf 5639) (lf 33878625) (lf 5639) (lf 5639)) (node (lf 24607805063) (lf 14176633763864) (lf 24607805063) (lf 24607805063)) (node (lf 60657287) (lf 29966229512) (lf 60657287) (lf 60657287)) (node (lf 64868007) (lf 25248690224) (lf 64868007) (lf 64868007))) (node (node (lf 27022140041) (lf 209221) (lf 27022140041) (lf 27022140041)) (node (lf 89647) (lf 27425544220) (lf 89647) (lf 89647)) (node (lf 28105873039) (lf 18287190024) (lf 28105873039) (lf 28105873039)) (node (lf 32408718029) (lf 31708993592) (lf 32408718029) (lf 32408718029))) (node (node (lf 4463113) (lf 215423) (lf 4463113) (lf 4463113)) (node (lf 5552520258781464596) (lf 11566103679006) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 45591) (lf 11289891981332) (lf 45591) (lf 45591)) (lf 32408983784)) (node (node (lf 79507) (lf 33337176160) (lf 79507) (lf 79507)) (node (lf 34006723245) (lf 17478134054958) (lf 34006723245) (lf 34006723245)) (node (lf 24422989) (lf 8599302482993188) (lf 24422989) (lf 24422989)) (lf 6777925769845846072))) (node (node (node (lf 18092549) (lf 210207) (lf 18092549) (lf 18092549)) (node (lf 7661178377) (lf 6415533324393496) (lf 7661178377) (lf 7661178377)) (node (lf 8177645701663940) (lf 16795915315236) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481412297) (lf 16795500060720) (lf 33481412297) (lf 33481412297))) (node (node (lf 53288587) (lf 221525) (lf 53288587) (lf 53288587)) (node (lf 32123999887) (lf 17478134029340) (lf 32123999887) (lf 32123999887)) (node (lf 13040393801) (lf 11288818239500) (lf 13040393801) (lf 13040393801)) (node (lf 17074802223) (lf 8600957656027216) (lf 17074802223) (lf 17074802223))) (node (node (lf 13381139) (lf 26212352024) (lf 13381139) (lf 13381139)) (node (lf 25683644055) (lf 8882975679766558) (lf 25683644055) (lf 25683644055)) (node (lf 126663) (lf 13488899518484) (lf 126663) (lf 126663)) (lf 16808995413)) (node (node (lf 8141329) (lf 13763241588752) (lf 8141329) (lf 8141329)) (node (lf 66944687) (lf 14180665039926) (lf 66944687) (lf 66944687)) (node (lf 6345578553394901072) (lf 7330603762476070) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 66451187))) (node (node (node (lf 51726981) (lf 208171) (lf 51726981) (lf 51726981)) (node (lf 31317118629) (lf 17475181264920) (lf 31317118629) (lf 31317118629)) (node (lf 14651005509) (lf 29979867192) (lf 14651005509) (lf 14651005509)) (node (lf 8741766846058664) (lf 8598479728314418) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27560059533) (lf 209251) (lf 27560059533) (lf 27560059533)) (node (lf 10703752285147152) (lf 14183076237340) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 28105874121) (lf 12250872046604) (lf 28105874121) (lf 28105874121)) (lf 34288291503)) (node (node (lf 14588969297028) (lf 33337176092) (lf 14588969297028) (lf 14588969297028)) (node (lf 31748661) (lf 8954170400372776) (lf 31748661) (lf 31748661)) (node (lf 56994457) (lf 11429478419492) (lf 56994457) (lf 56994457)) (lf 34021427925)) (node (node (lf 18979) (lf 8737288508952592) (lf 18979) (lf 18979)) (node (lf 66097) (lf 14595934693452) (lf 66097) (lf 66097)) (node (lf 117349) (lf 8389845784776742) (lf 117349) (lf 117349)) (lf 17419646130396))) (node (node (node (lf 70153) (lf 214327) (lf 70153) (lf 70153)) (node (lf 45962891) (lf 11979749609500) (lf 45962891) (lf 45962891)) (node (lf 8318658068976836) (lf 10188748761096) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16806894187) (lf 25266518072) (lf 16806894187) (lf 16806894187))) (node (node (lf 27824824975) (lf 213369) (lf 27824824975) (lf 27824824975)) (node (lf 15718443571) (lf 17070110579740) (lf 15718443571) (lf 15718443571)) (node (lf 108179) (lf 16236620601356) (lf 108179) (lf 108179)) (lf 15195230801)) (node (node (lf 48053911) (lf 14044993460278) (lf 48053911) (lf 48053911)) (node (lf 65896107) (lf 17074687635568) (lf 65896107) (lf 65896107)) (node (lf 114387) (lf 12254093272100) (lf 114387) (lf 114387)) (lf 66973427)) (node (node (lf 15692245061797) (lf 8458424870280208) (lf 15692245061797) (lf 15692245061797)) (node (lf 30791801541) (lf 17345794850900) (lf 30791801541) (lf 30791801541)) (node (lf 62245541) (lf 13079551179818) (lf 62245541) (lf 62245541)) (lf 17556546632894)))) (node (node (node (node (lf 75397) (lf 205711) (lf 75397) (lf 75397)) (node (lf 15829952975015) (lf 17062862796824) (lf 15829952975015) (lf 15829952975015)) (node (lf 14112033289) (lf 29969416212) (lf 14112033289) (lf 14112033289)) (node (lf 16270021221) (lf 31165804592) (lf 16270021221) (lf 16270021221))) (node (node (lf 7048439726935172) (lf 211277) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14911036971) (lf 32257400860) (lf 14911036971) (lf 14911036971)) (node (lf 32132404879) (lf 13074987777032) (lf 32132404879) (lf 32132404879)) (node (lf 32408705709) (lf 16380502006844) (lf 32408705709) (lf 32408705709))) (node (node (lf 21258769) (lf 13420736819216) (lf 21258769) (lf 21258769)) (node (lf 25414683285) (lf 12390737405982) (lf 25414683285) (lf 25414683285)) (node (lf 6165082517612825622) (lf 11702208844820) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 32408457424)) (node (node (lf 16005645) (lf 17350645315704) (lf 16005645) (lf 16005645)) (node (lf 16543263) (lf 8954171205679150) (lf 16543263) (lf 16543263)) (node (lf 32815645) (lf 16377280781348) (lf 32815645) (lf 32815645)) (lf 33484826856))) (node (node (node (lf 9710085) (lf 207141) (lf 9710085) (lf 9710085)) (node (lf 6587435529) (lf 8738114216421400) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701663880) (lf 29974097958) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407669449) (lf 31172120624) (lf 32407669449) (lf 32407669449))) (node (node (lf 72205) (lf 207763) (lf 72205) (lf 72205)) (node (lf 32128196239) (lf 24184383516) (lf 32128196239) (lf 32128196239)) (node (lf 15187877393) (lf 6907563170876428) (lf 15187877393) (lf 15187877393)) (node (lf 32409245391) (lf 16383186361424) (lf 32409245391) (lf 32409245391))) (node (node (lf 7400970914441363) (lf 26216517660) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16929599868054) (lf 8878441536445480) (lf 16929599868054) (lf 16929599868054)) (node (lf 111193) (lf 6697969839011860) (lf 111193) (lf 111193)) (lf 16807930421)) (node (node (lf 25443865) (lf 19352533008) (lf 25443865) (lf 25443865)) (node (lf 34275683999) (lf 17341768319030) (lf 34275683999) (lf 34275683999)) (node (lf 6381115388755739682) (lf 13491315437606) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 66975467))) (node (node (node (lf 10231303) (lf 219439) (lf 10231303) (lf 10231303)) (node (lf 31182900388) (lf 12390725860380) (lf 31182900388) (lf 31182900388)) (node (lf 5984586550283113540) (lf 31197024312) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28628523) (lf 8389847395389490) (lf 28628523) (lf 28628523))) (node (node (lf 14041895736452) (lf 209257) (lf 14041895736452) (lf 14041895736452)) (node (lf 10774258872239122) (lf 17069305270300) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 28105872017) (lf 12250890920972) (lf 28105872017) (lf 28105872017)) (lf 8460704723606702)) (node (node (lf 14592728181380) (lf 21231601182) (lf 14592728181380) (lf 14592728181380)) (node (lf 31748633) (lf 17341512480820) (lf 31748633) (lf 31748633)) (node (lf 47699) (lf 7330053738222628) (lf 47699) (lf 47699)) (lf 8883537143515316)) (node (node (lf 84517) (lf 8737700825816080) (lf 84517) (lf 84517)) (node (lf 101059) (lf 17482160586828) (lf 101059) (lf 101059)) (node (lf 27576869) (lf 16789866080294) (lf 27576869) (lf 27576869)) (lf 8918858818762940))) (node (node (node (lf 20573393543) (lf 203069) (lf 20573393543) (lf 20573393543)) (node (lf 25412589221) (lf 14041341775900) (lf 25412589221) (lf 25412589221)) (node (lf 8318657665534092) (lf 5851894024521736) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 12815647716463716) (lf 25534954552) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 27829018251) (lf 219513) (lf 27829018251) (lf 27829018251)) (node (lf 15717393941) (lf 16521157978140) (lf 15717393941) (lf 15717393941)) (node (lf 6128983214411523092) (lf 13488094212110) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17343762993)) (node (node (lf 20574972553) (lf 14183106911304) (lf 20574972553) (lf 20574972553)) (node (lf 17205419922586) (lf 17488078240888) (lf 17205419922586) (lf 17205419922586)) (node (lf 108235) (lf 12254112146468) (lf 108235) (lf 108235)) (lf 64868023)) (node (node (lf 7394316839) (lf 17336668045328) (lf 7394316839) (lf 7394316839)) (node (lf 8036632260609156) (lf 17074673999968) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118375) (lf 14316501770282) (lf 118375) (lf 118375)) (lf 17347443297)))) (node (node (node (node (lf 99975) (lf 198925) (lf 99975) (lf 99975)) (node (lf 86569) (lf 10878103600152) (lf 86569) (lf 86569)) (node (lf 31325523653) (lf 29973569572) (lf 31325523653) (lf 31325523653)) (node (lf 16267907625) (lf 13081949796400) (lf 16267907625) (lf 16267907625))) (node (node (lf 11278859) (lf 218447) (lf 11278859) (lf 11278859)) (node (lf 14911036943) (lf 12392873352220) (lf 14911036943) (lf 14911036943)) (node (lf 8389164252632206) (lf 5780426305054732) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34019318445) (lf 16793087305790) (lf 34019318445) (lf 34019318445))) (node (node (lf 28089588361) (lf 19352536592) (lf 28089588361) (lf 28089588361)) (node (lf 16792832795812) (lf 14040004859934) (lf 16792832795812) (lf 16792832795812)) (node (lf 126681) (lf 19897802772) (lf 126681) (lf 126681)) (lf 65923827)) (node (node (lf 5155429569463331854) (lf 5569595485728784) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33324575) (lf 8739492364062772) (lf 33324575) (lf 33324575)) (node (lf 33880910028) (lf 11704624763942) (lf 33880910028) (lf 33880910028)) (lf 33484296408))) (node (node (node (lf 39129733) (lf 202023) (lf 39129733) (lf 39129733)) (node (lf 14103628297) (lf 8739488605966360) (lf 14103628297) (lf 14103628297)) (node (lf 54368971) (lf 31197024304) (lf 54368971) (lf 54368971)) (node (lf 31332864681) (lf 32782739504) (lf 31332864681) (lf 31332864681))) (node (node (lf 9434638162336266) (lf 217441) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 16380782793870) (lf 17478939338780) (lf 16380782793870) (lf 16380782793870)) (node (lf 15192072781) (lf 8174475453420556) (lf 15192072781) (lf 15192072781)) (node (lf 32409243311) (lf 16386407586920) (lf 32409243311) (lf 32409243311))) (node (node (lf 4973805503337735172) (lf 26894700572) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 16255315509) (lf 8738253802859560) (lf 16255315509) (lf 16255315509)) (node (lf 23374361) (lf 13488915253268) (lf 23374361) (lf 23374361)) (lf 34021435093)) (node (node (lf 14873) (lf 17474107488272) (lf 14873) (lf 14873)) (node (lf 16544305) (lf 14595397822536) (lf 16544305) (lf 16544305)) (node (lf 117443) (lf 16789862903846) (lf 117443) (lf 117443)) (lf 129661))) (node (node (node (lf 43848327) (lf 203057) (lf 43848327) (lf 43848327)) (node (lf 20484589372426) (lf 14177439071260) (lf 20484589372426) (lf 20484589372426)) (node (lf 31863445189) (lf 28369813566) (lf 31863445189) (lf 31863445189)) (node (lf 62248651) (lf 8601365946358834) (lf 62248651) (lf 62248651))) (node (node (lf 4866635141830415366) (lf 209261) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 63793843) (lf 14595931543580) (lf 63793843) (lf 63793843)) (node (lf 32401363601) (lf 16786373242892) (lf 32401363601) (lf 32401363601)) (lf 123505)) (node (node (lf 14429703) (lf 33874073724) (lf 14429703) (lf 14429703)) (node (lf 65896125) (lf 27425554508) (lf 65896125) (lf 65896125)) (node (lf 63051) (lf 12254091698212) (lf 63051) (lf 63051)) (lf 8883537139837108)) (node (node (lf 24338846373) (lf 12526297312272) (lf 24338846373) (lf 24338846373)) (node (lf 11428729413) (lf 8951426721556558) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 8175029235770410) (lf 30722597) (lf 30722597)) (lf 6886012574028577854))) (node (node (node (lf 20573393541) (lf 215361) (lf 20573393541) (lf 20573393541)) (node (lf 31859235493) (lf 16515252375580) (lf 31859235493) (lf 31859235493)) (node (lf 14919441935) (lf 11288281368584) (lf 14919441935) (lf 14919441935)) (node (lf 12815647716460620) (lf 15970863194168) (lf 12815647716460620) (lf 12815647716460620))) (node (node (lf 27829026447) (lf 211325) (lf 27829026447) (lf 27829026447)) (node (lf 7664323093) (lf 33317503004) (lf 7664323093) (lf 7664323093)) (node (lf 32941386389) (lf 12938354128910) (lf 32941386389) (lf 32941386389)) (lf 6633810031209914416)) (node (node (lf 29031214228) (lf 14183643782220) (lf 29031214228) (lf 29031214228)) (node (lf 16017949) (lf 7473266470984750) (lf 16017949) (lf 16017949)) (node (lf 104091) (lf 16377276035108) (lf 104091) (lf 104091)) (lf 17345866297)) (node (node (lf 5299825134215644166) (lf 10878086297624) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 27041351) (lf 17488066179168) (lf 27041351) (lf 27041351)) (node (lf 27037223) (lf 16240647133226) (lf 27037223) (lf 27037223)) (lf 33881713)))) (node (node (node (node (lf 13351210519684) (lf 206095) (lf 13351210519684) (lf 13351210519684)) (node (lf 14103629349) (lf 8737289582694424) (lf 14103629349) (lf 14103629349)) (node (lf 31329718981) (lf 14527769911332) (lf 31329718981) (lf 31329718981)) (node (lf 6489413298764681256) (lf 26340263984) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 44898955) (lf 212309) (lf 44898955) (lf 44898955)) (node (lf 14910510607) (lf 14591904996380) (lf 14910510607) (lf 14910510607)) (node (lf 10892384841) (lf 11288797267980) (lf 10892384841) (lf 10892384841)) (node (lf 17075330639) (lf 16381575748676) (lf 17075330639) (lf 17075330639))) (node (node (lf 27955371148) (lf 13423691717656) (lf 27955371148) (lf 27955371148)) (node (lf 5588619561984091174) (lf 16513910226974) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108183) (lf 8597238751192084) (lf 108183) (lf 108183)) (lf 8813030826419378)) (node (node (lf 15281266963598) (lf 23123212304) (lf 15281266963598) (lf 15281266963598)) (node (lf 50163375) (lf 16516863017012) (lf 50163375) (lf 50163375)) (node (lf 48671) (lf 15965226033190) (lf 48671) (lf 48671)) (lf 32831083))) (node (node (node (lf 43326085) (lf 197931) (lf 43326085) (lf 43326085)) (node (lf 14107824649) (lf 8740313239693336) (lf 14107824649) (lf 14107824649)) (node (lf 54367883) (lf 16795918985266) (lf 54367883) (lf 54367883)) (node (lf 33481396905) (lf 16791473516594) (lf 33481396905) (lf 33481396905))) (node (node (lf 27552717451) (lf 200035) (lf 27552717451) (lf 27552717451)) (node (lf 29647407) (lf 17066889341980) (lf 29647407) (lf 29647407)) (node (lf 13040390673) (lf 13075507339276) (lf 13040390673) (lf 13040390673)) (node (lf 34288293583) (lf 16799529756782) (lf 34288293583) (lf 34288293583))) (node (node (lf 24333593221) (lf 25183772) (lf 24333593221) (lf 24333593221)) (node (lf 7664849433) (lf 17339889270824) (lf 7664849433) (lf 7664849433)) (node (lf 31765065) (lf 11429457447972) (lf 31765065) (lf 31765065)) (lf 34022484661)) (node (node (lf 49693) (lf 10877029858320) (lf 49693) (lf 49693)) (node (lf 31281) (lf 17481623715912) (lf 31281) (lf 31281)) (node (lf 124651) (lf 13079014308902) (lf 124651) (lf 124651)) (lf 6849983638762731580))) (node (node (node (lf 52240007) (lf 212277) (lf 52240007) (lf 52240007)) (node (lf 10492233332311050) (lf 17063668104220) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 29717011085) (lf 32807649396) (lf 29717011085) (lf 29717011085)) (node (lf 65918635) (lf 13494268229688) (lf 65918635) (lf 65918635))) (node (node (lf 21378702983) (lf 218023) (lf 21378702983) (lf 21378702983)) (node (lf 16654588274322) (lf 17482160576540) (lf 16654588274322) (lf 16654588274322)) (node (lf 43603) (lf 13487841511436) (lf 43603) (lf 43603)) (lf 15195755089)) (node (node (lf 48050839) (lf 26218119214) (lf 48050839) (lf 48050839)) (node (lf 49632923) (lf 32257400928) (lf 49632923) (lf 49632923)) (node (lf 113363) (lf 15964957597732) (lf 113363) (lf 113363)) (lf 65400563)) (node (node (lf 30783394469) (lf 7262018771392528) (lf 30783394469) (lf 30783394469)) (node (lf 28642218693) (lf 17482429022286) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 15965762908202) (lf 61196997) (lf 61196997)) (lf 34290392767))) (node (node (node (lf 27017941637) (lf 198981) (lf 27017941637) (lf 27017941637)) (node (lf 16241060825228) (lf 23398997020) (lf 16241060825228) (lf 16241060825228)) (node (lf 6020685853485732878) (lf 11425720323080) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34019333837) (lf 16248963387448) (lf 34019333837) (lf 34019333837))) (node (node (lf 74257) (lf 219517) (lf 74257) (lf 74257)) (node (lf 15719492133) (lf 17349552955420) (lf 15719492133) (lf 15719492133)) (node (lf 8600134121530516) (lf 6625951826855956) (lf 8600134121530516) (lf 8600134121530516)) (lf 32409246417)) (node (node (lf 79387) (lf 17482178690124) (lf 79387) (lf 79387)) (node (lf 21732013664284) (lf 8951422426589230) (lf 21732013664284) (lf 21732013664284)) (node (lf 25475669) (lf 13078745873444) (lf 25475669) (lf 25475669)) (lf 6777925770117435448)) (node (node (lf 31050257063) (lf 12389920552984) (lf 31050257063) (lf 31050257063)) (node (lf 60658375) (lf 8954180064049264) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 14317562913840) (lf 61197991) (lf 61197991)) (lf 33880697))))) (node (node (node (node (node (lf 4650039322884967428) (lf 33874529) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31052357287) (lf 14588952197144) (lf 31052357287) (lf 31052357287)) (node (lf 8106588688450694) (lf 29966233608) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60657319) (lf 25517649968) (lf 60657319) (lf 60657319))) (node (node (lf 27022144137) (lf 209223) (lf 27022144137) (lf 27022144137)) (node (lf 6589011495) (lf 27693980700) (lf 6589011495) (lf 6589011495)) (node (lf 32132931215) (lf 14311925772296) (lf 32132931215) (lf 32132931215)) (node (lf 32408717997) (lf 16799526607928) (lf 32408717997) (lf 32408717997))) (node (node (lf 12853773) (lf 217471) (lf 12853773) (lf 12853773)) (node (lf 25414690453) (lf 23126917150) (lf 25414690453) (lf 25414690453)) (node (lf 60999) (lf 6626089265810452) (lf 60999) (lf 60999)) (lf 16593399697616)) (node (node (lf 79499) (lf 33874049120) (lf 79499) (lf 79499)) (node (lf 33872505004) (lf 8882977827250222) (lf 33872505004) (lf 33872505004)) (node (lf 32815701) (lf 14315696463908) (lf 32815701) (lf 32815701)) (lf 33485089513))) (node (node (node (lf 5511685) (lf 198949) (lf 5511685) (lf 5511685)) (node (lf 14107824679) (lf 11977615236120) (lf 14107824679) (lf 14107824679)) (node (lf 7614145052117128) (lf 28362997796) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481412265) (lf 27950882864) (lf 33481412265) (lf 33481412265))) (node (node (lf 44906123) (lf 210263) (lf 44906123) (lf 44906123)) (node (lf 25681546895) (lf 12531118139420) (lf 25681546895) (lf 25681546895)) (node (lf 15187877449) (lf 11426236222476) (lf 15187877449) (lf 15187877449)) (node (lf 17074789935) (lf 15970869497936) (lf 17074789935) (lf 17074789935))) (node (node (lf 39660179) (lf 16518886776856) (lf 39660179) (lf 39660179)) (node (lf 13081309170838) (lf 23129538600) (lf 13081309170838) (lf 13081309170838)) (node (lf 102039) (lf 14313536385044) (lf 102039) (lf 102039)) (lf 16808995381)) (node (node (lf 15901) (lf 14038120544272) (lf 15901) (lf 15901)) (node (lf 66944671) (lf 14592981903414) (lf 66944671) (lf 66944671)) (node (lf 52837) (lf 8175028698899494) (lf 52837) (lf 52837)) (lf 66451179))) (node (node (node (lf 6907426824589445) (lf 210223) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31317118601) (lf 11566088993820) (lf 31317118601) (lf 31317118601)) (node (lf 10891856397) (lf 28369779768) (lf 10891856397) (lf 10891856397)) (node (lf 8742248285573288) (lf 13492941785138) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 27560057477) (lf 199017) (lf 27560057477) (lf 27560057477)) (node (lf 91699) (lf 14595394670620) (lf 91699) (lf 91699)) (node (lf 32401366733) (lf 7330600272815116) (lf 32401366733) (lf 32401366733)) (lf 34288279215)) (node (node (lf 14592728181394) (lf 33874049052) (lf 14592728181394) (lf 14592728181394)) (node (lf 16255314473) (lf 23399022638) (lf 16255314473) (lf 16255314473)) (node (lf 65385161) (lf 11704335356964) (lf 65385161) (lf 65385161)) (lf 34021427893)) (node (node (lf 20003) (lf 23123247120) (lf 20003) (lf 20003)) (node (lf 11267803498704944) (lf 16520084242508) (lf 11267803498704944) (lf 11267803498704944)) (node (lf 28627557) (lf 15965232353318) (lf 28627557) (lf 28627557)) (lf 17419646130364))) (node (node (node (lf 9808650761) (lf 217399) (lf 9808650761) (lf 9808650761)) (node (lf 61693611) (lf 12392068042780) (lf 61693611) (lf 61693611)) (node (lf 7754883078391948) (lf 6695219449309192) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 15195231821) (lf 13494536666168) (lf 15195231821) (lf 15195231821))) (node (node (lf 27829019279) (lf 214393) (lf 27829019279) (lf 27829019279)) (node (lf 8201201173) (lf 17344989535260) (lf 8201201173) (lf 8201201173)) (node (lf 109141) (lf 16374059555852) (lf 109141) (lf 109141)) (lf 15195230769)) (node (node (lf 48049799) (lf 26220216374) (lf 48049799) (lf 48049799)) (node (lf 13081980261530) (lf 17349565544560) (lf 13081980261530) (lf 13081980261530)) (node (lf 114379) (lf 7330603494040612) (lf 114379) (lf 114379)) (lf 64874167)) (node (node (lf 15692244011652) (lf 14587881629712) (lf 15692244011652) (lf 15692244011652)) (node (lf 28642216581) (lf 17483234328660) (lf 28642216581) (lf 28642216581)) (node (lf 64342725) (lf 8176266186360874) (lf 64342725) (lf 64342725)) (lf 8989227831901374)))) (node (node (node (node (lf 99973) (lf 209815) (lf 99973) (lf 99973)) (node (lf 15828877659782) (lf 17337741752344) (lf 15828877659782) (lf 15828877659782)) (node (lf 5912387943877872708) (lf 15346766466084) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021193) (lf 31703724080) (lf 16270021193) (lf 16270021193))) (node (node (lf 7048439728771718) (lf 212301) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8468586023) (lf 33331146780) (lf 8468586023) (lf 8468586023)) (node (lf 32132402831) (lf 15961205821448) (lf 32132402831) (lf 32132402831)) (node (lf 34019330765) (lf 13494552397886) (lf 34019330765) (lf 34019330765))) (node (node (lf 19499129481) (lf 19344930832) (lf 19499129481) (lf 19499129481)) (node (lf 32932981397) (lf 12528176360478) (lf 32932981397) (lf 32932981397)) (node (lf 111315) (lf 19878928404) (lf 111315) (lf 111315)) (lf 124531)) (node (node (lf 24410653) (lf 17488084270200) (lf 24410653) (lf 24410653)) (node (lf 33324599) (lf 12531129150516) (lf 33324599) (lf 33324599)) (node (lf 58043085) (lf 16789597644836) (lf 58043085) (lf 58043085)) (lf 33484826840))) (node (node (node (lf 18098693) (lf 208165) (lf 18098693) (lf 18098693)) (node (lf 14105727525) (lf 12527371054104) (lf 14105727525) (lf 14105727525)) (node (lf 8177645701662856) (lf 55341104) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407669417) (lf 16386939738160) (lf 32407669417) (lf 32407669417))) (node (node (lf 9431338016052228) (lf 211297) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 13080233331854) (lf 16516862994460) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040392777) (lf 8174200575511564) (lf 13040392777) (lf 13040392777)) (node (lf 32409245359) (lf 16795503224912) (lf 32409245359) (lf 32409245359))) (node (node (lf 76309) (lf 51206172) (lf 76309) (lf 76309)) (node (lf 16930540702870) (lf 12392079583272) (lf 16930540702870) (lf 16930540702870)) (node (lf 25473621) (lf 8597925945964564) (lf 25473621) (lf 25473621)) (lf 34022484723)) (node (node (lf 15889) (lf 16512031143952) (lf 15889) (lf 15889)) (node (lf 34275679903) (lf 17479207796790) (lf 34275679903) (lf 34275679903)) (node (lf 118501) (lf 14315952304166) (lf 118501) (lf 118501)) (lf 130811))) (node (node (node (lf 18632199) (lf 220463) (lf 18632199) (lf 18632199)) (node (lf 15965644998792) (lf 12528165338140) (lf 15965644998792) (lf 15965644998792)) (node (lf 5984022775292528652) (lf 32804497464) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 29152811) (lf 8600953629495346) (lf 29152811) (lf 29152811))) (node (node (lf 73231) (lf 199021) (lf 73231) (lf 73231)) (node (lf 48065203) (lf 17344184225820) (lf 48065203) (lf 48065203)) (node (lf 32401366673) (lf 12938067865612) (lf 32401366673) (lf 32401366673)) (lf 8953355324464302)) (node (node (lf 77335) (lf 26213924894) (lf 77335) (lf 77335)) (node (lf 50166451) (lf 24472764470) (lf 50166451) (lf 50166451)) (node (lf 47691) (lf 8174478674646052) (lf 47691) (lf 47691)) (lf 8883537143507124)) (node (node (lf 13569905189) (lf 8878438315219984) (lf 13569905189) (lf 13569905189)) (node (lf 102083) (lf 8954175232211020) (lf 102083) (lf 102083)) (node (lf 30726757) (lf 15965762904106) (lf 30726757) (lf 30726757)) (lf 17418838718652))) (node (node (node (lf 22720877191) (lf 209815) (lf 22720877191) (lf 22720877191)) (node (lf 25412589197) (lf 14178781253660) (lf 25412589197) (lf 25412589197)) (node (lf 8318658068973708) (lf 11288260397064) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 12814822679300172) (lf 14319978842168) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 23529856647) (lf 221561) (lf 23529856647) (lf 23529856647)) (node (lf 8202250789) (lf 17345794844700) (lf 8202250789) (lf 8202250789)) (node (lf 6128983214008076308) (lf 14312731078670) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 15194169905)) (node (node (lf 29165431433) (lf 14595423774792) (lf 29165431433) (lf 29165431433)) (node (lf 17205148865690) (lf 17488615111804) (lf 17205148865690) (lf 17205148865690)) (node (lf 128723) (lf 12941289091108) (lf 128723) (lf 128723)) (lf 8953906156129462)) (node (node (lf 13838868007) (lf 17474107523088) (lf 13838868007) (lf 13838868007)) (node (lf 8036632797480068) (lf 17349552955488) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29151847) (lf 8389846321647658) (lf 29151847) (lf 29151847)) (lf 33881725)))) (node (node (node (node (lf 75403) (lf 203021) (lf 75403) (lf 75403)) (node (lf 6587436581) (lf 6344752262828056) (lf 6587436581) (lf 6587436581)) (node (lf 31327621831) (lf 14523743364132) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298765219880) (lf 25266518064) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 11279883) (lf 221519) (lf 11279883) (lf 11279883)) (node (lf 8468059687) (lf 12530312829980) (lf 8468059687) (lf 8468059687)) (node (lf 8389164252630158) (lf 5850795049756684) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882986311862476) (lf 14319991431236) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 19498866824) (lf 19352552976) (lf 19498866824) (lf 19498866824)) (node (lf 16792832788628) (lf 8458289310373918) (lf 16792832788628) (lf 16792832788628)) (node (lf 111255) (lf 12251945788436) (lf 111255) (lf 111255)) (lf 64349875)) (node (node (lf 25677346447) (lf 10464712994832) (lf 25677346447) (lf 25677346447)) (node (lf 8470158879) (lf 14042957649972) (lf 8470158879) (lf 8470158879)) (node (lf 49759) (lf 22294847526) (lf 49759) (lf 49759)) (lf 128635))) (node (node (node (lf 43324037) (lf 207143) (lf 43324037) (lf 43324037)) (node (lf 7663276553) (lf 14039199553560) (lf 7663276553) (lf 7663276553)) (node (lf 61709003) (lf 32002333744) (lf 61709003) (lf 61709003)) (node (lf 33483510473) (lf 14317562916914) (lf 33483510473) (lf 33483510473))) (node (node (lf 9434638161548292) (lf 218465) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 16380782791822) (lf 14592978742300) (lf 16380782791822) (lf 16380782791822)) (node (lf 13040392721) (lf 11701135102988) (lf 13040392721) (lf 13040392721)) (node (lf 34288819919) (lf 16798724450408) (lf 34288819919) (lf 34288819919))) (node (node (lf 24333593235) (lf 27431573532) (lf 24333593235) (lf 24333593235)) (node (lf 14970409) (lf 14591102855208) (lf 14970409) (lf 14970409)) (node (lf 25473609) (lf 14313548980244) (lf 25473609) (lf 25473609)) (lf 34021435061)) (node (node (lf 25442841) (lf 5921851526102032) (lf 25442841) (lf 25442841)) (node (lf 32313) (lf 16519547371592) (lf 32313) (lf 32313)) (node (lf 120551) (lf 22313725990) (lf 120551) (lf 120551)) (lf 6849983639570143292))) (node (node (node (lf 52236935) (lf 197939) (lf 52236935) (lf 52236935)) (node (lf 20492643227170) (lf 14589757504540) (lf 20492643227170) (lf 20492643227170)) (node (lf 27567950477) (lf 29981999172) (lf 27567950477) (lf 27567950477)) (node (lf 65920747) (lf 16379159829554) (lf 65920747) (lf 65920747))) (node (node (lf 21378702987) (lf 209263) (lf 21378702987) (lf 21378702987)) (node (lf 48064147) (lf 27405621276) (lf 48064147) (lf 48064147)) (node (lf 16520780028104) (lf 18824065036) (lf 16520780028104) (lf 16520780028104)) (lf 15195757161)) (node (node (lf 40185491) (lf 13424771230766) (lf 40185491) (lf 40185491)) (node (lf 49637035) (lf 27693989966) (lf 49637035) (lf 49637035)) (node (lf 38427) (lf 22026412068) (lf 38427) (lf 38427)) (lf 33354359)) (node (node (lf 23264053893) (lf 7191375148781584) (lf 23264053893) (lf 23264053893)) (node (lf 5840188786643076100) (lf 16520352677966) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 8597241703982122) (lf 26511909) (lf 26511909)) (lf 6886012574026480702))) (node (node (node (lf 22720877189) (lf 217409) (lf 22720877189) (lf 22720877189)) (node (lf 31859235469) (lf 17065010286620) (lf 31859235469) (lf 31859235469)) (node (lf 14918913551) (lf 11425699351560) (lf 14918913551) (lf 14918913551)) (node (lf 34020383467) (lf 16245742149688) (lf 34020383467) (lf 34020383467))) (node (node (lf 6132957785691270) (lf 212349) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 15718443557) (lf 33855422492) (lf 15718443557) (lf 15718443557)) (node (lf 32939281045) (lf 16236889036814) (lf 32939281045) (lf 32939281045)) (lf 6633810031208865840)) (node (node (lf 14863981684872) (lf 27431583820) (lf 14863981684872) (lf 14863981684872)) (node (lf 32799285) (lf 14179591298094) (lf 32799285) (lf 32799285)) (node (lf 128667) (lf 16789594468388) (lf 128667) (lf 128667)) (lf 16271069753)) (node (node (lf 5299825683971458054) (lf 11565283686424) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 20745735) (lf 17488603052128) (lf 20745735) (lf 20745735)) (node (lf 62771943) (lf 16790402951210) (lf 62771943) (lf 62771943)) (lf 33881697)))) (node (node (node (node (lf 68101) (lf 198933) (lf 68101) (lf 68101)) (node (lf 7663276583) (lf 23125344280) (lf 7663276583) (lf 7663276583)) (node (lf 31325522569) (lf 15352403632164) (lf 31325522569) (lf 31325522569)) (node (lf 33483510503) (lf 15970863194160) (lf 33483510503) (lf 33483510503))) (node (node (lf 53287563) (lf 214357) (lf 53287563) (lf 53287563)) (node (lf 14910508559) (lf 23379074076) (lf 14910508559) (lf 14910508559)) (node (lf 13040393805) (lf 6625950753114124) (lf 13040393805) (lf 13040393805)) (node (lf 17075330607) (lf 16793892612164) (lf 17075330607) (lf 17075330607))) (node (node (lf 27955371144) (lf 13424765463576) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984091158) (lf 17063668138014) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114375) (lf 12251964662804) (lf 114375) (lf 114375)) (lf 125557)) (node (node (lf 15281266961550) (lf 11976528377872) (lf 15281266961550) (lf 15281266961550)) (node (lf 50163359) (lf 17066620928052) (lf 50163359) (lf 50163359)) (node (lf 114383) (lf 16377544466470) (lf 114383) (lf 114383)) (lf 33355379))) (node (node (node (lf 51714693) (lf 199979) (lf 51714693) (lf 51714693)) (node (lf 5335924988247821348) (lf 16513104920600) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 61707915) (lf 28366667826) (lf 61707915) (lf 61707915)) (node (lf 8742248285587656) (lf 23924338738) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27560057483) (lf 202083) (lf 27560057483) (lf 27560057483)) (node (lf 12866065) (lf 17341768297500) (lf 12866065) (lf 12866065)) (node (lf 15187874321) (lf 13487825772556) (lf 15187874321) (lf 15187874321)) (lf 34288293551)) (node (node (lf 28628560517) (lf 25200156) (lf 28628560517) (lf 28628560517)) (node (lf 16255315497) (lf 17477328748584) (lf 16255315497) (lf 16255315497)) (node (lf 31765017) (lf 11429459545124) (lf 31765017) (lf 31765017)) (lf 33484557013)) (node (node (lf 12817) (lf 8455126335372304) (lf 12817) (lf 12817)) (node (lf 66109) (lf 8954174695340104) (lf 66109) (lf 66109)) (node (lf 120515) (lf 13491331172390) (lf 120515) (lf 120515)) (lf 34023008957))) (node (node (node (lf 43855495) (lf 219445) (lf 43855495) (lf 43855495)) (node (lf 45963947) (lf 17338547059740) (lf 45963947) (lf 45963947)) (node (lf 31867640517) (lf 9639013914632) (lf 31867640517) (lf 31867640517)) (node (lf 61707947) (lf 15968178829368) (lf 61707947) (lf 61707947))) (node (node (lf 23526186631) (lf 219505) (lf 23526186631) (lf 23526186631)) (node (lf 92725) (lf 14596199980060) (lf 92725) (lf 92725)) (node (lf 109267) (lf 8599299261767692) (lf 109267) (lf 109267)) (lf 15195755057)) (node (node (lf 41758355) (lf 16518892544046) (lf 41758355) (lf 41758355)) (node (lf 65895083) (lf 33331146848) (lf 65895083) (lf 65895083)) (node (lf 113355) (lf 16377276031012) (lf 113355) (lf 113355)) (lf 66974455)) (node (node (lf 24338844293) (lf 14038125811728) (lf 24338844293) (lf 24338844293)) (node (lf 30789702341) (lf 8953350866919502) (lf 30789702341) (lf 30789702341)) (node (lf 61196965) (lf 16790399774762) (lf 61196965) (lf 61196965)) (lf 17557085609182))) (node (node (node (lf 27022135941) (lf 200005) (lf 27022135941) (lf 27022135941)) (node (lf 16243074880652) (lf 24204306460) (lf 16243074880652) (lf 16243074880652)) (node (lf 6020685853485730830) (lf 18268315656) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34019333805) (lf 16386402865208) (lf 34019333805) (lf 34019333805))) (node (node (lf 6581132813) (lf 210303) (lf 6581132813) (lf 6581132813)) (node (lf 15719492117) (lf 17486992433180) (lf 15719492117) (lf 15719492117)) (node (lf 8599858840176788) (lf 6907426805663764) (lf 8599858840176788) (lf 8599858840176788)) (lf 32409244369)) (node (node (lf 41760403) (lf 27700019278) (lf 41760403) (lf 41760403)) (node (lf 49638061) (lf 16516057710638) (lf 49638061) (lf 49638061)) (node (lf 25475661) (lf 7331840444631076) (lf 25475661) (lf 25475661)) (lf 6777925770117427256)) (node (node (lf 24606232199) (lf 12527360030744) (lf 24606232199) (lf 24606232199)) (node (lf 52792967) (lf 8954181137791096) (lf 52792967) (lf 52792967)) (node (lf 64872167) (lf 15966836646960) (lf 64872167) (lf 64872167)) (lf 33880689))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc49fb26f8b2227e5ff30ac8b460cc82f20ba81ae7fc4da36ce847a3685ff73418cee7d85ff309b9fad7fbc37a5b15feb0f686417f9cb360dc837a0da960e4e3943e2d183067bc82b27ae83325a787121d1819e072968e5ab85720f68d4e3ec9fe3150920e425d1ba4255fdf26f89f947bcefe194c65247b5df77be90e543fcf5e1d083067f586da43f9df57f6dfb23bf5fd72d182ca0c183417f4cb223e65fcf21a8af17f2c27200e5fc70ae864e1958a2a7eb840a0bb827a00e465347c91c9193c64e29486517f0c2ba7efca8a0ba5fbb26e8e4a2765ea71d09ea57edc1064585fb330d91c97ebc0ea03680397eace563bf5ef32d19ef17e9ceae7bb5f073cc9f05431d2024314d7f35f9f9d794de524315fa37c491c5453d2024538a197e7ceca3b48b8543cd0f643c5f9b483912746e91257e5ce4e3bf424b18e864209285997e4cb461d39d8927ec28227e5f8f29e8c1e3c15f8b29b89762d25f870729db57e0c9c62bc5f7f04f80397dec99e24b5f773b18f1d7dccc562e18cee3d38f89234c9ba2978b4a27589361e988d17dbcb2227e5f6b18f9f6747490c97d8cec23ae8b857b2deca47f5f5f3d68f562e15f5b2718f5638e5e0b26f9e097d5cb423d7874e3f35f5307289257d3c9be2c789f97d2c9be27e5f471ee89f17d0c9be27c516f45c916d7cfcb421d78d723f25f3b0b181231ff8a55047c11e00481217b8cc567b85f3735f8d8a2e15f2b3af8b423978e723d19f297ccc59e1b35f2f16786d57cacfbe7c9cd563588b857c8ca960ba5f1f2a59edd7c6c30206b8331435d0f64355f172a38c6e3c95f1348091fd7b0c6f27b05f0f3b182ca7c2c59e195564f2cd8eb61c78fa9531d4c65935f072cd8eb61cd8fa97c0c4ce2e15eff3ad871e7bb5efb47c91ed44ed1f644f89d9209c826444d13a47c91117bdca967ba513f474913d7bcc73e0b29d897bbcb363cc8fde7b08faa47b91f248154c70de94c57bac2b20ba5ee72fb8fbd7b8cebe2d08c3e2e18f5a3558fbd7b7c2ba0ba5edb26f8e7e7b5ccae2e15ed33978e722e15ecf45b91724765ecb48090e17b1c2ba3b586557b0cfde7afcf323dc5ebb0ac9d897adc87e2bc5eb33a19eaf2a18f1d0e8c0620e85eab2c787ba27d4c0f3038c0a2955ea73d79ea33b58fc12e4cb923b98c2d3cacc0e3ca5e9f01d81997a6c4be1c34f9f3e7904d7a5cbce27b8ea97a4cbb23205e8f2ed8c817a2cbfa02d84257a1ca520bb44b304b853212c5e833b19e7f2a38c7a3c85e7b1e488961ed5e7741e904d441d15a4415e73418904d79bc25679ac0760a15e672fc8b85798c7fe00e5e5f2a08a55796cbb63215e5702189ee0a54f2b030842132cc08632c4f1b3c68a2a3ca51974709195643c30e0c28039640d90e1e0990112ac39212a5e5348091c5793d0824059ded404cb7a365400f404800d231cbde36f8c2d1f7c79a23187dd42bc08218683d122fc8be22a8af13e7d1e242b4f8f3e38ac23e75e4b083815d791c79a1f75e430308a5578fcbee3215e3b01e84e60f1518b326839204a889646251ab02d841d462ddf212c50672d690664799179407d01e46a5063478906141ac12a2259df212d4ce70228bd60f34b9f2e7879201588961ed8e5a33950174059069300cb5a4079189247c79e02e891e300880d78dcc9a12b5e3334b8ca73298caa2bc5e2f41891e24285e2b2e1803a1048b8600e8eda789c2ce1975e232f48e2e0f4801a16e5e1f38b8e99786c12a12a50b7419907f479907d406d01a42d5e1741e9029784c79a0228bd61f55e0f1e6808a2f587d9782ca8627f507b4789079781ca2e19748df2378abe2345e03339816e77fd1a640cd15a40c5dfb40b91034709101415d1c241550fb40a90fa05b82661ed517f405917e2d65df70518cb61355df3337907a478919d77bc39202685320fa504b480904977acbba31f5de72f18f895cace2e1848ea151ad46a1a19729778c1522bc5ddf38b8bb63a55ddb0528af1775cc063288da5324d1ce47490e9323cc922d78c8d20ecb3e76a482b20e882a2955dd332d8d9973ecfba3674cbb32e84d5707dc1e3778dd673e5c1f7068dca7075dcf3d98f622e15dcb0c08039217c7fa1ff8425214c85e289885132cc79a27b8bce1f74caf32c8cae2bc5dc72a482ed458ca920bc4c3b4588c3747c91392d3cc3a2d38c35770c302055489f219889d76fc87a24c5023408912976ec7461cf96e576dcb3e1fd886a262892576cc4be15a5daf3d484be1c186d976ac7f624b5da73d78fc544ccf523e650ff2d08ed63d78fce15286d9368d8ee63f844e6414d9f3688b6e36742f72a582f10b8c2f628b82e11b4d0fe47991311b3c6d22bb86cd768cc9a3365d9f0af82fe0d05d9b0ec8c6a12645571558425765cbb631f5d9333e8d1e2e15d8f33f8d222e15d8b0c183355c8ca4a28a810e21553834e0963e0d793d54e0c3660e19381518d722518866251657231a186725c8413f04d813e2bc5d8709585b9760c38a0e85d7f01d8195) (ReplayFast.packedGroup 6 0x2468881847c7f6249611b21c88cd845c7e623d611330b91534549191843c86e2bc4b2f0b38b2d30ecc3a274610b7e688f1841c8fe7e68fad444cb0a1ea911227551bf40891bd840c2be00e60ff3aba0fb3cc8fa983dc3060cc60f3055803983bcbce1f560eb7ec89d13aac86a2484e9f3aa8b663a760e71f9886623d60e30af8259837cb9a4159d81836c3f21975e270ff9e25825cf463ef60778298fbd810c86623c5f7b30484a57dcc59e1935f3b02187d57b6c1ca7b0c86a2495e7b34f87323ec5e370fc864d786cec63c85adf01a807227d52030b380af02b8a5547cc7ca7d0511b1fd884d2cbc2c200e489b2508cd622688f24489119234cb2e23451e730f9f71478ce627b650fb1e490f9474ca8a82547c326f87c141acba241a51cf2a5a07d46eca9281d51af160a04144aceb644a45ff17f9add466cb3e7de43a32eb83a1461cb1a7b051832d19f3912cc38e12c51732e89e7943dc39278645970e49e350f8c38e0f843970e58595166c39616643eb0e383e90f9c38e0f944b70e484b512bc39212b44bb0e484b91ebc7921eb47b31e487b11edc7921ed43a70e283a523dcb3223d49db26e89d9274c9ba27449df26e89dd2d2cb2e2d24fab2cd8fa90cacb3a0ca4faf2cd8fad3e9cb363e94fb72cd8fb5240cb3224048ff2cc88fd23ccb3223c48fb2cc88f9430d0f6430510f45c910d454d1e64545053479905141dd1ba41d4a1b4748a19447d1d247350df47c911d42ed1f242e508f480908d1fcd0de1fc517b43791ad456d0de466510b437910940ed15a40e5027456902545dd1e245d400f478800d2d6d1822d6517745d8b59455d1862d6515345e8b59286d152286510f4558a191fcd10e1fc43ef2f8838e0fb5f8b2cb9f897d1ca822c79f45818c2b20cd4fb32cd8fb1803cb228035ee72d09ee5813ca96813605f2a4a061788c99681750cb3d190c95cacbd25ca46131849e21769cb427695dbf2cf9dbd1f4c79a1f447db1e687d938ec9c638e425b272825927dc9be27d49ff26f89fd220c7a222060d704d9d7d1f5c79a1f549272cf8925203c79e203492b2cf8929248cb3e248492f2cf892d24ccb3e24c4fcf2d08fcd3efcb423ef4fc72d08fc5834c2ba0bd433f2d1833d0cccb460cc43372d183353f0cb423f04fcb2d08fc97f5c73e7f560cf3d1a0057d6ceca7d65d9f2d19d9d832c2ae0b960c73c78f1a7f98eba7dc43432d18341830c0260a460bf2a38c6e3c560bb071a0b70c187460cecb460ce60b37e88efd82bc9a221360ab2dc8c81803c9be3a2a00d7b9ced27b960a73a28e6a7c960a333b9f9d827ca520ba5adf17c86026b7609b3c78f263989ee1825c2ea0bc82727eb5f1b2d19f19824c7a6213608f20c8a55822c73e0b286551bdce5a1bd513b04182b245846f726e8b1a1bd9139821d14647e60830ae82ed44ecf72099913981fcebe3c78f263999ee1444d1122074f037ec8f0181ec1ae06e803981dc9aa04182e6293885981cceae3f48f322c686f639391ee3dc5fc30a09fc1324cc921e347871e19c0981bc3da6cc606b7b2878d3d3cf4e3d28b85445d1d2445601b8068f19819cd068195ff739e9ff5819ccee2e160630ac81060b9605f35d89f1800c34e800605b0f69b2d47fcf0647191c34808b3647f8fa942cd1c242c60573b1a05339e8f1d813cec63c9604b39e8f19811c2b22d181c608f833203680ea0bf9dc97d4cb461fd899a7d4467f19f8eb23c15ea335083da6cf49fb2a289f976acb461d69ea127ccb4627c4d33061803927cc1ea76a49d726e89d51f0c9f27d187c234c60434018c2271651b337c91ce47491b17dbca867db603f3c98bf6295603b3af8f1d427c34e4275ec71d09ec580bcf5280b5fc7167873a5ab830a0c39fc527ece9227e6037041a03326a823d80bc74a432601f26a8e15806cdf63e35ea72d09ea5805c47a63a5ffb26e825e2765f2f2a48106090823e04c819a01f80762139ebb29382e5451d172451512348091215abcf521c09f2d44ac7327fa509f427a00143fcf167d69ee1432cb42805509f43f8702806837a7fe8b467ae82b20de94c61a0873e5a787465a383da15c874e5b18eb62cd87120c18b460dc83324e3819e07296ae35385424269092427917247490f644a90ca485a01e3ed8a122aa89017dbc9be7db602b2828a06190602726e8a660998e562c489d97d1c9be7d15eab26f9ea9808c37a7fe601f1c4874619083da5a3601b0de9695805cd723f151b746e91b5804ca2e2948f1d802cb263448f897f9cec230f8f1543fdfe643fa0017b1c59e7b150ff2d08f521d383061b690fe0dea00a7628a527d5854a0ce600b531969e19ba00a5a3600f1f089f1802c5721c59c0d801cb423af8fc143fced643f9f557fbc74e2d09eb97f9dfee7f9a0030de960d7fdcf8e7fd8f1d7dbce767db5fe77f9837a7fe9fff2d19eb9762cb467625fe71cf87460de9fe67fec36a50f5fe70ac94c65a7968e0f685723ad83062d183727f983324e3877e06e8416)) (q (ReplayFast.packedGroup 6 0x8d5d3ee0d494358d4c12e12a5af7083a349285ca166269862117983561aca963c945e317885ea6bd4a17285986a1199829285c45611c984118edaee740845e708463718e8a1618d634f117846a63f411b2a38a9604642d30b682d1058c0561eb9dfa05840470119d818d2c12a41f5e2f0149d8120dc836784507f327851a162907e12e454b0269e2d135c54a1355e2f2f885221629e2e0fa634704a850e12e63433538fad23dc7e625288f5192ca523ef8fc230185521928425693ce2e16e5a036809a4e6b885d271b4197019821e0655a37548836e5105a036809a3617a9acd680c5c21719a018cfcca234b5a6f69b9b0e17a9cf58cec0a60b6a0258cdca862c88e767d063333598802248632f2c7886a2638d0a1f288c983fcfd283f61432c9a14101cc83e2ee80721f651bb04191ba0b98c5a2939e46213632b2ec8bc23c5632729b894a2d24143094814200e63232678e0d8c7c0b68b4631b4839212449916e23c8a022d263172a280ea09f82e5886ca6e25d91c173bcc663c847d701c8bba20f87d56d5dcee7058dce73a5a3b0f687326d558ef63b9ae66a1844a63958ef63b843211898f563bd91210d9b61637cbc62f38f8d636d8de117844611d98d9637d8de11a843a63b58df68e98dd809c06a0465de700480260a243bb0ee8e8e18a50c339590c171ee21a320514b2c88e8a7799f41430e026099914a43086096b5c5d669d5acb73685c26be5a3b1149a7968bc02e0a559f368b9a3a6b585f267c5a3b17b85ea68e5a2f71e9a2e1809ac93c0ce563c0631301d8295155cc06155630f2fc8edd8c2c08600e63073f18fca3b49f5d8c0cafe2d2419704c8195454d15230c62c7304a2c58bfc08202289f58b4c4263b48c063f360a7263a2d181de0a681d8e1132eccba1b562fb38ba2f72f08e998bbdf428bb9f498bcdf4a7d082568bbc0860a14ac32b08ac61b662eb12f84f544bc9aa31d8859435d0d644b62e729382c6249a2e321e80397aaca827aa610b01d807e27d60a335387e6219a10a3ed607b8ada07981dcf46828a07581ee07a772e2b60cf833a0b19dc98b7df9e3f262db06c81be00e62d704c81f18b4cd6e21a8e162488c463178a4a87f4d7f3f08d7e3f162cf042823d8b2c3060ce62c728b8a4e21562c326888518afc80607089258aecb7a3a86287042a2858adc2fe0af83358accd861eb62af26a8241838c2fe83862ab3bf86523de62a712f84fd8a8cb2634a8f958a7c066065629b21988f98a5cd163e546cf12f86cd840c2c684057ab3ac8eae56056fb5ea8d425be51db4768f053c0ca663c089d98a4cd163e3628f3d68fcd8a2dd5e72585d66c3628731d89aa214628334585050b4c24e0b460c3004a0c189fc08289ecbd20f4484329c884189dcd1613d6273067832989bc0867915fa3073823d29fcfb27e88f05210ca6629f947520bc84220b8a552fdcbf62fc8a5589acafa276547b51e8a765f1621b2eda219899c3920e851c34708b49898c1ca0cc625f299a25b3958b0a85662571ea89d5821e0867af6253393a24f3cca0b23ea5ecf3bf9ece2d2624b3ab8eb25d762474359215890ca663928b0e8565f6b3ad9f6a482507f41f90a588fc10e0ae916188ece8e3e362374078cdd470d1c2457429b2c98d12232428f0a6801a0a362333928efd88bca8e31b884988acbfa10962272698235888c5b21678ea5887cd3e3ec621b2ec8f8d32ec14632e51772f791751bdcf321bd62170f584a1884df263ef620f1e88af1882cd6e24862072fb9f5d789c3f2789864e16b8039880cbee2ed8b8587fdf5e3ef56af0c196ad87eceae3bf4c6b3148c6a2e161f70fd849587ccbc2455cca22e1510745591061eb61ef3d786d587addfa1eb61e731e8f25442c45a7094d87442905d35ecd8635e8b85878df4a7d08f8a09fa1df2f187d50c0c30207583317ecc80e2954ef77ec8ef5476d10e47661db2ed9d96875cb723a661d32f387d1236c87223661cf38a8e99872cd1234187d5871c13206461c319a8efd86fc7f624861bb0ae82f186ddf1a4744f4f7648f4e3e261b304382e186bc1060b860a3341a0a186aceba38e5e8728a9e85869cd122698e19868cc72812619f1f9a041866ca9631c8f25865c1c200e619331c8f19077c342074c1d20778039155c0b6155618f30a867d862cf521c08f99861c8162069901860c1020b8617f3d1a17b3af8fbd85dc1020bc61733318f8985bc5b238e5ebb2899eb983eceb683e616b3198b85859cbd67915ddf1899dde18b616329482f145ad12645a45470ac82f10edc54613284960ed8039857c7a638f9f411d6c75a0cd48271ea8b0a20989d5856dfda276615701f87d5849e12648361532948335853c2ca3b5875a195614b1d3a1473d78fc1048c0b204861433d38af17fece3e7fe613f34f8fad84ec86e2e16137764886e23245a33b385a238e61332aa8fa584bc4ca1b640ff03f87c6213612b2e188763568921849d12623e61233cc8eae3e9609382489d1246ccae) (ReplayFast.packedGroup 6 0x92fc86624f8d4e92ee31a3ec630324fa30192dc1b686564b307382390f4c4be0f464af339885192acbd20f362533aba251929cb3e1fd9e5d83acc2a2c287aa83a64a30ff8039079c1e600e649f1e9a285926ccf62e15e0728a9e05925cf3247064931fda3d9870ceb2870648f02a811530ec95e1ea8c3a2d2628f8cfa28e34b62bb2d8a2b94edc95e4ed5e2b13384ca78a47c32a087c1922ca2a28ba3d5921c6ee393a4821948ef93dcc6ee3938f7177dc78e77d8f6d8a6cd428a651b346c8f05920ce4e3358f6d7dcc73a7dc647f3118c5e7d7647b0ea849591dc79e2708a5591ccb4226f8b223d1813d91bd2560d9928191ac1760608039832ca8a09ca0c983aca6683a63938e3a391919dc5a3809c61905c1be102a415918dce6742889666b645f169a45b0ab8259827ca2a82763bf06f87fe8ef641b2679fa172dc2ba90682f170adc2a1dd878270b5c2b709877a73247671d987761db878270a47671d99c0e1de9cb51d9c7721d99c09905c7fe03163ef041a4168fb5e47216884e2ee9e45915c0a201981157eaca667ea625b25c896a25093c549dd27600e52674998039824c28286040d72998e568968efe09791ca0b98c36293a091034c0d200080d53becefa2818f09914cd3a3ec9f9a8a660eb83a8f0985dc2ba85d62c72998e4a2748f0a1e9a2c5836c7563b582ba836644f0ad80e60b95fdb29e8b0a1ea8e567f6644b1d19d898b3ceae1ca9eed82cce4a2998eae1caa2ce83f877682c611f266a11d452cf463f08d7e28a9149911ced63b285b98b3ceae2c28e4a7bb50672c587aa90b4deb0738d8e24b4ccf2508de9306c9aa8b348f32198d3a3ec920a483911e7d9912646d88f237b8dea2848a021fa87ee3088c1a333863e1908efe38890660fa4b372cd9f12453a4432a98fa990fcaea0cc63d32c2a255707c37e0e093594cad32a0d783664cb532b4ca9429152c4461525b577079b55209ca62209511329891118d3c4668d35e7b3ad9e7951ec2be0cc45e317c85e11fcc84251e40ff2a080fd1e5c7961fc5cc32d09cc163bcafa63b4bcf2f3a3d18f2cf328f2464b02f86490b4c0a60b4475b0b287595abc73e5ab43a30e283a145cc05645c643b38c8b7a2dc8d9a38d8fcd89fc62289f600f2a0a00d90dc5aa7d64fab3ab8fa98b8c92e24a88068b864333b48eca7d79f263f15e5f26f9e5d90bce4a7f6dfda274642b25287e623c491b2bc814a24651ef3ab91ee7af489b2198b1622664270c18b463d48b262bc64230ac82f27c69fad23dc86623d531b400900a4c65cc3270879e2a58ebe295599f730999e2259cb9907ce7a3e3641b28a8659905cb762da8c8a9008c81904dfb60bca40f0408c858ffc9a28ff640b0b68a55751cf322c08a723ab91c1750dd4270f8db6751640767c9a521709a05900c9aa8ff63ef1e6879e2a488554bac35248846c71b18af14b6ced68fb429b26382994b5d2d624f895e4b652d74ba894a4b5429b1e687a20a663ff1e6879e0418a9221363fb267a3f94c7d00a3fb931d46eca9246e63fb1e8879e882622f1e6879e88b63eb403a3e9815ca9681563f72a189f58fcca96270879e3b1a3ef0ae8a558facb86401930a3fa93163af8b42270879e8f98a9629582b28f063e7492836a4a063c38f092818f8c6fe8f7c3aa18a63db06d887a24958ef2978b49636d8da63b63d70fc873a19763d327b87d98f3c6fe12f83c213c63cb3f7964d85ac74a8514f7b313a1693dbcf6e2a88f79135c14632d84d5357d60e50f834654547df01f8bc61f7484735a8d5e2e1483f2b38ab6211883e23363c7004801607d52c34b08b854cad32a0dd93e98f0c34e4a763bf0fd80c58eec59e1d863b77b28fb18ecc34e59163670da837a50a585b6168b468009e73524836654558372fe8419166ce2216656df5b08fee5b743e379c83e1603c48e8ec447b11e9836603846a626588b0d594915fed7fa3fb97dd436c846321439743690b20e558672b48ace3578cc1616c6fe616877a8d9585b6198782622585702a80a2159581f607986260a8432615581f8ed981e11598598edc43e10b9835462cba246263b32fea3af02a84218e8cc9a12e580b3018419601c0b610558036009856602843660a5803601842e1109801601d806116981d610d6160d3953d604d0023f7970911ed81211e846261058136048466600638b2fea389285ca168e8a3b28eb98618e8ca1610a982a60d843e11b981e8e898018ecc42a10b8456116985a8e8980d8ebc432118842a28598568e898098eac0aa10763a702a84158e8c0aa8e7cbfa107525b4969fae4cd639b12f84f18e5c37a0dc93798e4d4b20e193318e3c35e0d383664d663838dea3818e2c41e00a8b858e1c4121966383523a37f0de96098dec34e0d994e583cc40a83c637702a8c0610763734038fea3ff97ed8dbd00a3fe97ed8dacc9e12e635f27ba26d14fc09a14fa35d8d9c77661863632fb8b3e2d08ca237d8d918d7cbe60fa635b3408b85509d60a0db9425))) (q (q (ReplayFast.packedGroup 6 0x7aa95d62c3a2c509ac69649f927a3ab9516954893626a899a57995c216088f1049dfc27b795d6296a231017ca7a46c400f95da5960d583660d380d616f8b3a0c9a39291b957249e927e57c8eb219d871a0a9906657589ba2998b0e392a24290ba522097805e471a182431914e539864218f809e0f6824654f826a917a16a40f9e8600381267eb50670d3836641995ae0a9871a19d8eb20c9a392035a0920a09eaa539959286391c643186420f6a54d419c2a61c686763ac834e0c9a3920d990ce5758a663929066890a522564825e471a1b204190c65399e86190a16a0f6953d433e2aa0a9871a19d8eb20d3832691ba3920d980d68248a8a0a094e65458f5e917a25243390c646d91c68639592041a44e7a1a46a85995e63ef8cd63088d363796253190863e0f6858e894953d8aacb1619d8eb20d383268e483661dea59e5758a663929066890a42e8aa959209787a63358a9204195e67ae89aa213659f0d383268e48366035a0920a094e615ca54f953953d863ca7a863659b2698241965e5760d9834e57c9ec6035645f0c2a45d964c1b208b658f04082f2962c4a612582b688a658703da58309e82e195fc9928f6657b036a46a08e47cb09787ca575656726988dd2b0c74a2b047573b587563f0655b06781a208f899e5704ac31bf8ac18b3c9a608e62c321a899223554e3576858253862531d286fe1b3619f1f19ade842a2fe0235fbb15c94e9735c93a86740d7035a2cd1f2cb0e7ee40d7952a5761a280d6393834e0d987ca8579cd6482911e3be8c128e38a7a29995d656b95921ee81068b047cb0d9834e1f295f1748c3669565cd71a2872a89447cb8b383660d395ee1f2a38d207ca322bc47cb2079d2226987ca73586ee393868a0d9834e57595722998b0e3aca42e8aa87a6331951606288dd748c3660d380d656b47cb8e380d60d3836656b881e0c9928254589a62c78d1a06288d608e88de090886e21c886a02887ca07d9f9e85a481f1a2881e3938ee22a6481f8e380d60d3836656b9cd695d8a8a1bb8e4e1a283660d38b3a55c95e63ac871a0a9881e748a52a3be9f8e8de8c1256481021ee8851748d1ca4779efa43c8f6e95c878e54f8dd61d29d21207cb1e1a2893626489a2570881e5644a9b3a79d15207ca7a30787e620791da47d8aa62a68f71735ce4e1a28ee29598e9e73565671a2836695965770d583660d3941195cc72215e878d95bc18a090656b33984f9950d90e2bc648704c82417b3cb0229c9ecd46fcdee46f88fd035c0d68b3c34e0d99559035e54a2c58e4e1bba2ce035834e0d995f1048c9aa38640d70d9a54a1a280d626f83260d383568e4a46e5048a8a95995723ac871a92195e69509592041a0ca0488a527ed41232d0951680da166048a469950c2a61c68eb21bb8e4e1a28b162ce8a7a94891c647291de41290c67be90f21908f721e383d62ac8aa60ca914e06785221f9953e950874a15b64871bb8e4e1a28b16335a4829218c1e77da2aa47a959215e8dbe3778a02448810654fa0427e895c1959c34e0d594122a283268e487423b5a17685aa37a54f872215c9c0d958c4be13e655f532857e4cf654b0d9a549953e09e85a60b32478a55207cc1e29e911e2078a0e7e340d70d9a54e0358ee23a7834e57b955a1a2a0b2392834e29995f256490663ac9cd655c40d7035834e956c35650440d7035a54f0d395d5035e54a0d3955a0d3832695386ee1a28e4a2c28a662a4a39255c81063ac80d68aa89aa955ccd6579654f82c834e9536553041a46a090654f7a995f1952c34e57b4ac312f8ac1514c6761a2869a514652b1a3a529920c6ee92043b73d7874a3f283b61b665470ad87fd950e54235b8d725bb65435eb8d8e5bf653f1a58676599653b3b587423f265370ae971d735c74273587727085e471fd899a79165330ae810e771652f3a38e6e2e1652b3088ef9949ccbe220615f1caa0fd798c79e79847971e590717dccb0a307a2564448c3628391ca7e34f0b0fc9f71207d11e4458f0a857881d948ceb219d8efd947cbb231f651b1ca871a5d7651794596fe1609651945c57215e9671031c0c600e63bb1b7a3ba1b64e8b3a28d063e662972668839201cc1e2588ded0ffcf468a540df25081a28a640c72cb83fe03781c220180c5944c10a216650f090890e08b61d701ea4a9731cb5e87545f773185f66bb650b30184a1941cc0e10864d72d7a4d5940cb762e08ede91d64ff1259e8a12962af299a159859c1068ab408b022a16593ecdfa3ef58df63787d193dcd3e3088a7d93cc0820f35fa32669fa193bc10a12864eb0ea862d939ceda3b39d8d46cc96246c64e33898e9a2d78edd797c41610680be30347ff1ff9e5d87dc0de87d64df03783fe12550af7c48fa92f5cbd642b5fbb2999fb9242c90a2bc64db2f18caa34b4bcb2f283cd935cb6e34b64a328b8a2a9288659934cb622de8e99933e4c68bd440b102865d932dc267448dbe7414a232888af1931cb662de8d2d930ca6629e9769) (ReplayFast.packedGroup 6 0x47195ae4129f122698faa08f8ab289c40df3d4810229e881226f8b222a2a0ca1e587e65708b3e267903e08fa10a07080dd1e5cb223ab8f522cd91c63c18efe3048e3e7d09f4a021a1ca3e687061e586420f58bd612747973ab90d27d9910e482a4410b5ceae85da1822a2825e55682d6575472f049836602780d2748823257c872a3ab8f520408a7a2ce832627e95d61c089ba1d9a46e0e595721d882a690695c21f9910e47690d2304a2161904397068a586040a1761678f0a928830e8ee814604e822d08ccf520d9810229e8b3a0c99ea680b823291b955a55c953e0a98eb2956872e57589ba7ea9fda47195ae453a0a60e5472f1cb89a681da0091cbca8a2c88a7a20495ae8788e3e81da1c224d899e47195c2448a0e51beca2a85843971f995c10cac9f683b9f49034e37a0d380d10bec73a76c40d302788123b880d2323836646b95e5034c2fa1a5809e30a8a7a2ce80d20e5836657ca24a14f8f062ac8aa6471904a7c48fb234d95720a991da0ca87e21f9819e46695c10e5c36694640d304982fa1a5809e30aa57629e83260d995f23ab872a14f8f063cf91de43ca46e1cb878e1b98f6a5458d160e580d256b89a606288de3398505034cd163d4955a0348f9a0ae88122219fda57589be2a2a3163a28e6a92aa0ee14184f627d817613182727eb8b8600e8eda20284126008a550e5c63216f859e1be83966fc472f15c953e545873a1c1876514fceae47f42fb0d381260d9809e1a582fa30a8a7a7a9a02e55c953e3ac867e794872d0bee42e30a88123b88c8e70640d32c88b2657595ae395a0e902dc68a1a5869a50b409f0d3a576952836603483b694d80b688fa24a946842a0498b3a0c995f255695720a982fa57589ba2999faa471904a4319f1245386423ea8fb20278bea2ac832a23b879614f42fb88f81062c8a0ca86782fa1d89cd90bed28204182fa00e81b208ba46a54543b704982331c09c2902dc34e02d40df00e990e04f8af2052823102dc10603782e2097a536049832657c955a3ab872a02d95d629982d73959faa85691c62a890ad02dd5f255694e694d8ee28fb8a923d489be8038b2286783ce0b5953e15c83b602d95721d89a3a6249e5d0edd5f23ab95e634f8c223ec920a483911e46da52a3798e3e85c40b726a8a9204182ba0b98b22867a0ca26f8f52859a03604c803a79880b6213885a60087ba27b882a7cba4e61c18f990b5cb22867810683289be57c8eae49f927a94d8ee28fb8f5214282d655c9fb629182b600e990e06c813e2bca032953823221e8872579893657088f256b42d7905873a6439dae54540df2a4810604989fa86ea53e037834e0418a9286ea24a2ce95f253995d655c953e26e8a660a9912a43490c67d9910e471920a1f8867e79e8c1223940df0418a9286ea51a04989fa0d381a20418a9286ea24a3b8a3ee57c94e6575957229982a603795e6308867e471904a7c48faa3ec8ab234d8d3a0ca95c2067a295037c10626aa032037824206c81be34c9f2d068c26e91740df041a03206f89aa0909fd2954818209b91b9034c34e0d9a57695281060498b3a89095720a98eb21c68676037955a06880d254f82d657587de7ea95e647191de43190f218fa57254585ce7f4a25e56b42d74a081062c8a0ca8679fb60ad8b2226f8b423d4990e00e8af291c814a08b40d310a86763ac928204182d607e850a1d29fa257082fa0ed95d626e8a667ea91c6431914e19087ea1fb83ea41b902603499190edc1062c8a0ca867a59200e42fb041a3bd068c126890957219d871a2d08a925399fb628e81a254f9e5e0f69b6d068e02e1d2a42e70340df890957219d871a3ac92822d08a9204189fa1c095d626e8a660bea37a86ca5861f7826e7ed95e628e8a520ad990e00e83b654f8dee57081a267982a63d4814a0518af21b78b2616395ae18f90d60374def79181b676d42fb19d8eb20a98b3a0be953e1cb90d2431910e47187e219f8c1230888e721689aa57942fb19d871a3ac82a63d48b3a80b874a5798c2219f91da47191d641290c646d863e16386d60be8aea0ca819e84795c223988ee37b659f12f855d1f7c9aa8a18c7609087de386659719d868a553659391ca591867ca9209fa19d8efc2b68ef654f859a42d94dc6761a2a5367ed654b0d38366564651339aa16d90bd5e616094e537bcc221608ded37ac7f637a64170b3a4157f4c9a295b4e933a49fd18b1cf4680262ab3468505894cb3e21aa32e8cc9dce2bca2be64348231f9893a20862430ae9fb588cc74a769615f070a469824c56a02d84217fae0ca00e472f0a9872e7fa5f732f18bc27d05ec3393a1c146fc7e60688d4246f51b32928a2a31da511433c9927b0506791a84f140fc10209047cb1f388cd09ac9627dc4127003a549035ca6688c400f8e3800e857920630d83560d9834e035832691b941204982821f24127857920a7d9911e4818c361ca8eae86094e61a5812655c82a644aa18e5648a92041a44e0b982ae09a95ae)) (q (ReplayFast.packedGroup 6 0x2838fa5886cec6195615b7c7a0d201a829584fcb5e2fe8ea63c858ab62a9e5e6de610f3cca13d7fdcd4e219a31a8d05f4b2a59ff5646c3066465dab3459f491d6ddaa2bb87597c2ca0e2405daf8438b85646c74676b414305099197b8cec67c25e4f030841d4f3dee23d5a1794d5d3ce0de9355683dc1e45740e70ad80e64584f973d487063e54d0b3428b850cadade0ca418f2ec8f1905fc17e0638039441c792441597779384b1655cebe3f247db2ee87d95efd7ae3fb97bd64fd0025ae57f785697f564cc12a32684b55c4cd1a2374f2b3ca842202f8a554c6d31a4c38ffa4c24de337890023fe9701378d7124029705374e0f61d84dc33708de23749d51064c19204d8331003cffa003592f8e3a3968e4592b64a993e0c48316655842e65d592b64b992a0c699f964bd92e0c69a2210b9a0d64bd93210b992d64fc3120c5993d06ac1aa40e908541cd072422a2170fa800a12e62133f78c61798ca92798803a039884d878e1e259d620f028a2d5882c2fe0cc61e30de94ed846c2b606e83317aac1062a48b1e1ee9eaa268a19e2138272798817a84661cb250a4514cbc37a0dc932d870c3720de93a55dac37a5da61b386c85ea1749c7d86cda561709a3d10dc4361169b41865c61676161732ed8f0e3a6616f009802e07c616336f8dce75c57f75fd8fea40397e95fdd7da3fb97f5856cfe2401900a5f84ea30058ea184de4d67a44ea30518ea17b3cff67b3447b797841a2fe84797b3ce4e7b3612f129849a847c0aa10950b753185725a344d71d383068519da629484d60d04bcb12a90b60f943c72f284fe0f14143050833583bc3da6de41430bc82ea028806a05060eb01ba0e72ef83cd836c3da59760a727289be0a560a37168eee71a607781d9c5a36e9c4d81dcdc636f9d4d188c62293c603300581f17fce2d28c79fdf0b183417f6ca8a7f7587f316987d7f4c1c67f55c1f4489f12707498f3b08eba2e19ed22635fcf35ba17d7eaca963c75fa31179e2d148c09a14883e97e6daae6b9844669f59f767d85da6bb54633039fb1514d4525185f973ad86417e0c8463825f7f1c1a2a57d2c70a9075e533ad8fee4705e4769d9d1617a9b1d78ac2520a15e2726f89c63a95db31c9a21d748c2b283d5c1f23f88fa283a131694ca4e0cc5a433ec9f9a240591b0ac833d624cf5e3ef5803006801216e8b7210850fb2e8889643e45fb6909a5217e99f55ffdff20bfa4215f5cebe866577f2819eed51edf2a8b1542f3fb90025f54f774008f753c2d0023c251f339f8a8647c527f250a29949ec36a70751ff297a26927dc30a27d487b297887946cc9aa46c51df3b3a16d476ca7293048ab22aa4d946fca628f451bb087a455450ca9291351130bf9479443c73a78948d32be88d143ec05643e50d73f9a219434c93a82850af0afa2e541ac39241a504b3128f15409ce2e3a9484b3158f211fecc4a1fe88493e6cc6e3c64f773fb977d3c2cfee5ff4ef71d28fc93aacbd23a94ea313f8bca13c4e8b3b08f2537bc9362374deb3128f2531acbc23a94c633cc8f75316c9ca27185b9055c4ca055467b19e9129314ca867d34beb3188f21263cc563c6481f2cf886a263881e3aa4bd72668de92f3c99a9244b3b3168b39193c73a0fca2da125864e128855e16c8bbe78a4b3b3108b852cdc9c28834b0b2da8b823a849f716ba459274c1ce26ec99223cc86a24a48ef34a8f99239ce56870487b2be89d1216c68a7e5482b1038561202cb3e7f348071f389f5079c08212541db07681e51fbc86a262a1bd1fac74a35f47df2e19dce7e04797267a2091cbc80246647238b6822d1b3cef6276469b30a87e609791111a3ca3a0ad9f7d186c802295460f30a868e3c145cf2bfa4bd0eddf5a7c9426b643a12e00e41b7308867d066c70a93a412704f8199037c10a7f440d32c989a20429f461ee8e6a2148c5284d8c69031e4323f0405f0d3805d027c6761a6945d017c0d202781260379d220d9805e57980c61a295f23ab872a7e391c64319f123ec951634d8d3a34f95c254f81ce12f82fa15995720f582a619040c70d983b6556405f0408a7a5798c1e031955a1a281b655c82a63ac871a7e391c647790c643c863e16395161c1839654f857a95c85ce18395ae09a805e575460f062824224d899246f95c1017cb223078f460178cc63e543971d287061b341b7556868a836953e1c8857a1d09c0d031cc1e4a08a7a2ce89fa860a58609b95d609789ba03195720a98eb219d91da09a87e21f995ae570899221aa3da8658925031cc1e4a08a7a85da0da289953e0e5857a46f95c2031860e06d95ae76f8b0a8958d3645091b6201460f95f80c50e5d28224d894e570a3da03142d791a822d08cc0862f340df03481260c980de19d868a74881028608366556a46e55c82323d487020e542333d19c2a186861e183a46e55c84a67d68ed6317a211037c0d2049809e29e8b3a0c99d22040836608c95f23ab872a1cb82d691b955a55c82a603795d67ea9fda) (ReplayFast.packedGroup 6 0x5b0ce865b052730de92712cdcb460c18b355b0ca8a5b05aef67ca40617185d26bb607f124a0e9811cec62d182ca91d603346a865d802c48e0bc4f0b8db8f0a5fa5fbf66a8ef26705f2b343a4997c0cc9a8d15edb0a5801280c5def0a09fbd653d94e65c843264e5dc73f4a24d6dad1d25bc438f0e38be630058ab3468e11479c4566d04fab125a22a1294f2f0aca4c1199c6665494a9f82e94f923ec3d693b4667199871e1c995027f494f9199c6665459ef2540853282e94fa79e8d3e48391260e093f2748819e072950e25488fe23e8a022aa8a9e794481f2548d3a63b46676da9522545951a93a9dee7c6925e19991d2544466747994fe199951e5498b263958afa49789a681194fa3ab8a7214c868a1c9a2c63bf825e471a05e7c495063ec8faa84c8d363cb950e0c1881d479d526199951e3ab9dee269925e0e093f227ea04654494fa2be925e14c97fe7ed8a26541a1327b6950d199ddee2698d124978b261998e7a8028f4a479a1a5199def253f9dc653195264978b4614c9502199a4ea2a5a04653e87320f698aa37498066db5def0aca4e9771cc723865b6b545950a6da95260e093f20ac8eb614ca0ba83d9d8a53e81ca1c485ce5435cbb1cc85cd6dadef25405b470cc8aea7d45a3748391267354bcb2f88bc95c8c43270645a339b85a15b6cd9e719449f022849d5b0c28227f56bb85685ae8865523548837a5b056b30a0a4311f4e1d21f48bba3c656ab04382f55a8c9423358f328848d3a88791e95a7d13a52456930aca449584cf32434ceb61cc90d1518e2fe89e506f1928aef790946114ccaee0de85312bbc5322bb8fee54945335b6969e2bb96c64a9969241b85325848fea5ad96ba5c8a19a868a19231c898e5a58cee19895161ba834e583830668d8b263e196aa5ac98de5a887aa72e5a372908a3632b8e095c8e1525a456db2bb96c65a4906e14c8fea81396ba31ca1515b5db6a69f85d66d151cf2c391cd5b4ce2e86556cf0ad82f15b2cec230f8f255a9cec23ae96a55acca525c8810e32c9dc55a9ce1a87c8e1519ec2a219e569b63f98f210b98e15a4caee5b6565b7c0856941bd65a2bb8fee41b56132bb85328cd879a5848fee40394425b456132bb85328cd879a5b194423fa96b9511c13275f54432c88a8639da0c54aac1067ed80e60b882ae8c24aef2bb9446402900e4aa96ca510a0ce58454430d994454aad4464aa94462bb94420de925e7ca54433af94462bb8f1a7ea8c720e0a4f14aad00a77b4aef5118aee5b396d65a68ebe7c596a64aa8f1a7eaa23e4f38c725108d6e35c94c61a496b25a4857294d569b2bb94465b58ebe5b39f165a992aa68d8f1288f93ce31ca07e35b8d72531969a5ac969215c868294dc94a7055a372bb94465b58ebe61a9a35881cd563305447511943e5459fee8004aef4008aed7cfca863c94aef2bb96595b7db621179b2d473ca622764aef3da96ce5b78a962bb90024a997d64739696531968e7a9969e2b783da199980b15c9b2d357cebe655a2063f04aef4008aee3da92a65b38d725b78ebe4f398692bbd0023da96ce3578d721d79f3e2bb8fc52b7cb426029e5e2b7a179946c55260264f342793f193ac3824fc615342795153f2c99e92da2e12bbcaee8544c0b106980a3028fc964fc41a6028ed28254c8b2dc8c893c0c2662c48f015b3d93e5b0900e5b3593f3ff993d77bc37a54756df4008ffa5af56d75b0900a5b556db5b790023f796c5596d43e511c36a545506f0e0944514cc5325b6900a5b145333f88fee5af409b14c809a77b81a640e906d23ad65a400965114ecbba85541ab04b853a23a81aa12e459b2a29f41091c24616664e73c58ec63ae85b9936cb7a3a964c304082f592fcd163e563d70aea3d592bcbae1ec8d8736183a1924d006017513744d91bd841e1022955a0f353a10563bda0e63b5f0b2aa9f0943fcebe43f642b3ada131893ce4a3aba24d168cf4a16861338c98d4e45791227c4a13290a64732c98d2a3e5645f2c889be7db8e768cd8f8a02188be877513744d912273564573afa145914c1c681ea10a6b7822d913c3062bc64433afa14990cce86314642f1d1833d907ca965ff575303d82ed55dd5760de9751905ce6239f9f358fbc1020bb63eb3fb87261735ff72bf893e7fd63d30ab9f21188cbd218863bf0c18f5e1d386d9885cbe6327853688544b3418907a77b8b5612c63976489d6a2069d398decfe23ab8fb18c7c94a3fb9d5929fc7263538fe23ab8a7d833c74e8334e074f38e058b9dd1a6f185366dd62d31d781ea3f38ae62bb893229383418b1c68a3ab8fe28a6ce568ab5fa72c38e4a7e9400f3da800d89ccec62a5a04e3c78bb6409626b043916109bc2ae09b9f21897c2b20cc625705281f14b6cb424b640af0ad80ad242ce5a5a1468f0ab868d0cbc32e2425f0f1cf9f0d17fe09e3c945fb2fb8ca28fa45f717e85fe17d623b341a23986fcd5a86f624326a8c6e92b98d9879ca96879623f37f93cd887d1227c4a042)))) (q (q (q (ReplayFast.packedGroup 6 0x4ade06a83e52b32bb865d4abc6ae19545231118521270c9c6270a2014a1cc06154842542cc4868ea4b3745e8d51091d0b2091404f0138b35059de160595157146a369148cbe2148422b08a84f9288cbee27189c22ec9155287c07682949873e09285185c9be272806a18582951ebca1e28846d31eb86d226143c30f086294a2c6f27bb52872f09e2549ec6925984f0b2d78b6236541ef25e89825d9403300a803207b45df177869e67c4917245897225a93b1245d3ae26097611b2ca4a3ee892117dcb3e28c89162bc45e33c28fee3f88fde5f945df17d85de17899fa17b9a5d179c2ba19645df17d85e217785e668146c71b286c549dcece799428b095828949cd27215d85865bf52734e5857a4f4526f49e932e50483864c952670c1a1ed498cd7a85f52574ae837a49847eb3d787e93a8c1323a843e301883e1493cb1a89e52473d6a205376c06292b429b0a6947930ecfea76c4baf376a1612bfcafe30e47b72eb87b5091c5da091524321da1bd48fcfd2848523b389a171461cf624614153054a52547ccb1e47c52278fe801d0a6c29a007521b85da58d1b3ca661b3460f29e860d216cffa2164ff33fca4813dccffa3dc506b3269069477c18a8aa48e729988e544bc10a44b51873b3a5111edc0621ed516b3b08bfa61a51672d78b723b08c4e453df3e3a94fa7019a1c53a5cf6247743e32eba2b20e8400b00280060f89d81368c51604ba3a12e9c44210f9699174c5d21769b1d201cb1e20144531148ba66ad84466c14ba710e842e70f44536e09b361179a81112c44a1148da211c846e63d445311298f26cb84766d8444b11284521108446644445311298fe1149c19112c43e113844a6414b832e98b827e6843e1139ab92e9cba65b784561199b392e9da7e69e84726a14b8310b843a5c84b7f2d8a4d92ddc93e4f240472e980452dadac66ab8ef26ae4b370c49e492ccd4ce0f6954d2c1d6365908e4a58f4af795da3664fa838252c4aa72d9a0a9296cffe1c9a10d286cd8e8b448f70a5803a0ad91d1007c01e0c9834e91b42a3017992d007c01e8f98aa628682b20078b460a88ee249c87a227093163ab8fe27bc96927ff92ce94092ba1c486762968a8a2a48b4a35393024b8920e89391264c39cd623d4aa77fb8a19007ca1a0078aa22d182a23b89aee0ac8a8a7bca50100dcb222cd401f2bd8aa22a982a23b892720078b7e2e0803600c8b762da802a2cc8e96874837a4a392763928b061428d4e3699d792c1ca2e2c14b4b35387263ec4b331e889c29098af62a8a1d249b82a23ab92728fa8a2e0de8b0791292612bdcaa20a88b463b8837a7bca5020aca1952a9c2a23b8931e2a8e14a2949f91286d2560de929d283c7267e940d73928ffa3ab80d64614a071bc9efd23fcd3a3fa8fb1173cb0e1bba2190a8c2a28f085ce23fa22e0dc99f523fe22e486836a48848f790992ed173d2724a282a223d8fa22df8b7600a9ef282e92ce4ae8da61098d4e4a0836a4928f2e17392a123dc8f6910928923dd3160a8d28a49982a2910a1d1173c66e0f69b650a8d28a2c1922649988fe49c8fee24f8afe2198a0e2a88eb692e8eb628385ce24f8afe2cc8d3a23d8a760a88b4a470915e2a9914e1f9a0ba28148f728385ce2bd8a6e1f9893e2bf8b322d291c245791662a9912223d8a1a067829e748833e1d192392bdcaf65a4924e85492412bdd23a4afa4024ac4aa31739ef282e92ad283c712173893e2bfa0ba8b29ffe48e819e29d8b4a457912270788f634e8a074a192b1173c93e2bf8d4e3e98f3228185ce84c87121cca2ca0679c1e63b915e4b7a3022a38a768119ffe48f4a0724f8afe2818a0e2d2916a81048ff49c8af67bca0ba4b2a4424ad92fa35387323ad8fee2a88fb24839212449916e2d28a0229d88fe491819e7484af749c89524b5a1524bc4aa32bd8aa22c08b364bd485704188554a4cebe6244fa72bf88668c6a21e3e9915e2818b49489c3860de92212c1d28a0e18b064a492ea48952932c1803200a9ff683a528785492bd49acb1e8fd4b072c192670d9a0c5494cebe85a4b0749c87a2270a426910a2c67bca0ba2c187a2270a426007803600c802a494837a4a1929249992621c78eb63cca132794926a29da3fe48d52532c18b7e2e08b762da928e4b492c24bf9252730a3fe4c8a42a4b962c73fb90024c8627b1bca2114a2d28a0de930988fc18a34a9f7d88bc03200a9ff7748969207c52f74c392f67fd9321035c65203561a30dc9355865c38248d5aef0e0a1a167de19648d526f0de926d5c4c9a6062971130eca5e30e5287252895249aa1524a159f36bb99f217285d667d60eb486836e4884b072c192822c68b1283a52df1e692de8cd92e52c1cb022c1622b8049f21886ce5a7bf61f319b85821e360c70de92552c1cb062bea0c5874c37a4a461a30de9235730c2b273061970df9221854c9aa88b60eb1e6930e8cd9301831c79a007803600c802a49da3364a352ff0db930d2cdcf522cd527349c92fd) (ReplayFast.packedGroup 6 0xbc82e20ab82968c4808214c870614043df7fb984215e83de33486ea4b44cd39158f5e0d39ea62a5961a4a7961e198a17a3af8b423c78f2673298a23978e727b98f861a99ed5181d25249997fe1814ccb0d39dc9181cebe7a992fe2d09e522a5834e5bea001018c2660184593836971d0f7ddf22a58ebe2c49fee0d392be58696164a58266018961e0ae874294ea0d285da37619740633968716198878e77d90e24398cd63348cca43190ba30d860618289da47389de164806280a83de44157ff2a59cc25ff56fb58796161bf96fa582866e0f698867979b51799c34e5855e531bc92bd499d26649b5e4b2a38f152decb7a36652670de9265696e46a8f349bb07289b9691c0120eb997b03b8fa9499caf63af8b422738f5e1d3a0ce7d5a0ba4998306762833a28e8919499c36a1d6945e513871651f857a1d3924a81e8186499831265e52670da874e0c1833a0729d8a28b875a517944e1c5a0ce52186f269192668085a47273828e515866269152673af9f561d386fe499a3be6969dd25b48bee3c850cf07290cd791cc06197491b2ca8919592d64a7725df31ba86f25d0564b40390025925dcb5908ffe58e4de73358de576cc702168a52e81991310c0c3020788039491df9e131924572ecc9a77c85955bad6ea0de97c15bad6ea0de97c55bac37a868900672e96f215e834e58d836e7489fee0728d9e5ba9c6572ec36e0d39cb975ec2b290b5cbb0de9cb9419c4be06886fe4195cbb5a4963571fc1021285c2307a9db50dbc36e0da9475707c876330572b5ca91315f4e48608f57a703aa5815bec3aa48656f763c8da55bad6fa5bd97a634f96e95bed6fa5f456f73538d3a5bd5c033ad9cb9419c3aa87d90656fcc19e49f4ea73c68eba3a95b7b072801d6cdcb468fca41d6cac3be8a05a836a080261075aef89c932901cc9a6346971201c8e19342c106903464f34f9c65079d1e62e0417b19381e6820415705e88720c381b20554cf333c8d096b9c0f61255ac38669fd61cfa0316a0ca965b2a19a6a05aab1c1835143ed07a43e51df34691de5c4818a1a8a569284cfb62848aaa24056bb1ce96b96a0c41e8ea80120a582ed477d71233991dd5aec2ba7b896b969ec5ae8565a5f268810695b5a532549c1d5cad72a13d5a2f071a22634cc17a34c578b2948a2e31c8f2156aca4e0cf436f0db837a5034d8756a837a5e246c77b288fd054c1521b14d671af86ba0548af102ec0ba28c8af217da2551edcd861ed4c5b2d185ba3168e3691344f313c94c51cbcd661cb407b01ea0e550ed5f23f795ed3eed43a3ee527b07298ee267927a681c23e019823950cc686198943167ec5e2171543b02d86861a094395c5d9fa4028fee5c559fb5c28fe25c0519b072899e24a919a516caea694527b072803a42ba43e8af4fbb02d927a51646df2b186dd3b7cfba344ce263b7413b04e9e9d322cd1271f9ada17b9cb12d9cb6632252fb14c91e65314d134be9af21759d15341cd06344a3367d8808682fa1dd0d1c34653958ef1e898ed14bc50a60d99f66e89b4214b9c3167dd9f66de85126ca59f7143851e6f251e767d910a60391e6709842e6db51e710c91e567ddaf26b1846e10f98ea6039a8963fd10a6bc9ac611b98e9442d10a6458456642510b11891091e7c79e1e8892200758f71f996210d6c36e0d6948d63cce122fb8e193d2cb223d28e6a3e441ab32781a963bc79e63b801d211cd760078845637d8de0234b0b345a2e9122cbd20f3848a2c2a2ba5ca8b2e49d865963bc99e249582f26a9f2d263ca965b29ed22639fa95d9c2de829a4095d8c02223d572300980120a5570f0749dc93e9c99a7cb41930198fa606445c786c85c6682536f0059a2d404c5ca60b45f3791901217b85f2682501369586026bc4ed33978e7231c9f81362ca967dd4bcb3628ed23bd48ef2fea3aa0aea0d24588c8d0ddc62281f8f190d8cb72404400b14b800a2f243533d48b2623b434b0d2936e0dd96090d2c3620d283524e143634cd8362539426b3d4870209a56df2c78a867d0569b5a6846211b9ab95a6dc1a1169ae50ddc3620dd948d236cb1e23640c73d780c5598e16e7b6563f1c79e51526cf5e1b8532b2bb86594bec5c21729b1d215d92e2158af50dfd32a0df92f9215ca4a28a885518ac28e0a2862951ed4d21a59579501d4820da95e94fac37a0e193394f2d3ca4fa9c021709ac14fac5ee1729aa94f2dc226ab85d66fc532f1a0932315c878d1d4c2ca1d481dd4c7ca3632b9f614bfca9681452fb4ca83820d59379499c74e49952f705181f14bcd5ae0e094054bbcc9e14d84b94bace5e38e484321096fe3ff9705489cb1e2024a6b2a18a55210d002403970d1fcc7f22108a5e29a94813d6cf563d69f368b745c76bc85c66b64933100865d00cc79e007922600c8d6e24c52e785d992d2eecbba2ed9f414b8c36652652df0f685726cc52d70de92d30d396194b3d49a0de96194b2c34e0de963d4b0c08283952bf0de834e59052bb0e19365)) (q (ReplayFast.packedGroup 6 0x748819e0728cfa1ba8d1e599974a4cb90e24489f1223f9f0a3eb4d1f1c98fea15e9e7a332a06933ecd3e5c785927f89e792c9c77a06687220f2837a7bc857a0ac975e0dca0f64f781ca3cb8d9e5ee967e6019ea11dec19a01887220f2877a0de8fea0ac96e21ba8b263ad871e198837283d93960728f2e5bba51681a88fd2c9ddba7ff477b0de9709018c37a0668a961c880620f283720d3826e1de8cfa64b96163fa985a2a5a0561d8961e79e920630d8d1e860825e2c94d1f58796161c9960a19b988e7979a392c9d29e39e8a960408b261be962a79f91bd33ec37209b8a960d3877a0ac9f222a5854601a8fea09b96ae7ffa0f61c4819e33e857a34f8d1e4ea923279e830248393c6449909649f85424ef83da2c99385347db7a9074cfb495a41e4e54b2716a8e7a2c9a18a3479d9233e9f623138f21066c19a2bd477739c8659066c19a1c883ca0da837a7bc948a5139456517939a1e88fea15e9e7a1baa069066c72201883ca0da837a522836a0de944e34f857a1c98fea49b89ce1c096ae5179e7a482920e7d990963d38776808819a50d83da44a85420a7819e83d4f4f3fa836a0de944e5179e7a48590f21c0872649b89ce87c9436066a02118acb263d3419b39e83aa066862a77999795fbc3725ff47231c897ee5a486055ffd3d24c1a41d181c37a18157fb05580395fbc72251fc36a0de947d5f8e0ba49b52d70de97e11c8c3720f287223fa900e5fb92d64f7a3b24c58a962738e830ac81c60cc9f1a0bf9fae0b9a3123a052d73fa900e4b557ef4b593de4c5a41e8ec52d70da94891ded3de4c5a422591472323587221ba96924b588d61c896922a581a20de834e64b87761de831a800929e1bd9971360c2b603682f11c8c8d627396ba23596921c8992e0f289ce0de834e586961e59182663ad871e1988d82582a1f243890e67c48c3623f8fb258c8d3607389d28a5962a46fd1be5884d834a7810286082f64db82b60ab803a8c4808208b9ae6073854e155963234e9cd11c8c8d65a4992e01885aa39e88d606887020f296924ba837a0d3929e58787225fb81ce2a5810296182f61be8a4e0ad8f2200e8f7a3609dbd1c8c71e3ad929e58c88fe48590f287c960a040a5860bd86fa1c8a2da0ad9e7e08f8d3226b52eb0dea3b116acf523ae85aa4ba57ef587960a160866e70248df1c2a3dd235d26e82e8af51efc3fe23788d61efa139595cec68f552f70eaa3e27fe862539cca563039e4d23cc1ea23c406359580622738a963b1a04e3628bb60aea222195865a1ce8e71018d6560f280624bd977f0dc837a4f6570f07a9d794bdca964be8b121bc83720de992e7ff96924f793aa48c96fa0ac8dd24e58a060689f220bc8e3e09e80a27ea8f1a0c092f673e9e8a4e386fe8b956fb4e985ce4ea5657018926d4e2e3b61e3532b0ac8a963b19b367c7a15a44e89ca09593294c4cf1e7968f25018c3ca0de834e4e280627bc82ba7c79fb60978b124be9642591962236286f22988e3e4bf503b7b2932d069d03a06946f705da46a7eb96cd193cfde1bc8b12396977e1bd40634e2834e0de92fa01892be5f797ee5d696927488f2e5c181ca601967a34f8d9e0f69b95018c0624c496927488f2e072a5160078d9e512864e55d85ce9079739512d6e6173a41e5b853131bc8a962c4961e58ea3ca281871e4858e3e43ca0120bca1f20409609018c6f22c4975e4c496465f893165a48f2e907970a94580625d1538b4e294077bc8af54e6c7261c794494e2c37a0da92fa517948a52185ce515a0221bf9c294bfe08627646db12f830607187469129d9e15786da15a82c66968c0677352fb8dc97fa4008fde5f852631c1a291491c3724f54e830ac9f1a0cc82fe7eb822d33fc70a8a843ff349a35900cce6e1c280320ff8d1688e8abe7c9924662443cb0f28cfe4b24e6f39ba43533fdfee33f4c5f2d78c5e84b4e67399857615f9655399d39a15c938933fc3ca2294a1b76785b9270c75e270a2b6007970d270c75e28681ea2704c578258cfe7e749c3294833d22ec74e0c186e1229c37a50143df698878a68843cb0f783ca498487b2c4887a2778266586485f22988ba2bc43cb2178f5e85e8d5635b8ebe2d089ce0059f1661a9faa0078a960ae898e2709aed005cf5e85e8ebe35b8d62355a4565f58b42852986a37d8c567ea801e26389c20f2801664b415300982ae7ec401700791de2ca815213f86a61f7888200581760f384f913fc4f687584fd0f2c3ca4be485f2a58ebe5b29faa3a08e663af9292852925235580322e1449f217849d4b4d7325c991365cb47a3515866251740331e88031499d43619b945d498cebe8528af5473c82e2bb4b7b2dc8b79441cd8e0079f3539ce00a23b4e5f7d7a179334c3724f44ccb19b866259743df0f792667fb992d0f7c37a0f792667fb86070d396390f7c37a494926618183dd17ecae20cc45033af9fa90f7c34e7fb83de33289ce3d7929e85e8a963af8f1e3c98e5e39c9ee649885fa3429dd2) (ReplayFast.packedGroup 6 0xde80624b280621bd973e0f297ea263872619397e61ba82661428b120d497f60dc88a61e288de7bc93d60ac8dd25d5927206797b2353887a1f9832205696be859a4725dc91365e447e73538eb6410904642391227c4913e1508fb60f68aaa878890228087e6275a49e5dc487b3538eb62ab8ab23ed92064838c364499096240854228087e60f689d65dca49e878435301886f65cf83ca5fa898e1c9864e5f986ea099850a2c4837222988de7bc93d60ac8dd25d592720678eb634797b25f68d4e2d29206483921630d912643c932e87896be1c18c261e989de2758e3e280835221e8901309e2865c497727359791263c37a01897024b280621d188df7ff88a51bdc37a1bd40ef49c801e03b46f701886f649146270ea88de189a52e09e8c4600e80e212946f701886f64b2485713184c22e1803a3b6a3850f0ce8e0f046f71bd806226397021c988561bc97e63d496be4c286e60f296ae5d58eb60da9482748927203b819e5ec97f65f68cfe8729791263c8561bc80625f996be64692c921ec8665e4485701892ca7bc837a215878a0f2806217888a64b282b20dc93d67c697564c281a21c096920c19d225c5a11a00ea586878980681b485701883724f592ca22986f65d5871e3ad969249c88565c08c265ec48570ac9f1a4c281a25a483065c0a11a00ea58649fa1e11bdc0620f2837a5fa40ef06883060ac9f1a846a46a6ca8039018c6f64088e1203b80620d389ce3b4842a2159a7a2a596ca0ae8ec6195865a1ce9a81215ced2426842a4af837a32d837a58686ea099929e2c4898e42d8e3e33b860a42f9146276887a29887a65888c6e2159f1533bccee0e6a0021c184c613d50b710a9262427509b273909a0de96ba42d4ed34ab8ed23b1a19a8df4ed34af837a64b960a864a19a2948a965b28c72273810212984a20bb808289f837a0a58d164a780263b484254abe37e42696560de90b75868cca193509b0de961a065864d1bdd02201880ee384834e1bd4e7b06fa2da91a83be8e646f739e8b121bd82ba3628e3e0de92be64b9f1e7ed96221bc8fde0978a624bf46f739e81a22a58b120de92be64b81964a7961e1bc8fde281a3ca38f92064859efa43ca212331909a582866e1e3857280096161bf86f68a9509b040978a0bd50230d383ca03b9021424c6a24ab50230de96453e3cec23ae9f29384c0ee2bd4def1bf92f5332c7261ca9615065c71e1ca961d03bc06203b8dee0dc819532dccca59986825c74a131c9871e5b9419739e8a1206548771c9871e4e441970ac8a965b296920658ec66b041975a48f520ac8a96273837a8709ffe83d82ea15193aa48c86ea598806a198898e21da0a62d88cee356a42689b8cc24ef81961a8999d284ce7a74892720078375164d71e5cc96e23e38eb63538592426909242590227d9920e28486410ddcf2e0ac8a9644e82ea151837646e82262638cee3848cb613e909d3e3d7325b88d4e164854139ee04a39e87028068f8e380879e7d24def7bc80ee0ac8a960f28b1242d83720de977e5a49ffe83d92324ea93964f786f23cc8fde1c4819e8f296fa48192160689f2230d9efa43c8546097827a49380a20c08cc68b593c637b93b2043938649fc66e4c84def29887e643489d668393be1e98ded15fc57e15d965142dc30603b80620f28f2e5a49ffe49ca11a105871200790b64b4837a49f92d64ad974259e97b65c1826635391365dd810689052b777c8f2e193944a59785724ad52d759f975e5c2866e0f698094b4c37a5e6927e5e5864e5cb50b703b9ffe1c48f2e0c1a11a5a4841649c80620f2837a49f91de77c870e42d92d24ad864e59e975a4b797054add65e5d0971e19b8fde4ad52d359f975e4b7970949fc01e90743df5d7967e0f6970903bc06203b836a0de927e51586ea09989ce0a3943e1c183dd49fddaa50f519b5b8973235392d13d3cfae8d08cd334d919a51c40ef03b836a0de88ef7bc945d0a2c7263538b4a7c2a34103bc0ee0f2836a0de948a52185ce51540ef01883ca2c489ce7c397e20da926e0de944e522945e52187261bc8a063f7a3ca38f921643c828a1e380ee499428b0de926e0da857250d80ef80886fe31c83aa8f884a618b80ee0a2477b1bc95211c8c4be1bf83be13d46db1bf86d9066dfd602e8a55018c37a06683ca1c880621de86064c189ce23b8b2633448ef55d91be0ac88ee5ce92d63d3837283d93d23cb81ca59c980636797be0f68d4e6cf52730729d2146fd2723cba5153d3c6623ad82b21ba87260dca0f64f48f2e072a5165eb878e309deca2d248ef5fb86051dec06251f419b01887220de96fd018c7220f2819a018877a3d392ea0de8a96273834e64b961a1ba8d1e5878ec60aea15a7c7a1767ed89ca095960a588865a1a08c2623b989a39c4d1f1c98fea15e8d1d3d3c77a1c8837a7994b270ac8b462a5a4224ca82fe898477b018819a1de8b260de9ef21c98fea15e8cfa0dca1c24ea86ea347de7a198a06933ecd3e1c98fea15e8f2e))) (q (q (ReplayFast.packedGroup 6 0xf7a4563c5960a5858d8a60d8572587869e81b40170de83720da80165a4837a0dc83c64e592320dd84ca1f0977d132def24ea82b283d84ce4e986ea48c8b462a58f32074833a38f938631c82f65aa9f223c880f602893b209c8ec23ae830221193c643493bd0f1d6922a589be2d18f2e0ac9f1a2639e5e8c584ce0c19272846801e00e9d227ff82b28c58272832a0e208786c21a783c664a84f10ddc37a0dc837691093dd0ddd69213389be0ac8b462a58f2e7c6898e79783750f7c49e43f43770aca3167c6837a0c19fee7ffa11a5c293165d1967e0f7803a15c86ea09c8a0683840172a593024d58aaa9078f2e5d3973659b86ea3a096f200597ce0ce97ca4c0a41e0dd9d210cec7163f783390f4c0c20de836a018947649288d60f4836a0de8af623b837a0da8af651384ca5228b1a1bc8fde3cc872649b8f4e4819efa7af8e3e4938cc648590f22a1924a18c8eb616a860631c8e0e34da022184946e19394722198a025198c1a44b819e1f89a41193c1ca83d9a0642b46130c18a8626f8b4647c8b1e7d19f4e5b7818a193931e021823a840a0b1181c6924c8943516ac9a626a899e51b94664349471132ca864928611127cebe2128e627c992910f4d44252140c301880c10ced03a8f240c30d3837a0dc836a0ce85aa1b1837a0d38a9664b83d285d960a18182ba7ed84ce586929e1ba80c25918fea1279616332932e4389f1229692be1b7a001127cec61ce865e10393110f4c37a0d384ce1b1961a1ba992e181961e0f496460658fea3ad8d1e585849e582a1f24389f128f28fb223f92be34d963239d9f6e8cd8b22073a296274827e87791321c1a001127c34e1b1837a58783d259184ce58686061ba8d1e585929e64ba4c286081020ab82b609fa2da0b5a0010f4c6c6181837a0d383d258285821338b42586961e19889be2a5849e5859e5e816449f0f4837a0d386c61fe96423af8b424a7992e18189be2a58ef61d28bca3ca849e1328a56800a59e8b6891e041a0c9132c2ae0ada2da00e84ca157449f36396324a7a41634d8a9609f849e27f962a1e987c663d88990f4c6c60de834e64b84ce1fe964a586961e19886060f4961615e9c251b1def21e884ce0de8ab213382b29308cb67c6a3162d189be2a5830682e9ffe49c9d2284691be7978a1206785921ba8bba33e86c63ad9db92eecfa2367801e5bf887a5eb803a3538272916869e6dc46c728492723fa8cfa1e386c65bb4ab30de83724ea93d24e986ea34796924e547a30ac837a0dc9fee4c5a1b64f745ab5f096364c093562aaa41e5d397361ba9fee5f38d1e82e96f10cec37a0da8af651d9ef251f837a0da945e0ce948a1d785aa515475f2bd837a0da86ea34797e251345ab51f837a0da833a5228fea2bd8b464928e860c197e216a944e5219eb215e8a5a34f8f1a3b08eba4838c1233b91b6379946d0cec36a0de945e2a1924a49b8af651f833a513857a1c5875e1e8874e703475f3af9eb10cec1c61d7833a2b1a451281c69e6cc48476438ced13fc70612f84fd1b7ca862c88e763b18f222eea3361e69f6e46187066aa91327ce8c4a76346133afa099133ca963a182825ac96c20b8a09e33f44a31ce82ba19585ae8c5a2da28143f72a189be0408c7212984a22128f220fd83fa39888462ac9dce2e184ce18483ae7ca9866383a32233089aa21f815200e46131c386121b794612acc01e267879d281c65e195840e16c8a05212ca8639f8849281c846596493b24ea1151a4c692499480709f88051d9d90e00e84c252643d33af8ef6363801e2f2874a2d08a8626f81029059e7e73b81520f48c5227f89ae8558a0615582350f4c10200789be09fa2da1d98aee12583d215747670ad822e1d9a46a1c340c32a189be4b682ba3af8b421d0a53a195865e79185b20308bea39c8102820827e6438ab227a91e12acca863af865e26f8b422fa8e7273b8d7a2ac4beb3af8b422a189be363a4164418bea2bb4a0779f9e1212549df4418ef5249c9de50b8fde5f247531d181ea56a8925074cb1a281419b0c18b4606640fb5c3801e2a18ec60ac873e19585ae19789be2d18a567f583065c387520748aee03e9eb9384d00e40093e1341cd6e85e4cff1f58f21066cec60664cef26f91f22c79dce76b41d309c827e0744c2769386e12accec62a189be7a092b116ac0361c085a92abe3da49e45ab3a1830626f8b463d485aa2c8a33622f91312aad3022c99475280cd4e68da34121cc9be7dc9e311f0df6e39d8b2226f8b460c18f5221c8f923e287063298d061f045ab2d18b220c189be7dba3360218e762a185aa862a1de3299f727d8904a2e149df50b97cd263e3f247448df09ca45921ed5765bf83da59c469319c869259948732d183063d4a45d0cfcb1e07181561d198ee0cf9d9e0b1803a6b79a2d1feca8639da0391f9c9a21fe47cf29586f70308495193c18a06b88721309dc1127c7ce90596dd0e3c38e41743cb007a2d90d4c10244ba28631d849d0c8e20a49e4063) (ReplayFast.packedGroup 6 0x48b922a0688a1216f8eae3f882b215f93860f6a0f6067980681b86f20c783164f689fa4d58a668ab8e42394835230e832e4f443530f68eae482920e4479f66425867e0928542305901a3518b590cbd38e4f68d1636a922e48c922a3ab8fe20aca37a2d28d4635293c645f8302468827a3369a15074def20dc80623ab8fe20ac860607492565b893962119f1a6da41d301886060c183723ab8fe20ac836e07492a65a5938e2119f1a040a11a23e96b5074c36e0dc81d201886060c18eae3f882b2005859215e83522119d8a83d819e0cb9f1a0409272846801e23e97a25ba8d4e2d289d24838d86449863e21989025da87e22a4912d0cbc19e1c18f520c18fa20ac8b464f4935634589be2a28b222bc80ba44c88622958e6a8c3880638389360cb93c6353a1262d243530c182b24e992c65ce9f1a040927284689d25cc88fa5cb863e0d49725164c37207483060db80621818fe23e882b21d786ea0c593a64b19f1a0409272846973223e8d4e5cd96da274919a0d4ca920d4436f0dc81d201886063ab8fe20ac909e1c1a0f606785920db85723a8965e4a891d2211966d164c1d21c180621818a121fc86ea4e9927216441d301886265b996e25c18e4e074462777c80621818a120c18eae3f882b2189a0f6067828a47a870a4f697424c39f1a040a11a21188fa5f2470b0ac80622c68f320358f725cd93a64b19f1a040a11a23e428b3f891227c4828a83f97b649c93d9189c6062848eae3f882b27369cca1a89bc283d98066db850e14d9389131c70a06883aa89d84c213186261b09ffd24ec5e21c39cc916ac5aa5a4809d23ee3167fa47f394f9c0916ac09e0dc837a0ac9fee83d9ef25b193164f781ba06b85aa06886fe91a803a09ea5860ef967e601992916ac37a7fb83724f782b283d80627bc975e19d81ba4c596c6005974616a86ea178878a1d7c70670246db1c0a47291a83be637464f4018ffa5f746071a286765c745ab018975e19da24a0ac9f1a5d188465f38a8a8c59fca7ba457f15f836e4e5450743a911e4399efa43890c63938f727b08f6e3be8f3a3cd8a7a80a8b8e2f891510dbc57615c9385027e0220de809d0a7cd3a694409f0a7806249b809e9249429027def249b893a0a78062027945e1d794564928daa3ab8fe23e886da5138c3a15e8d3e482911e7e394665b6899a193429f018893a3f880160de926e2bd947e7bc924a82e83064e6809e51385aa3d487063458606482911e7d9836e3a487f287e8e3e0a783aa89d8506060a07a1b0a3e10a7d44e51794360f6857244a9b2e0a798060cc436f51780620278eae3f894561ba8846702836e15c8b2250d913238f8efe3be8a7a80a8c1223e9465181ceae3f8a37a2d28cd116ae0ba5139ef2517893a4e6924a0188eae3f88fa25218b1a1bc8f3283f928a16a92064858e4e1939efa43c945651ca21218186fe3538cc60ea9d1a63c84f61318da520bc82e31f43f70fd9cd5274c18a966493b0de8af62a8948923fe57a08f48ef79d84b922ec6964c848a71a5857281aa0fd227e5322bb485719d8855226c7127ff4857324a521212cc3637b48472c482668a6482315e8c3a1c9a0691b7cb161b748072ff8edd035c0d601847fb2999dc51f1cf5e22e413b13781391e9cb9a7e847a32a28805005cee2005479f3588d5635b801e2e1479b2dca13d1cbc42a89046df3f796a11b5c79a4aa468f1e78e0514aca461a3432f2cf832d026c12e02643f714a83f51b1ceda2928ece84a46930ac9ded18fcd4e68d8b49169c5a6838461b3d7874a5269e9a1b543d30fc910e6b7a2fe12543c709c89f5018c37a0dc80164f580164b283d201880160f197c5184cd5a1319c1d13ccb3e3b68619132c996490a00e2e144a3842a2fe13e43f721989390f0c70216783c226785a2215a4b68eea2e21cb8ac63569db1030c2822a280c10f4c01622943c74c283770aca1b50aacf5a35f40c38fb83aa040a589005c0c20d3837a01883d200596360de834e133961a1ba8376591929e64b8a9651096423cc8fde0aa961633283c658782ba7c7a1768c58272582932e4389f123eba34234d8fca58c43c71ba8a96074833a38f960a31c81021be8f210aac37a0d3929e510964264b82aa5878ec621284a10aac37a0d384ce58686ea0dd96461c7866218c992e0dc8f6a2c6a3ca0749206482920e4379efa4459f66449924e33183c680084be0aa8d7690681ce159980e8c842ab4a784ce38f83f63ad8a9658c82aa09c830a832825a27f8c52032810616387a658a962218f8a0a20842ab58c929e1338e3e0fda31612f863258689be2a5a2da80d962213283d618d9f9616385d60aa86129418aee13c80da7a146132ad8ad22b59f421b887a633991de94684fa605982258a984605681aa22744f313396324a7a3168b6a03658884ca26f8a965d8a505132c4be15785664778d3673596290fdca9629482ae0ada46a9588ce627f83df09f884a0f343c70fd8a5293043774a78a963af97d6494849e)) (ReplayFast.packedGroup 3 0xa2e58600e40ef748819e28483720188fe203b909e531828a1de90e222e40ef0c79d226019272007830684682b27c681d206880ee0c689fa00e9fae09ea05e1b6431b1bc9272007830684680623f8975a59ea46a0f6831a65840ef07486fe0c79d2260180623ab8fe2208832e03b887a6dd432f0188fe20749d220678a120dc828a43888ba1a4967a035966d0c7c1d206883720ac80624e392324ea86760c7a0f6961a26a77b83024ec91da4d593c60358a7e4f68c1e13193d10c7c0620dc93aa19d81d24e386fe))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,970257724052774866469),(3,32829983),(5,127517),(7,105667),(12,4602589851789384350),(13,34013021855),(17,20080727443977),(19,18423401945610),(23,19495186975),(24,61469),(28,8494029762536073),(30,16035841395341),(34,28507736741),(38,1838984329988415503),(39,39860760),(43,4439367835569164935),(45,12392094298681),(46,2309849959943228694671),(48,1967863244730594046609),(49,17555872908478),(52,4565151208675299985),(53,8744173072413),(55,14114515931793),(57,52769415),(59,440872242503927841672945181),(62,8775570506464921),(63,7508591935836805),(70,8775843361131652),(71,13766483845257),(72,16593130197649),(73,2309849960703174187652),(78,14044185307789),(79,8811378329066123),(80,7613181492802198),(84,1163827537165161588667027),(85,27560583819),(88,923708835992394799626),(89,10525352085689348),(94,523173784206756585117655688),(95,7226151114709638),(99,33484298981),(100,6062658566560393),(101,12528184508479),(102,605640812101908632308624528),(104,47526547),(105,7297451941192012806),(106,3911037355040262),(109,6777925769438981673),(116,3248724759415668765),(118,7296520127323780),(119,1792763079078849356932),(121,12529267965993),(123,4330647011117537297),(138,4258763493333869193),(140,32935873173),(145,53315134997),(146,750980142718555265453542434),(150,12252775786643),(154,2337014616127546395780),(155,33467740819),(162,3501173316352808070),(163,28501422229),(166,17557489050317),(167,7444458926609047054),(168,21240017439),(170,17554119163055),(180,12528190827145),(181,3500890259753341062),(184,40183944),(189,33460399240),(190,16379843271310),(192,3735817206215810692),(199,861078436299172772601373),(200,4348764152375090314),(202,3970782161138690185),(204,21381065870),(205,25543128214),(206,2292230787779812905),(207,4349084529965481617),(208,13078081645710),(209,11557767495193),(210,22590070824),(214,11566103941145),(216,17487425035950),(221,14663328543377),(223,41496720),(227,5282237423811593255),(229,17557470404269),(232,39209685029),(233,20079522630148),(237,4602273200239379634),(238,8917408179119273),(240,21650048417493325845803930639511090438788),(241,28636426899),(242,7260026192600708),(244,1163735195251746262569610),(247,1178142552732312070861461),(248,5232362016805),(249,10351222040580135),(250,10351220965264902),(251,10351428197436934),(253,11757019470258735),(255,8530935485400237),(258,8668436842228871),(269,11424623774217),(274,31182098473),(276,8177090298945577),(286,1021971353181759667769385),(290,1173410818727240891962500),(295,8989158978988738),(296,4259153482138080389),(298,40008963594),(299,40024693803),(300,26737658318351),(301,40024692234),(302,20492643227146),(306,2337881105031348720322),(307,33476143769),(309,34270697119),(316,8142461599575702),(319,4566279236062370472),(320,34290919577),(321,53376891083962521490333772071635800098),(328,20217631886863),(330,4511353541383494276),(331,4204052413212065839),(332,88193),(334,16039071025805),(335,1182883750150548782136),(337,29032788616),(338,3947871805906959),(341,32125832847),(357,40025480235),(358,16797136160921),(360,34020880053),(361,24335165587),(362,21373663768),(369,12254117429301),(371,8744173071925),(372,8596273977648661),(375,16793230977077),(376,34157490305),(377,16929599868057),(380,16789602893877),(381,8811239142405263),(382,28361698446),(383,17142344921748),(385,12531135725625),(387,6777925770106137129),(388,8812686153195181),(389,16864638741129),(390,8989356396732058),(392,32927468181),(394,4566244470731938498),(397,10911423485731878),(398,8600951750422569),(402,34291142295),(403,17349554270816),(404,195449),(409,8948671639255068),(414,10915890115400217),(419,8989158441343184),(420,28635905689),(422,1376465171890818028073),(433,4458051561527805111),(434,8989016565060799),(435,1182775522678407211540),(436,529828845200978394488836),(437,13839095898762),(439,4477020377225788),(445,13697901727879),(446,64828040),(456,16242135882373),(459,2300968191668238225449),(468,14321487273631),(469,34291150511),(470,66940575),(473,2355461359994829081732),(477,1163753641889510270259350),(481,25266780208),(485,8988604112669841),(486,2328784009775044192423),(487,17556010557156),(488,28642194053),(489,20080192932365),(491,17209454072986),(492,11406619797654020),(493,5782654701605),(495,1144938034923066742102668),(496,17419503764639),(497,34272269471),(498,3970676264559777925),(499,1163753641888546312228999),(500,17139657445573),(501,31326309001),(502,16040144767620),(503,2162420405603339437210),(505,4493727689787934865),(506,34285388975),(507,31998188233),(510,4477021452532792),(511,8670639898832007),(514,8811239547181722),(515,15833181032070),(519,2310319202811289102),(520,2310319548549591087),(521,1876493624525727752),(522,8389780305698474),(523,600791126498393804704948886),(525,14389802781321),(526,16383207117454),(527,8213310707406985),(528,17349566071342),(529,2310108438557911581),(530,3849413020228065996885),(532,15970888681608),(533,1182775450379872136752),(534,13237930111316021),(535,4511425017169654925),(540,1192254240210520422848666),(541,6415532269796880),(544,16108059989642),(550,41759295),(551,305071034699898287030714838164),(553,1182883855698020556329),(554,17349582624453),(559,4511953607518947994),(561,6489413230045192744),(564,852691562028743891630729748),(565,89752),(566,8318176627595403),(567,14661179749011),(569,13238136261078581),(570,8878441537756200),(571,20149045843466),(572,8388202045202079),(573,1792582160349298758788),(574,1968078430697255669894),(575,3753832567200621198),(578,2328763243354328951336),(581,7191375158485576),(582,1192346509959135426065551),(583,32130567823),(584,16383207118022),(585,17488625599060),(586,16383207117966),(587,16383207115918),(588,8671255282406038),(590,4584540749809350712),(609,16868136811188),(611,2300626340513438048906),(622,16383072353937),(624,34271477380),(628,16588953952904),(629,11969020535539732),(630,11970670340647444),(631,17556547684527),(636,8388202044153503),(637,24602028179),(638,34013014681),(639,16796599290004),(643,4477021452531759),(645,29976250409),(646,4366182001142480526),(647,28367202957),(648,32140284627),(662,26267918590511),(666,4494255868762229910),(678,4548368741389363256),(679,11841128651804),(680,130719),(681,17075108172456),(683,4348802641728185489),(688,17553176223405),(695,4602447396448325799),(701,81048),(703,4511584128113225),(705,4548368738433679390),(706,8918232811264676),(713,4493057671925936785),(715,13356179985540),(716,3284965267565465116),(717,7336301135749762094),(718,8531210907521730),(722,13449243307580975),(723,12674635349135400),(729,17075106320552),(730,15964962054180),(733,2217325329197302061584),(734,16731107859630),(735,17350253193396),(736,31182112809),(740,6489730302651714600),(743,3363148210608413108749),(745,5851894027407911),(747,16386940523057),(754,66965167),(755,27835835019),(757,17551302418065),(765,8213862748890262),(768,7335878509758284834),(770,8985096056557735),(771,8142874722520726),(777,2310263234410362516626),(781,213845),(788,17143954774676),(789,4602589653161313453),(790,3970287446398942866),(791,8495194906907300),(792,6849983777409644604),(794,8883330581113012),(802,16791486136373),(803,17074703667368),(809,8354875116201114),(811,8425243860378778),(812,32936921749),(814,1755833668720741135503),(818,11978428694591),(819,3396510735979475933744),(825,26488164517),(828,8531211309390530),(833,17557086397135),(834,4331669437093847689),(836,8953906156915894),(839,4476188623661615),(844,7226147490568838),(855,8989157364958398),(857,4006951489757084331),(864,29031211655),(866,33484271257),(871,17487022103726),(872,20493046666767),(880,8390126304813617),(884,8949980403936398),(886,5782117830693),(888,17350639813166),(890,17144227934409),(900,8882973802021392),(910,17212950832818),(919,8989158036588738),(921,8737704053370929),(923,34291967669),(924,2272956331814239162006),(926,1792727262490123641487),(930,33481150168),(933,64087735),(935,17350658468020),(937,4548406337948723380),(938,8883330574543013),(957,34290130095),(958,13238136269230136),(960,2183901133802596893),(962,17487022115502),(966,65399016),(970,2273100658525699920039),(971,17133874262673),(978,34020895420),(987,13378874294458428),(988,13378667734677557),(989,8954174696112712),(990,8777570231616681),(995,8777914769573037),(997,34019063981),(998,33484301001),(999,157477),(1001,7297210818572945),(1002,6415535634976902),(1003,13449243308645438),(1006,17066633539641),(1007,34291182830),(1008,34291182782),(1009,34291178686),(1011,17557085609150),(1020,13378667598354997),(1028,3807312189445138980),(1029,203559),(1031,208749),(1033,8883328695494835),(1036,207629),(1039,14316374139532),(1044,201509),(1045,203557),(1048,199463),(1049,3501173731360060049),(1050,7711229236749),(1051,1206513735508808806535335),(1052,7317582353863036967),(1053,217897),(1054,199467),(1055,2021521471400058890),(1060,16930406487702),(1061,217903),(1068,15828877396617),(1070,213813),(1072,2182737021973579805),(1073,211767),(1074,17557486927023),(1075,14252498304657),(1077,1173570164832963957310),(1078,4331669437108539529),(1084,222017),(1085,40008963597),(1086,5390144999655741962),(1087,4602449328523543730),(1088,203589),(1090,18287186469),(1092,41756302),(1094,7614145858209928),(1095,215929),(1096,211791),(1098,5588935808879710742),(1100,17418838718652),(1102,27019522705),(1104,27017947271),(1105,219989),(1106,8989429549595823),(1107,2328784010740611795124),(1109,20493315102218),(1110,208745),(1112,27017948296),(1113,8883605860083881),(1114,33480855193),(1115,220001),(1116,22279762250253),(1117,3589949276530274239522),(1118,208751),(1119,7155734524663464994),(1120,8670227179323015),(1121,34020895415),(1122,3948149370017293),(1125,203625),(1130,15828877659791),(1131,31170290217),(1132,17006110003857),(1133,217969),(1134,13766481484425),(1136,605636479971047367548990),(1139,1163855207281272557227670),(1140,7507623408116362),(1143,4348695986688053393),(1144,1178133293932505732580506),(1145,16036108763177),(1147,605636534121101682309176),(1151,23380216818196),(1152,4439367835577029255),(1158,7611804286005905),(1161,8810758510844570),(1166,17350524261044),(1167,26267918594670),(1172,66974383),(1173,51207214),(1174,1552287851583564167184),(1176,34021171885),(1178,17139791923348),(1179,77968),(1180,27824829073),(1181,8706651596096695),(1185,16449638321798),(1186,2292234781706976285),(1188,66974446),(1198,17336668045852),(1200,16035841395349),(1203,24200636446),(1208,12390737668124),(1209,14868013202585),(1211,20493313527306),(1212,27420301340),(1214,34157486209),(1215,605636533943530016765972),(1220,4494257107996086440),(1222,33887979137),(1223,2301077618371505259674),(1227,5769115391336144425),(1237,28491950096),(1243,28501420683),(1248,33327489144),(1261,2217217242806245169680),(1266,16791486097968),(1267,8989158441341634),(1274,45162593),(1281,93848),(1289,5921852599843869),(1292,6415121008323112),(1294,17488603824156),(1297,14038809517709),(1300,17066905120825),(1302,27298446990),(1306,4474620094707699769),(1310,8738253786344476),(1329,45174824),(1336,8458840401011228),(1352,66148476),(1373,32260022326),(1386,26759216782),(1412,2292232096407907887),(1423,2292127782259433527),(1427,26268053337143),(1444,45956761),(1446,15964957594121),(1447,7083899113192476),(1449,4494292637446152386),(1450,17138171851414),(1458,33483509464),(1459,29031207047),(1460,32931145365),(1461,4401787484004968998),(1462,4584115650309446704),(1469,2347086392716085533870),(1475,27829026457),(1476,16588959996561),(1480,28501420679),(1482,1197050375584364129770154),(1492,7611458537465989),(1497,2272955696431133692548),(1513,24333591173),(1514,17479206497820),(1524,27955369608),(1525,17556950045337),(1528,45956760),(1533,34156437633),(1534,3699789508171336836),(1536,6415949295079045),(1537,12530342776463),(1539,31320526473),(1540,17478134856238),(1543,29974153257),(1547,8493479469593233),(1549,16036111405223),(1557,16378768200327),(1561,8495683069632170),(1562,33484820633),(1567,14524284469298),(1570,23126882329),(1572,66972910),(1578,16593392343725),(1590,15965241806889),(1599,22047424553),(1600,27952979976),(1603,26078940292),(1610,3392558815444488733),(1611,81040),(1612,40025478669),(1615,8989425383592103),(1619,5851894564016652),(1621,34290916542),(1629,3736558609911311),(1660,16791486146613),(1661,6696735321645615),(1662,4584540749538863157),(1664,7330603511881781),(1681,6415536173163141),(1683,16860746704530),(1687,14114515923601),(1691,7329639286480949),(1714,6696317887212083),(1717,4400729326602701332),(1725,3948284123828237),(1745,7296999017226894),(1749,16248989606456),(1788,11761422350195247),(1792,2310318100881632815),(1800,14252499099295),(1802,96384),(1822,4566385071184509096),(1823,15965644993169),(1837,12599598592648),(1838,3948153538632747),(1841,17350658477748),(1864,41759374),(1872,4295746327935242320),(1873,2310320030669381694),(1887,14038809516682),(1888,20079519484420),(1889,16654588274325),(1890,49888918),(1891,8918308121838765),(1892,8918308121844418),(1893,8742592823282888),(1894,15763783373478),(1896,12815647716460587),(1897,66968766),(1901,27836912270),(1907,33749059778),(1909,8953286329195687),(1910,4511425704485265035),(1911,2328765536670261266580),(1912,4511425704489727115),(1914,8742248285573317),(1915,28635902614),(1918,166669),(1919,187149),(1920,586580704477758832776196),(1921,29175148198),(1922,17143954770068),(1923,28506688165),(1924,27432946341),(1925,153357),(1926,17143959761079),(1927,8883537139820723),(1928,16589229743775),(1929,17350251357876),(1930,12390349482628),(1931,20079519484429),(1933,13081309175465),(1934,13012184418957),(1935,8460704588861608),(1936,4439367835572841607),(1938,17144231350473),(1941,16862759955090),(1943,4006810749039628455),(1944,1922089187255280800900),(1946,12389946041485),(1947,12393570708109),(1948,45169692),(1949,153381),(1954,16036111404687),(1955,8742592823282856),(1956,8742248823245992),(1957,8883537131694229),(1961,130743),(1962,14664815948433),(1963,33484826837),(1965,4511883240118236299),(1969,34273585817),(1971,2256065244646371381),(1972,8918790232984770),(1975,29039080084),(1977,34291176167),(1979,2292234781706976316),(1980,93855),(1981,33461973652),(1982,213885),(1983,4477020783278135),(1984,10492439893397005),(1985,13449243309403679),(1987,33468279455),(1988,211839),(1989,33484825289),(1990,21380014731),(1991,33468265108),(1992,33460399252),(1994,8531211309384877),(1996,13081981577898),(1998,15695473642133),(1999,33484820693),(2000,16797136956100),(2001,32805067465),(2003,16796599294612),(2004,14252096437905),(2005,34290130079),(2006,34289608370),(2007,17557215627458),(2008,17144362944706),(2009,215863),(2010,6903987312525075478),(2014,22725857385),(2015,17417748961932),(2017,14252499091089),(2018,12393710260369481),(2019,6777925770116633144),(2020,66928278),(2021,5588936221332884502),(2023,17556679805122),(2025,4477021452532796),(2026,33484826777),(2027,6836301899043977),(2029,27017948305),(2030,8455809218666012),(2031,4403685648710821900),(2032,28636441241),(2033,4564481191087780497),(2035,17557489050319),(2036,24607800977),(2037,48053902),(2038,16797136153241),(2039,13078081641607),(2041,17143962128088),(2043,66928281),(2044,2356470166586377715354),(2047,49888921),(2049,34291184318),(2053,2959155240359973412),(2055,16593398633105),(2057,7048439730082438),(2059,34291966639),(2062,34290919640),(2063,4494256488447059094),(2067,33481125529),(2072,25543128217),(2074,13484418940301360),(2076,2292234984097868317),(2077,15970869502575),(2079,31320001161),(2082,33065624735),(2083,2273154701721233337481),(2084,2199312553989791895719),(2087,64828052),(2088,8600946919895600),(2089,28367202948),(2091,3898336713567707784),(2093,45956750),(2094,45956753),(2096,14592728181383),(2098,28628559496),(2101,14039616135309),(2103,27295735630340),(2104,23932512403),(2105,16035841395332),(2107,3428585126997286441),(2108,250533816963882097383252236420),(2109,41757838),(2110,13449243309407287),(2112,13352958760068),(2113,1163753641890543205946500),(2116,290681581417453893118873634),(2118,10947106513543),(2119,15829952974473),(2123,8178604277584548),(2124,1182883607762180018735),(2125,4548370673212692648),(2128,1196884210842746260915354),(2129,66972862),(2130,66972831),(2131,34273584287),(2134,8775501788295826),(2135,3735818167751351949),(2137,16588411839116),(2138,66972847),(2141,14868013200017),(2142,34291184366),(2144,22722979985),(2145,14311932334661),(2147,13238136257932841),(2148,33484300969),(2150,17144230531737),(2151,15146926027397),(2153,17418435009169),(2154,17213353486002),(2155,27017947281),(2158,29039080072),(2162,1182883608859946286094),(2163,8883743705385140),(2165,16860475116173),(2166,4548371017212727476),(2168,33330098216),(2169,17144220045977),(2170,9471478259026436),(2172,5769118896299732521),(2175,8988951878158530),(2179,7259957204163209),(2180,13378805572876348),(2181,10505161318092839),(2186,33484255892),(2188,66968751),(2189,14327750679119948),(2191,17413588212369),(2193,196407),(2196,583743134049082723105579652),(2198,14175569224269),(2199,21381067406),(2200,14246312750225),(2201,20075359522853),(2202,27022144150),(2204,4548403926177769113),(2210,4402843839820242997),(2211,2356508169702435035326),(2215,14038137640073),(2219,1182775522676794748948),(2221,49888915),(2222,17075375286452),(2223,14321487258247),(2224,8318657934729868),(2226,49888910),(2227,16588946611340),(2230,6837813727534724),(2235,4403268670215762066),(2236,4403268670215775896),(2237,8883537143519924),(2238,8883537142180019),(2241,17555470255294),(2244,14592727393421),(2247,4294753936814153289),(2249,12393708111568457),(2250,17144229513944),(2251,16592185695949),(2252,16592452820682),(2253,34022468292),(2254,13766483585673),(2255,8882986581084364),(2257,10492233734966797),(2258,2021521471400058893),(2259,18281157157),(2260,40008963599),(2261,11565283687960),(2263,16866927020693),(2264,32140284639),(2270,26267917540414),(2272,44121128),(2274,4367733624648847527),(2275,73759),(2276,41492508),(2277,4295603106885983305),(2279,16035036089990),(2281,12530342776457),(2282,15828877659785),(2283,15829951401609),(2284,17475986571293),(2286,2347246724112060071066),(2289,14179607584389),(2290,51304528439),(2292,33460398227),(2300,17140997254809),(2308,2217814751800507837585),(2311,8774264563774097),(2318,4602237942708659886),(2320,66974367),(2321,17556665624210),(2325,66974398),(2326,12252776573075),(2328,8316999654480440),(2329,8493813252280368),(2330,6837676288580230),(2331,51199004),(2332,66427565),(2334,12461489343624),(2335,8989295878964393),(2338,29173309097),(2339,7048441742037636),(2341,605636534014242895994942),(2344,2004972976303206110340),(2345,16933634019990),(2346,16860475116164),(2348,14321480180364),(2349,7296516234747524),(2351,34020374701),(2352,17133872688273),(2353,17349986081484),(2354,16386407588408),(2355,4548371017213778100),(2356,17350658479796),(2357,17349582638796),(2359,12598390104711),(2360,4584540758821137588),(2361,4494186187607598738),(2362,23125344796),(2365,310085868522366886909861417),(2366,8989227832695505),(2367,6415535634980488),(2369,2051487103507484191878),(2370,16455154094728),(2371,16451776092296),(2375,8742248823246024),(2378,6777925769848187433),(2383,12529525112889),(2384,2309849960702911515780),(2385,8670639898833543),(2389,8452853890849308),(2391,6133644955769884),(2392,16241330047116),(2393,8495679036007052),(2397,77855),(2401,24337789573),(2405,12531135705628)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25735,get4 s25735 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25735 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22804a065992e024963a58381fa2c8842a4a7870612fa23e3e58f4a6f1962a7638bda0fe9b76026a1ca67a81ce58c4093012808a03b8032586801664b809e018868a3ab8fe221196364a7960e0408f522c88a8a1c18b0a34583ae7df852a0bc401701880ee586868a1ba808a01280323ab8fe23e880165908b1a81c8e4e0308a7a4a2961e58887120fc9e3624e9d1616c9d9a3a6408b01280ee4a7806200c809e58286960228092034963603596427f1992d034c0920229fc2027409301880ee582869601280323ab8fe258686ea2119636024960a034963a160831e58340d32c880d2583409301886963f896422c68f3281c8e4e3dc8a7a47a91f65889f12447923e94a8efa34d963a30483728079379022c06203b960a1a5804a142929e4a6929600c8eae3f8809e0058196587812606d86e61bc964258389fa06884be58d8a662c4992e39e808a58e858230891ae6e899d60c5853e71ea3528ab8f423cf8bda4228e52300408b88f962a068929e39e89fa58d84be3458b0a7df8722022817691a80924a79fae07e81aa24d899e26a9632588869a0b841ab1a5929e3f89e62588a18e1ea91c66ed99da7379f1206aa37906dc06200c81b61a58fe21c09cc906dc06203b929e00c8fe202780165908b1a7bfa3ca64b8e3e2c1920a4859fda0a0911e43c8b1e863a1f2588963a859810660b9142832a469049c0ee5878032018960a1a58fe258686ea0309642583870673240c31ba80622c68e4e7bf404b03080ee049964206d961a1c0804a027859e0ee8f5216880324a78fa20748102068859e85da58672da4a2100830e2e184d28ee41d303b992d06dc04a02780c200c80ee0188eae3f8868a21196362a292e5049c04a02782ba00c80ee33280623ab8b1a1bc9fa67bb96363939dee58640c303b8032332961658280c259080621a5809e0128eae3f8812658689fa58d8a6606da4f658e41b759089fa58d8a661a582ba3ab8fe264b81b6482911e3c18c2a7ed962106dd60e59081a23d482ba585929e3ab8fe23e88b4a58c97a60f0412703b8032332961603096420188696027804a0ae929e3ab8fe21ba88464cb882258d90e243a963a26f8a8a4619f124478b4a183963258884f213240c30188fe21bc88a5012c03203b8cca5878fa21d8806219d80323f89cd900cc34e03086ea1bc86e60dc80ee02780624a796464de9642586960e27e9ec639b96365878a662c48eb219d803258e9006012810241983aa3eaa47a12996161018c121c5857a7638f0670384f647286c2212404b01896461bc96421ba961a583803258e900658d8a665878e6e1b98016582858206d8c2247591b60128bca0e584be2b082ea5ca404b582806229996461bc96421ba961a583803258e900658781b647590764728c3647190c6308858219d8eb22c4929658587160f6831618d848211f89da2758e220128baa0e98f9e092403380b8031030c34e03040d334584fe07440c303080ee7a99645030c34e030837203b809e591937a034812609a929e0a2d066583426b03b960a018809e030812659183724de80d258786764a780161d28bca80b828a30882690bad29e3319d9237c962a25889425888bd658c426b1c081a272f8c823239e8e2ef80e618b827a09a412703080ee59183724de80d2586806258786763ac929e1d2828a40188464529635034c06203b961e19d80d25858702702857a58e803258340d303b9616018961e19d8eb258680d215e963a0c696361e28845034c0ee58782ea027810203b961a01886763ac80d2401963a0c696364308f020e69f79034c09e04080ee58696161c5806219d8eb23d18b424a788461e3963643890ea26f8b22448911e0c6963a7e39622034a19e58a831e0498fa608b9bf258c431f1c19c2d0c6cb2292f960d0bac0ee5879616018867658283da64f9b2d030c2ea030834e02780ee7b19645030c34e03b964603082ea85a806203b961e19d8eb2294806203b96423fe8b1a02780168279dee09796362c1a2ad030c2ea0c680c27b1809d030c2ea0dc831e0d380ee0278062005937a59096165878b1a3fe85723ac960e58283aa04080c212996362c18c121b3825e1bf9ddd0c7c34e03b964203b961e0188ffa19d9c250bac3720c6834e0188f5e0c7875618180ee027929e586937a590961e3fe8eb2211a16a58d8a2a2948eca0ba9d86186830e474431f7a98b4203b809e01886060d3929e586937a59096165878b1a3fe8eb221196360c7857a15c963a583960a040a0ca274962a0cb96320d4962285991b2951a4690d4ca7a21691c644883f50cbc99e40fa15e23f431f3ac87163938ffa4a692961e3885643890e62828a7a4319efa58886427aa83da58a8ff2141431b03ba3b10a2d64680b963903bc37a03b41d31c18d1644c40ef027969216a809e7bc81d20dc82b20c181a203b92565a393961bf9f1a748a11a0a2803a91a9652601827a0ef992903bc1d206883060ac80620c79f1a49ca11a007828a94f80ed) (ReplayFast.packedGroup 6 0x2c48a7e01780162c8405f0178822219814a7bc86e60e196921a488760a8414b7c38a9606882b21bf80163cc8fda2c083867ffa0f61339f2215192224d187124d5825e09e861e06480a23ada3ca297803a0c087564709206484814a4d48f2224f8c3645b8eba3b0934e33c88d1219d26e208ca7e1b98aee44e9ffe49c96927bc8712007a41e1a480163cc8b022198a6e208963e25295ca7e995bd208c01627695790a8c0160a8936110cd8fa63a8432645426f00594b1017cac209b805e1dbc36627e426f29f805e09b8016581426f0178a0209b969201786e629f92fa09b876e2828eae00595462088676229476f005928e90792b909bc01616f805f2ac876e2408fda09b83862a486961fc805e7bc801652d476f09b876e2a48ab3501826d2a4df1e1878d891dbc9023f6826e1b994060ae80160d983867f08ab22a487261db885625893567f495392acdef252e4a932c083860058f323ab9fa643593567ed958d240c26e29f80160d99ef2530426f29f92fa2cb826e00586fe546426f0058ab22d48f3200586e60e0964e1c792160e1890243ca1f22a48a9609b85462c586fe4ce4ab30058ab222e890255e80d652749033cc80162c086e63ad964e43592064859efa43c885a87c83668e494a6523890203789312accaee0058ab22d4c6fe5404ab33cc80162c086e63ad964e1c790d648192160e19efa43c8ab28848a7219d963e375878d2cbc01629f8b231bf95252c6c3825084b170ac8f2e7c692592acd59a44e936129fc0162ac8a7e2c4c6fe0058b0b0d994912c1c3825054a7f29f8aee3af9ef61879fa92bbc0160e08a9129fca7e00586fe5474ad326f8a8639c4a7f29f8ac30058ab31bf951529fca7e2aac6fe5484a7f3fd80162aa80d629f4aab0e080167fb8a931bf93f129fc6fe5244a7b26998a929ad5ea0d994b9292def264b4a2707295aa4334a136618a12718466f51e866e19d94ed286dfd6286485b3f5885919cc6724fe86624ff4a132259c3919cc6721a1954d283c2ba4738659282c0165804a0700595cd280c01657e49fb00594bd276c0165609fa655b48ff8b688fd275c8ca13b88cd258c01652b493b005933124cc01652849230059349024cbce0244917005a595240c01652448bb005872a1c7949d161c01616085864cd485b33581d10bacf323ab82ea21648a77bc957d21ecb0e4bf4867005953200595a2566959e283958d218c00e52448572c38e4a29991ed212c24264b460718183f5211c5e24c680c5181c60616848070d393d11baca26292a329141c50638486e91fcc01657d47e3151992d1eac21e883479f01b82411e1ca863988f151b0cbb21b0424b34f82491dec78a1e1475f5a4992d1d5cc7231b81151c8c0160fe46cb24886ca200a1fd1b0df9e1b0470b0059359063cbc2063440701a84051bccd2231546eb3ff93d9001c00645546db3c485e11b5cce22d48ce91b3c7ba77a46c391f8fbd1a6c0164cf4697005935d19fc06e92a43eb3c38f1282383e9194c2b20d0464b00594e918fc0165794483192848111fc63e11f464f005953d192cffe4039679190cbbe78f463f40390063ff97e518dc97e245462f3c685e1189c6264008fde59f45a33dd85a23f79779189d67a3fb9689186d8125c18fee5c6460f26f8a69181c7aa24945bf0e0941d16acbe230b45a33dd97750e9dfba550428b0a283a501ecdfe01ea07e08d45933989ead15de55e15d85724cd457f0888e1905cc1724028ffa57b453f2fb8bfe3c9450738493d113fcb421258faa1929e4113dd3a24e78fda4e544d32d1a105132cd6e0078d623558b421e79f9e7d789c641b44c71268c0684b448359c90025a0447f11f97da40097f105cd5ea400960105ac16a001817111fd00a193440783081110fed43a4008fee58143f70fd979a3f797950fdd0023fb979d0fccf1a85e8ebe3d5914d0fac1160478a9602b43c33b28fbd0ecc3b259d90025a143bf41ea2150eec3ba4f9900a4f643bb3fe90024f543b33fe900a59e43a74d78576550439b326997505bc12a05b43972d4a3450c6c0a20c6437b326850e88d90710dcc50e0fa436f0d994b50dad50a24f950d0d4d07a45543170c581ef25b81ed0d3cb764f0432f1438be230c915a41c431f0158212223a1ea05c431b08981150c5c31625a93b5058c8162238b9605843174f089764eb430f785815d0bac6523dc42a37e993550a2c57a161933d0a0c24a34e8d3e54d426b25893bd092d5fe5528d4257441d32c58c6106dd5ee95595ad06ac9ea32941971109a8905eca1639c4127095a31103bc18a8b340d70c982a1034c6a61ac8655030c6d6213409f4829f6644a40170da8015026ceda24c40932cba4a5022ccae5bd40630ec8c5d005c37a005404b8be85c5005c34e005403315c9c25005c08a027801601280ee4a7828a64b401702780ee018961a1a280323ab8fe221196362a2808a012929e00583f20f1992e0408179005c01603b8062586868a00c8eae3f8884658d86ea)) (q (ReplayFast.packedGroup 6 0x51448ef2ec8d2e325805e2d69d861c384ea13884ee1a98bd62d0874a06a93ca2fa8ca62ca89e62a78bfe2c985c217b84566eb9c8a72a83a204a851a23b4bff3059ad22ff9a91305c5ca6a88bfe6c54a9f4f28a9e6a58bfe6ba4a9f4f28c161758a9e2ff9c75305d3ca6ef9d0e2ffc51a2108c892facbea60c989e17598712facbea40498492fac5c217b987906ac05e1e681aa31a4bd701792fa322a2f631a8f1227a88722f3d8a661485c26204bcb2ee8af262d85ee6134bbb61485ee62e4ba76c385ee7574b776b19c2617b9c692d6c70e7bc8b5a2dd8af69358d8a0aea13689aa51d2dde4d67bc8bb2017a4ce3c4992e2bd8d0a86e4b5b0079ef20ff8bfa2ab82ba2bd4b532a58f212ccc42a2e0a0921064b2f2c999aa17599892c9c5c217b99952c8d84e6b19b122bc8dde2289b0d2c3deae7ea828d2c2ca9e6ef85c26eb4a9f17b85d66e94a738ad869e8384a6f00796ca7ca4a67040903e38084a5226c0164fe487727a8b29218d83a60f8af1201dace6c285ca6b8434f218834e2018946255978d201c806218e25a218895225693bd218e25a4ee89825e0434f5eb834e25b97851fecd1609e42eb2c08a720ba47071c182791dfc57a1c9a06a296477b2d18af1174c5d26b59a091c5c01655746670e093f916acb8219f8f21167c01654a453300592e1135c0da00882e10dacb3254a41a30059559008c01e0088875007c01691b81a200780160e18382488927248d429b1df877909ec0160a693f2622827a2c99ef254087162a7429b79c889a09ed51609e951e1678b26497829a548836a54984d60e083664fc94929078b221bb94fe16a85ce54044d72c983820d993f249c94910dac27a547a4422c2429b135951a14c9fce0a6836914ccf6a1fe44d71998b0909ec27a1fe827a5488f5216785320d99492199874e0c1951a4329ea653e9ff270c84d667d427b09e95262189fee93a427b2c9925e0e083664fc94925a4837653e827a16a46672c9895225a8976543950a7e19505167c38216795264fc9fee2c2459f2c9925e14c8fa2167836652483824fc86669079d46547459f29994fa1678eb65408b260d99fd2524459f2c983824fc859e29b95060d9969d167cfa214c859e1fec7fa2c94a6729995022c28b262c38eae54786ee93a4b0f2c985322c3859e0e08a724fc86ee5474b0f3e886662c94a6753f8fa22c98eb60e086624fc836652486660ce9ece5318f2e54747fb1998b09167cb02925427b2998b0e0ba94fe1428726167827a1fe4b274fa95152c8d50e255894a0da933a7aa950516ac01654442070818a91113c44e16a4b1786b992d2c4c01656b4aef00595a52b4c99264b4ac37bc836d2acc0165324aaf3b68aab197869e19648672199c3e7148db271548672198dca36e9c5d219c8667104a937508dc63759d61081cdbe3779d5107fca9207f82066684a9367782126494a7f0408a4913ccb6e13c8881242c6821a294ed236c26a15a418726f8b1e061a541002db1e74a9d6e6e69bee2e680091eece5624242c38bba2f20b08655190c18a2c787b903cc64203ca0e511ec1e68e998fd07dca960bc82ae0b88d820178c7a48684ea13983ae943824208b829626b88da07d402b00a88750f2cb1e166431711e8b8109ac1ce0f241ef07b83164ec826a4f44a5f005956928fc2ae6934a1f005934d282c0164ff463745a841907bc1ee18d49db1918e7118dc6365db89665e3498f2dca12d187c49a187a12d261cc4e3a249033a98f2523dc0e25b3444b3c6844a19f8b81234cec22a38de91f9d8626178e71118db127418462647467b35395c510dca960788f1a3c7a07e1be43c725b83c510cd4e657c95ee55c953e19e941103cc0f208b8242266a3c5065c4321f9843606547e764284366b147bf7e7a145105c41a1058b7200985b91ccc73283b47370a987367da9f0519ec67a1cca24683e409f0a9809e7c1447b8e984790d6c95226093510d1c346509948d0d1e3560d6834503fcec62b4865d024c99a1fd80fe02447bb1ee9f461f989a239887bd0f1c98258b41e3188867e0b840c31fd8bce03041d72a582b22d19fd63b1873e0f181e2075865e00e8ad209f9751229c1ca6d146ef0ac9f1a2d186ee8fc8b2521dc0120098439219cdae71145fb2d1980617e9e5d1f0c9be4894323071874615a412331b81210afc99e0c88a4e0af8aad0c8c1ca7c68321167c73e0c1805e1f09fd61678cb9215d9ae3bb99d1207cfe620746730058671208cfd2215463707e8635184cf6618447e72a387e51e1ceba1e145933ae85911f0c05e7cc470f017870d1e6c05e26147570178a1d1c0c05e78e443b23d8285066c2ca066400b10e80091bfcf0e5a946ef0ae898d054c9ca054469301a976519dca424c7466f3b0a03d187cec21e6433b1bb833900dc0361f040bb28f80b9133d16673143030f58ba50a8c01619b405f1c0805d09ec676540405f0178aa9050c2b205041a30059281064c01655c405f0178ac1052c016530405f) (ReplayFast.packedGroup 6 0x1718c6a3a78b723c4a12e106844a12040af002870e13a805e4be85f217180872f09025002c70e13a805e02b80860a3800a2a582de11f8e9e12998fe322869e7ffa381002c08602b870e13a84e201780de07692fa002818e240400b0178e9e3228b761a7825638c8296761806a18c864612998fe00287ba00594e1076c05e3af8ed63b2847e3a79d8632240df02180ae1c384ea07680dd0b0c05e1d0874a18782a306aa381076c05e3c9a14611f8e9e1a78c89037c70e13a80ae02180de017828e4be8f263a78c8a1ac86b6095829601a84a663f864a0768b7276182ba2ab8c06303a4ca2ae8ada2f241db4be870e13a808601780ae3c98e9e32282560a5806a12986b61ac869e2dd80de13884ee07689c63a58f2a67d82a20f241db00784ea0178f263a78c8a095829601a84a62dd936e0a3972213884ee76183fe0ae8b2a197841e14283ca2f28ada32a8a5622085f62448569037c05e2d08a424be8f263a780b5021c0ae0218a860378a423c940df00780de0218a8602b870e13a84e213b805e7cf8ec63ae8ec23af9d860ff92fa2a78ae232c887621c9d066bc86a611788d106ac42a0c540df00780862a180ae1c384ea13884ee0178f1a1e1818e3c989ee2908ec67d88ebe76181aa4be8ae21a983e2234408700780ae1c384ea13884ee017847e021a4d6931a4ce3228b761a786b276185ae7a980de328a33e3c28d922f1850a0f282c209f859a0768abe83c855d0f2dd066bc9bc266b87a604a9e7612a40df11f8c8a16b80de0f2a4ca7458a0239387f10f2c47e02d8c8a16b8b7626f805e0b0827e0ae83e20f28a7e12943e311584726c443cb7a985ae1a7864a16186322368a8e17b89da00242c30a1806a1298fb9037c05e2a2828601a84a663f864a3eea4c902dcbba6294087007847e02b870e13a84e213b805e2c780de0ffa2f63228b761a786b21ad9d8616b8eda0f884021048c0602183ca22c88aa2f286cd021df462c782860b0a02602187ae63f88a219286ce81d80b68e594690f8c05e2ab9e060aea2f1037c01e1c38d0234984ea13b8b723d880de0f88eca62487ea36643e31c384ee13a847e3498d023d880de2dc8b1e02b84e236485560f88e2e27b8ae22f388ce2ba86ce1dba0762c885c272b476f1a287f11b3e4ca7419af26f099ae7449cf611782128d243e31558b721c38d0213b84ea11f8d263d880de3648b1e22180ae138805e3a58c8a1a786b20958b321b388aa0f289e60a19d0673983e201aa1851b3c01e3d88b721f78bca62945572dc870e34084ee13a847e3498f620378d922c780ae138805e22888b21558e9632283ca0958c5a2bd45573d88b7226f8e2638b89e22f38af20078ae22b586a623498fe2cc806a480990d037c01e2c7805e21a87c21a986b20c283061ef8a9e7958ad223340af007870e13b8bb202b8bee328a33e2e180de364886a1558b1e16486ce233898a947455700780ae2fb8ca20378d924be805e2ec8b868cf870e13a828e1db8e96322825638c82967ea806a2a9a51e125855676d476f00780ae2fb8ca20378d920178bb22e183620a3970e4bea33e097870e13a84ee3318e3e48e8e9e1db88328e040df00780ae2fb805e2ec8ca22e19dce8cf8eca037a16a3f08b7a1a9869e1f08e9e7d640df00780ae2fb805e2ec8ca22e18eca0378b0d13fc68219894d10a2e36222f8bee2ec8b7a3ea880a32188b644640df00780ae2fb805e2ec8ca22e18eca773a3628cf8a221c384ea1388e2e3988f121f19ea61fa8fc20a38b7a1a9880a22f88b6037824b342992d037c4fe4468c8502bc05e092923a62480ae0928e2e9318f622dc8bb21c384ea13884ee01792fa2b889d603787461cf80160a2883e1648f120a382b2904483f48e89c62dc8aa67658e9e0428a824608fa9037c05e1c384ee13a80ae931824a48e92fa20c8e3e2dc825e331a3821db9d96037992d1dbc6e61648c7a1db801657b95f2575959229888791dbc76e3db91fa45191fe0d9896120ccb722ec842a63f8c867a4883e20c85921a4828d275d2fa2b8870e01786e22b18aea0c29e5627588d210a90da63f4ae36b19c261709c05234d2fa2349cda6bc9bc266b9ce6144812a12a9e7689948d34be8a8e170876a720424b02ba4c62218b721c384ea01788d210a824a4be8a9e2dd869e0958e322c3a51e2049f460a580862b883e36bc83e27394ae34be8a8e17b83e274f4a8f4be88ef1da9af9092cf623b2824a7d648d32dc8bb23219e922a387cf3ae8f1d092c69e3f340af007870e13a805e2d69d8602b83fe2fc824a6248a9d092c01e1c3805e0ff8bf22fe84ea138879a8bd8c6a27a84ce62488d24be91e614b86aa1a987c209287468e0424b19287622d180162bc94ca53d94e653794d6228824a8c7452f158852e2ac40af007805e2d69d862ec870e13a84e29359dce23b86e22b583067698a9e8bd8c6a3c38f122bd827e02b990e9518c8502bc01e2b58ae209f990e0ad80ae1f34a9f4be8c89279c59a7d08a86))) (q (q (ReplayFast.packedGroup 6 0x8f293fa48382b20e1909683d96924d0819e072859e3cb9552533836a35385721504343005805e1d39ffe199429f7bc820701792cd01cc01601c836e0818d3626ea0ba0a042771c78569081e0ba01c836e23492fa081954a57c857a09d899221a9f52568897671342770db954a15e96d9081c3623cc80720db88d24be83060818a4e0ac82ca4338d9e09d8b020ff93f654d952e29d895258f42774be8731081c36e4be879e2c0829e4579f8a0d0a11a0cc9f1a06781ca36785a608182765639d5a08987c1081c9a27aa820675643430db829e45783822c09f8a50089a22298d9e18794090a7cf327c48fae29687120d0819e072829e54d479f4be87328988d9d1ccc36e0ff953d187c95275645a7207913a562436301c836e234801657b96060d88ac62c795de0e0941e0ac833206781ca2078a050d8e0ba06288d201c92fa005836e0d896065518d3e0ffc57a71943633678362433a2c220083fd15adfd606443ab09d95c2253959109dc9762549589081c95256f41bb21982063738a9103bcb6e21b856901cc0ee0ea81ba23e8ce6169827601c898906ec9a606e87ae06b879e00e43ab0ea861d1c5cc46942467b2c695f1187c8b62698e1a81f898917ed99a64d85da674446368a9c061769c69104c0ae0d98b11007cb1e8cb899e21aa2be8cc8b3e11a846200787c90f6cfee578436f20c869618f80160d994b60db95da0dd8b050dbc01620c867a18f836e0d994b622886963fb8382505969249c954244e84110dbc8a220c869617e83da18f80160e09416187836d19ec0162b0863d17ec0161c787261ca95765509fd252d43db18f80160e0941618f80160f6836652d9ef2005883218f836652d95f61c588a23fb869655d9692550883e482911e23988710f6c83218f88a23fb869600583820d9941652d8a960ac8f2e1bb94ea55d969255083a617e883e0f687324838dd24259272067867a150427b29b827907dc1f609e49db6918279275da5e09e46431908279018c06209e417f05f8279274ca7a09e47f31fc8279184c61209e40ef03b8279262c9d209e49139588279128c4a209e42d70b582791eec7ba09e43ff0ff82791bcc6f209e407301c827923fd1de09e422b08a82791d2c74a09e48fb5c48279234e47209e48cf3e582790bec2fa09e459b166827913ac4ea09e43af0eb827913bc4ee09e44e71398279137c4de09e44e31388279136c4da09e43ab0ea827922fccf609e48b7346827913ec4fa09e48b3348827922acd0e09e44bf12f827905dc17609e41830608279062c18a09e48a300595fd21ed2fa910847d102c73a10248730dd95d920fceb60058b4a49c95c520cc0160e195e50efcb0a6a49aa21729a9504dc136897418741883bd007c01e06146430078641075c01e075417f007817d1efc01e1ef40930078091050c01e05047f300788fd1b0c01e1b046cb00786c91fac01e8c144d300784d11f7c01e39747c300788f91b1c01e1b143d300783d10b5c01e0b5449f007849d0ddc01e0dd47bb0078f8d0ffc01e0ff46f300786f11ebc01e34c43b700783b51dbc01e7d846770078675077c01e07740c700780c50aac01e0aa476700792751bfc01e1bf443b00784391d2c01e7ca462b00786291d0c01e357470f007a4b51b3c01e840464700790fd187c01e907452b007852917fc01e1fa45f700793cd177c01e2ce45b700787dd166c01e91a45870078f7915ac01e850455f007990d155c01e7eb453f0079ed1130c01e47844ab0079f9d120c01e7d7446b0079dcd119c01e2e1403b0078039118c01e2698b1e26fa251104d59657995f657f95c62be97aa84c44030ab82f50f8c4620f8846611a99150f8e0166bc42f30ab82f10c5ca961be82e20bc9faa0ab9e550b0ca4e28ba0ad0a2cd2a09e40df498827902cc68250c40af00594a5023c4c209e404b0078a4628e80b26439dda00e400b023800a2a180dd002c0ae002870e13a805e11f8049037c01e02b8bc20238e620378ca214f8b85037c00a1c384ea037869e4a492fa17140df655808e26f800a1c384ea4be85c61ac86b6037926a22f98a661485ea60640df4be80ae2f0800a1c384ea93580de0a282c22c584ea17186b281842c326d81ee69b428b171805e0a240df4be85c601780de0a2caf6076ca727bc9a4d037c5c601785fe34282ee0ab82ba69340af023800a1c384ea17781da3148a8627f8bc68cf9da64be85f1023c0ae0c59fee007831602b8b42037805e3d7800a1c384ea13b82c21a786b202181da3af8f223f38bb22fb8a22328a33e2e188be3a585b664b801e2fb8ca22ec8b862888d0a0bb808e0ad97fa0a242c30c580ae037800a1c384ea01799f21e68bc231a8b72007805e67c8e9e1c39f220b882ae0ad992e03a8d0a0b087650c5caf600780de02b870e138805e1d387c602181da3af8f227d58bb22fb8ca28a38b8649b874e82e8a2690e41db002870e13a847e17c418f0e093ed037ca2a02b800a1c384ea017a1467a9a16a1a785de) (ReplayFast.packedGroup 6 0xb8dfa22a88be1fe80c20a281bd055c00a00b8e0237e88aa22f87fa13a819e055828a2358ae217887ba61a41bf17887ba2bd85e23809869055c0c2055992d06cc46a1b8415700b81560028dfa22a88be1fe828a3808daa030850a13884ea13b81fa26a9f3a2bd82fa089830a06c98da162862642a90a2415907a0e89bd243d99b906cc2fa06f81b201788aa22f828a1fe84ea15381ce81382060ae8e961f08e9d0c2caf613a84ee29941cf07384210bec8aa22f828a1fe84e213a84ee0be856608b81028eb81cf067805e2dc916a3a682a9055c05e0028dfa22a88be1fe828a03084e213a815601a9856829992e08982fa15982d22bd81020b7a3ae941916a1789851055c8aa64b89aa7ce87fa38084ea26a800e1c889326c09b1220698e900bc1560da84ee13a80ae030800a1fe887622a88be017819e0ea806a2bd992e1fc823a00b830a09c81ce31a88822dc8e2a21885b661d85c262543ab03084ee212436b13a80ae680819d0c8cdf60c88c721b085e10c8c3b217d8625055c00a1fe80ae13a819e0c881568a285e21ee8c3e1d28f6238e415706784ea02b800a14284e213b836a36a81566c299426a69ab66c1812a083858a42a90a2465907a8a284ba2d58b910dac19e13a80ae20184ea02b8452002832222a87fa0da874a10a846a3a5a1aa8eb85e2442436b0028d6a385432322a88be7d684aa27741570da83220559c490dad9be175998d0c8c052083858a42a905676087a60c843636f3a35e6f841eb1749ada07a9cb10d6cbee2fe85610d5c4765a6434f74a9afa1809a65002c19e1c180090c8cbaa752430371b9ae21759cf1030e0b607180c10aac5e232241eb1809a3d074dab671285ee70541571759bf902bc2aa07a8b120c081ea00380ae074893622d863e25f895a0c881561fb96210c8c01623c95c10c0c1ea00580ae4d641eb0e182aa02b8a1e07a801602b835a02b88b61a541eb07489360c081ea24a945a24b43030aa800e02b81d20c0834e1fb83c64dd43030aa800e02b88b60e193750aac00e02b81d224d82aa0c0896e0c889f224e43230c0893e25b801602b93510c0c01602b935a0aa800e0058972251863e5709e2252c42ab00580ae0aa830225995910c0c0ae1c282ab25b895e24840af00380ae07484e20c8826d09dce1631b85de1788f560f041f70fd85f638540af07480ae07d827502bc4e2074832224d84ee02b893e92c80160a9c00e52a40af22d80ad0a2c4aa3bd427788c836d07dc1f60678daa00241f707489360a286f20c0896a25d82aa00581ce20e9585074c2a609d81d235d81f624d84ee0db898225da4b224883560d7c00e24e43577088a1d0d3c34e260897a589434f4dc89764df42a709d81d224d8b1221a800e1d4826d09dc1d235d893609d863e25c84ee005a4b24d642770748d7607d896a0db41d307d81a20a9830234d8cc61b9836e35a87220d38b1200595f257b95c20748f32003894647a826e4d69f1207182763eb434f22a846a138834e24f894a255805e067801600395b656e95864d394a60ba87467f4830656ca2b63098f990d3caee25b8016003935282e94a90c0c7fa0db42a70a982ab25a89522bb42a72c4801625095c1068c8b60a2829d055c1a2256815509ac0160ea41f735c819e07d8d8e35c82aa156826a0a7c00a067426b24d84ee0a2823a0d341f722c800906dc4ee08d41a30039631055c00e4de40af00380ad030d69249b409f0058909003c0160d9800e0a795e9003c00e7a980160d980c2003a57657c872a005819e539868202782ba3b18aaa055864e1ce9cd9055c19e00594e61a08a9614285721f940c30d9800e95d82ba005835e9309359027dea61c18721003c00e0d98191003c366030819e19882a61c680161b995f21c183fa57b83567c1873600385ce50492064829216163a38e57a95d642e9efa7d990f27e5878e0f5815618f81b6539809e193842e0f581b62a5805e13581f603a855e0c0a45a827826a1fc85aa37f81a10c0c19e1b9825e09c860a09a87f238f81a237f8f1907dc6fa0b883de0c041b731c9c7d055ca9600586e61df885a160864e2c494e605587a286088f6054c27200e40c318c8016017836695da38e0a795ea2a58152041836253981f618f81b603095c107dd2522b7872d06dc0160d9871a95da38e0a795ea1c1815207d83625398d3657b86e636a8ffe160a1f243b91b627581b63338b110d8cebe87941f700583660a7929257a40c30418a9626680c1054c0160d9832695da38e0a795ea3af8f5e80192521a8850261a805e3d7a17a2a58ebe2d08bee2ed84d607d8d065f58df605481e20d0c59a13e41f72fb8a960179312342831607d429f0d98016003870657b41a315986a215b419f017819e0684207138882a1d2419f01780160a795620818326067429f0178532005805e1c195660a786e60d08a5e0e188220e0889a4d08376555429f01789167bc82070d98205067c206005805e0a7870655395660d08a5e0e0871e)) (q (ReplayFast.packedGroup 6 0x3688b632c81562e688aa1fe8daa13b819e30b8b4e2f688121d28e2a0a48e9e278830a0c7cdfa13285e202b430b0678fbe1789cae1709d110becb422cf85e236998b10a4c00a36a8c2e2f6874a2d3881222d88be1fe802e39881f62d08b3e369860662c41f7002805e030879a304802e13a828a86681f50a2c1b6107427b061805e00280c203688b632c81562e68c1213884ee09e828a61a81f50a2c05e00287fa8bd8e1e13a8156304849a06183b23a788aa87380c203688b632c8b9a00b84e213b819e2b880ae37ea4fa0a2829202c9b6e7399bc274487920e88c9e0e3429313a849a19682ca0d1428b0ec8ab267d828a17987610a2c0160dd857509ecb9a463919241890520e89e2e76081d265699660008be20dc41f73b8800a36a805e30b8bda1d28e620a341d30e89e2e65f4187017800a036879a0558c1200b84ea2e0842a3048a168d381b607f4157036800a00b84ea017815606181d210a81f61e68a1606d81fe5a69912115990507fc7fa01aa3aa2dc9cc6046827907dc19e07f863a1759c71074c156061819e07d81fe07485d674041d307d815606180da00288aa22d87fa13884ee72799926ff9baa2ea805204a9d82413907a4559c9a37e83b672881d21789f3a1ee9e4907fc5c217b9c9d07dc15606180da00288b613884ee0678cb207d85c26649c866ff9baa074812a0e88dfa413835272641f77069ce26699bba0e8812a0be904e73a907a37e915673f41d3724999272182fa6ff40c31fe87ba03041b71fe80be02a84a60048c0e39c8e261d2401300980122788e9e2a58291061c00a22a88be1fe802e13a819e37d8bfa1d2818606d83222b841b72718bfa067842a106841e1d982ce3a58e2a3ef8a162b886da1dd41870028bfa1d28df638088aa22f87fa00b84ee061842a115841a8ea91aa1d981b63a58e2a3ef910a07f857213d418700288be1fe84ea0678322322800a1fe88be0c88e0203688b613b819e32c80af0a280ae7254157036800a22d88be1fe84ea13b819e074815606181f60c8827632c828b0a285c266682fa723428b73982fa66b4277322819d07dc1860028df603688b61fe802e13884ea13b819e10b84565b58cb26db89366d69b226549b66223851a07d8de1061c00a37d893603688aa22d88be1fe84ea06781860a2827632c9bf61709c1109dc19e06882767ce9c361759bf50a2c00a37d88aa22d87fa13a84ee06793ca24d805e48e828a653888e0fd81f68738fbd0a2cae206741870028df603688b622f87fa13884ea06783226e89b4271981a20618cb241383a270e415706781566ff85c2706415706781566d385c26d8415707480da00288aa22d8daa138819e10b828a08482fa0c2850e16290aa428905641e81550c2dbaa17583610bec21222383a2416801640c81690a2c42e13884ee65a850e0c241d300284e213b82fa0a29982657842e074830b0c299c50bec00a0678e020be831e6d285c26d7431f0028df638080da22d88be1fe84e213a819e10b83228a29d5a6f68cb20619d2e413a2650bec19e6fe85c2705428b00287fa36a802e1388cc60a29c3e6ce9b9e37ea46604a9c5614d8be632792ee186908a3e88b350a2c00a13882fa10b81d20a2830b00287fa00b84ea12688e90bec00a22a87fa36a802e1389b826c98dfa04a9b8a6e3851a3279156378861a42287de3e8917a2f68d510a2cdaa7539be637e812a083907e75a41d314385266f58dfa6f741cf2058289036c1d2073a442036428b2e5831d081c50e23a41cf00287fa07381d21ee88b613a819e7c585c618187d20fe89260999a4a67f85c268c41cf00281ce0748e620a241d3036800a1fe84e213a819e1f199f9036c1ce00288aa1fe84ea067805e03681d28bda1ce389a4fa67e41d300280da1ee8e0261a8af5036caf6073879a00284ee01781d227d992e0ae88b61fe824208ea1667c780da03a870e731a2f63a7880e3898a8a0ca8ab629541d307481ce00287fa00b84ea01782e28e9a3822e08df648e91e66248721074c4ee40f992d073c4ea67c819d032c19e01780ca61f41a36b19c6a1759c05055c39678b40cb61385d662d40c3389a2f500bc1a200b40af1709cf500bc00a017802e0be800a06784ea02b87fa017802e032815622f88aa08185e20da8dfa07385f201a825603084e21a788da64b40cb07380ca00287fa02b84ea0678c123808df60d687d60da85f631b830a07d85a224986062099afe17a9cdd073c02e00288be1fe80ae13a819e01781ce38099020be81d20da832211b845a6b8435b06784ea02b800a380805e00b82fa0da8df61fe835a38d8e320eacfbe178436b2e99cf50d6c00a00b84e21d2869e0d6430b1ee9ead0bec8aa1fe902638b9e1e0a2ca8609e41cf00b800a22a88be1fe805e0559e1e073820735c8289073c4ea129800a1fe805e00b815617884ea0678b7614284e213b809e0f2415722a87fa1ee8f263c68a86409402f05584ea067802e17141bf12a8fbe0fca1cd00bc00a) (ReplayFast.packedGroup 6 0x2dd5636d9d59001c01200180b2017817a00287fa8be80862a1802e13a80c32bd921a64b401300180b201780c205e800a1fea2fa0218a861e6801200b84ea0a840c305e805e002810a1fe800602ca2fa38b874a0218a86030879a00b84ea055417b05e800602c805e076418f29c9a4d05ec00a1fe800602c8e2e017810a8be86b61d280862a180c21ac879a22d802e13a96d227a81562d18a1a0b2819a2bc81ae13c41572bd809b0ae865e02680db05ea38102cc00a22a810a1fe80c602c8012001802e13a80da86485e2046815616c82ba0268749055c05e2639d85046c5f206740db2bd802e001805e04280b200484ea7bca2b626385b902cc10a004800600288aa1fe802e13a805e03180b2036801604684167ff84322e0818d046def202c40db00288aa04280c600487fa18b40b300288aa04280c600b80af8e0819e005800e1a0949605285721c99c0d004c00600280ae1d28e3200488b622f87fa00b84e202c9f1616487d204280da1868322181811a7339c121449bb5046c682067410b1a7800502cc00600280ae1d2801237d8e021fe802e13884ea13b85e202c40db00184ea00280ae1d284ee138802e3808df602cc19e38b85f20958b761a786b216c91e602c80da60384267a282367f7992d036c05e67d849601a801600382867ff949502cc41a14b40af004800a00188aa1fe802e13884ea067805e2dc8bfa3118c3e3108e9a178869e17c8b767618aae67da33a0658ab1004c00a37d88aa22f81d1001c00a22a88be02b801212a800637d8bfa1208fbd001c01213a84e200b800a1fe800602c88aa22f80da067805e0fc81be0ef8c8a378851a6b49aea1729b15036c01213a84e200b800a1fe800602b80b207d80da22a805e0ed80c61e681b67a99285004c4ea138802e00287fa00180ae02c81f6036805e004810a37d8c061d289c604681b6002805e02b80120428c061d28df61fe84ee13a8daa00180b237e802e22f8da623880da22d811a32c8156178878622a84261b1986a0a341576c4994a6c39b0208488160158b96055411b067862e322401313a802e00287fa00180ae02c80da22a88be067805e10a80120d5820601a80aa8e981fe0aa811a78642076398472638401310a805e8e2a39e60d89c602f87663a5801205e410b017800a06784ea13882060ef80c200180da22f87fa0429aa5081c006036800a22f87fa13a819e01782066b49aea1729b160309b1a042c62617883223c989e2042420702c800600287fa00b84ea13b851a186994a02c800a36a9af507dcb422cf98227759846146861a614415722386d102cc00613a9ac600184ee13a993a60a982602b80da00288b61fe802e067805e02c8df637e8c066ad93ca06d8cb21099ab22239ea60fd40b300180da00288b613a819e6ab93ca32c9ab21a0879213a84e26a39abe327839200288aa22f87fa36a805e0c89aba2da81be2f78b96189a1121338e1e1d240af02b80060028daa13884ea13b80b26ae9a866519a9e143820e43d907a4288b8216240b300288be22a8df6074800636a84e213a84ee02c8155074c4aa62441576bc9a8a6529aa66b19b1a083843e8d240b300287fa1c840af02c80ae00287ba179940502cc0ae304800600287fa13a805e2e0849a0ec9af202c82ba3ee40b3002865a2ab8ece1d240af304800600287fa13a819e2e080ae12683b26bc801613f40af30484ea2e0800600287fa00b84e206780ae2a5849a02c9a966bc9aae0819a7d02bc00a1ee8f25014c386539400700181562e684e213a84ee06793ca2cb83be117805278b812a416903202b81fa061c01605740af13a815613b800a001819e4f28b2e02b87fa322820e0ee40af3048f19001c27a061805e00280c203688b632c81562e6838a22a87fa13884ee00181d2413905e45680ae8bda1ce38781f63ef85e26e89c3a7198c9e1e4917507dc05e00287fa2e684ee22d8cb2074905e45680ae3a789e227388aa36a8dfa07d8dda2d39c3a3bc9c1107dc81213285e270e881671340af304800a22f8daa00b8ee230b8bda2f7828a07d986e2cf8da5001c27a06180da00288b632c81562e687fa36a84e213b805e0a480ae2f69cc63018ee230b918e464907a4149e2e760996600199b502bc27a017800a030815630480da00b874a02b8e62042841e106a04e830410b036800a01781090a2c00a017874a39880c21e6802e13a8b420a2810b866828d02bc00a017874a38a829209e818603080da22d8cb21e681562e68c1222a88be1fe802e13884ea13b819e3a789e20c282fa0a2831e37e80ae17884ca214810a043a11e853837d0c7c3aa74e430b34d8fbe1789bd266e812a78b9e764554293061805e00280c20558b9a0e288aa1fe84e206787920e8905e456829234d8bde2318ee28bda1ce3878fbe30085e23279bb21709bc10a4c18609e805e00280c203688b632c88aa1fe84ee06782923b8a1ce3a789ce2788dda0c288120c7429306183a2417915a09e805e00280c2)))) (q (q (q (ReplayFast.packedGroup 6 0x13e86a2818801101dca963c780760a180e20b6855e02681320cc8011026c2860178a963c782da07c986a1238aaa0218076038855e06f8c66092846a866829e789a1e606782fa0048b46852833221e84d2217836e24780990a1d86a319805e0928a963c782861198e62100a3110a1c07661a8c66017824a07c846a2a58f1e2df89ea14a82f507ce1e62a58f1e08ca19a092805e8cd8f8614f8f823df936e07ca3121d5807614a82520bd81020be880a21b89b223241f32a58f1e3df8f82092805e14f8f8687982328cd81de04080f606fa0a60a584fa0948cbe1de992d077ca963c78a961518011076e4564be41d704e8a8a23d41b315781b1074c00e09b408302084f906dd61256441470e0867a4fd940a7008a0903fc14607c40fb24f894a10489d606d40bb7f5873e3b18a960c182b22d189be18380fa03f80ba07589ea227414f05386d5064c19e1b9864e0648d1e57c41b70038931054c69e037d92e7ff926d031c2620a140b76b29c81024c00613e40231c1800b0378006067805e03185e20028c8a1ab802204984f9008c0c6178819e0028c8a1a786b21ab80b603780060178022761809264b80168b280da6f09cda0678c8a09580060178b7647984fa051851279b8076077813a53280e293f409338c89be09584fa79b81761668a8a15582b61ff8a561bd8b65008c0c6178800a292819e32286ae0378256001805e0088341002c0c617880de067805e2ed9e96789a1ce3a7923a7878e9a27a89e22f3800a024a08a64ba08a001813e2bd82ba04e865a076a4de39c413b09f8151024c19e2f389ce03780060248b6610a813e2b880da36a80066bc9d0a73987b60e88886918888a4149d7e04e9cf642981fa6f08dfe08882d61624093067881231d821247981d1002c19e03185e20178bb67878bce0378e9e27889ea273923a9349cc68739e267a580068769e8e204842a074800a12f813e12881b651482729518039002c36e0678bce03780060178d960b4a08a64b80922b8800a268882e2838d660939e6a13e42d32f39452043a5463ea41d36bc8dda73940c7037805e0678b423d79ea67b982ce031847e3228bb67a58e9e934923a8768e9a17f89ea27887be074a14a2de86a692987f616d82d2241884d031c0de0178f5e0b380060c08bb603143030378f5e0b3819e05c8c890b3c05e095869e9118fc1037c19e0b385f21c1817206782ce17c97f603785e10b3cbb6001805e0b3830278742cf001819e17182ce0c085e10b3c0060b383033e188cd0bec1028a742cf06785c62ed8006017847e031d23a031a14a1a886a60b384f90bbcba22258cde053ddfe05a4063005806104fc13e05384f905fc25278a88f605f42d7145851a67842cf2bd805e3a788de64b82ab13585990a8c00e258429302e83310a2c0562e8889678042870e095d507bc19e26d81ee0c04173005800e05ca44252f900252c41df1b381dd051c14604c84f906ec1ba0db414f0539de10a0d10245c427b00989ca093a505092ca962614237194992d014c0160149335084c6821a2866259a420772985da69c42036ec9a1a1769bed018c0624da41bf81f8f25018c70a00580620e09325018c70a005836624e80627bc9345018c01601893521c2819e1c193660ba93622c082020d9893a0ac86e68f2871e1989212485916e43c96928c9878e24896aa15d4063005870a06787064d982ea4d88b020d9893a1b98fa25c3869a08193467bf833a3478e3e4cd836e31c806206f876e2d442071c283667bc8939080c0163fb9359069c01648740971458da20808096069908507fc10e49b41f707d99c26698eea67141f72158ee67ef419b3418ae635b899e1e5868e1ba819903bcb6203b41e33f7877d036c68a036400b3708009076c2ce10241bf22f861106de48a0f441af111832d066c6ca1fa417b0a0836d055c46a7ad8465042c71636940db005866255e40d3897992d030c0161a2868650640b31e093c9026c00a2b8404b01780122a582ba0268ec62aaa1ba7c7804a01a8656829873a036409b188867e0bb404b1ad869e16b8e2e3b182ba0348aaa42480122a5805e86e9f1e078a15a02a806a27a861639f803a02c804a1038099012cace01a80aa1ad8e2e004800610784663309866092804902ccaf2303887e119408769396d28f440132bd801264ba4c22949869012ca960178706157986a24089ea19d40130048af63c38f12017804a5b482ba86e848e2aa404b3c49f227b78a3d004caf6004a18264b40130128f122bd88f60048c7231e8c4e319805e08c80c20eb80b28cd8e6227a92fa161846a1578085030c04a3c48c721c192fa49480c1012caf60428706012410b067805e0b8a07e171404b0178c4e319846a2bd8f12001804a27a8b2a02c992e030818a24440b30eba07e0a5824e0bd404b64b88f6001a4c2040a1760ab82d6166804a020891227640872d08cae85e402f4be925221040133c3805e2bd8aca28c8a3a7c886920bd400b0028dc63759d71) (ReplayFast.packedGroup 6 0x26f84be136a1467698a5248e84c606a9f928e0407b01a86a202185e20229ea67698bb61a8808612f84da131807900dc03675a9d6636d9c5901dc05645c9dfa057406b1a88086136807601a9ea6026c706178408b211847d021e456007406b01a802201d870612f86a21af807a17884c63f1407b1c184be1a883b21788c0a2e0407706786ae322406b00786a2915404701a80120178112047840602987fe3af801d00dcbae7188dae3739c6500cc292295401f0099ef2011802600c803600187220078016004926e19e97e24bc81ca01e81460db95ee570953e55c812206d404700980320c18012444a2ca0cc86a229482c649b859a0018a86017822e08e81be08a401f00c8a8600980122218b1e00d8722001807601c8642062801e8b0836e09a80467f5891201ec05e19c80161b9819216f867a0e081e24fd40470db81fa00581c605e8d9e6c69d726739d5a05a822640b9c6664890561608045007c0060c189be2d1833e2c789a6007808a2744077004926d00cc19e004803201e86860058076098805e0a3878a687407b00594123fb942101dc3da575403300c805e004828e01d867269540777bc802500cc026005801201d940e00c9ef21b980260058012504867a49b819e28285ce507a0ba4fd8d1e0db8c720afa1a605192f100cc026005801249b93ee00ca0ba4fd4033067868200c4077031819d012d4da53794f21b794f5009caf6004c02601d804a009805e021801101dc026004805e01d96d206340771c180760ac8b4600480262a5805e3b1a04e89c8bb626f8bf611a80ba2aa4077004802601786ee021402f15f84f9004c70600b80763af986a01780262ed87421a998923d78b420049e26001809a06688fe1278d562ca891a2bc807a04f8881026c05e004843601d8ebe61a80262ed802e3d79ee6342801232180061d086a21a998922d084fa060802601791620b8831609382c221d84c20a5407700480b601d86a27ff80ad01dc076004805e10d809101dc706004809a02d863600b80b20098a96017a1d6137818205d818a166807615789ca0ab88de19b8b7e2ca80be2ed81aa8e0854674892721ea40bf15781b216d876249c888102dc02e5a4809a02c80260048a9601780061c1a38202d867e03a89120aa855e0ab825a1c8819e2f3827a07940b7004805e10d802e00180b22a589120bc859902cca96360409b00b80261bb804901fc0b606740770678bce607862500bc75e2a5802e5b28026004807610691aa7f5804901dc706009801202682e2188807e00583fa01d409b1d7809a7c882b264b409b2a5802e5b280128ea805e009867e0b6809a31b9f16039844a1bf89960d2a0f600180fd026c05e01aa0a60b68a9600b96ca004a3aa009867e04580a283d809a0fa844a0d2409b607834901fcebe852992d01dc196014402f2a587e21c1805e009801219f807600b92fa64b96927bc847a014407706780e2171402f01a82da00980120178b423af986a2ed9e260fa402700b802609d87062a5807680e92f901dc09a00bcf1a0178d8a2a5802e1f39d8500bc7061a7802e0768026046402f31b86ae36280260018a9601784fa00b807e14e87da22b9f4e06288c209c8c5a64b402f0178d8a00b9e0a1649d8500bc6ae009800613e805e067812600b888606285f21c1869e915806201786ae009800613e812631b8daa1ac801206786260fe85a224980ce099807646e823501dd8c263198ca63598ce0e7851272e402f01787061ab802600184fa0498c6e2a59fe61a7a456362801200b84228eb80be0b9402f067802e0d39ffe01d402f06786260fe892618182666899a1210b99fd009c70600180122a5819e0178702339802e1a7a45602c92fa18983fa7f980ee018812295980263c6a07e4b089fe24986060999a266348442684402736280122a5805e1089802009a0e693940ef07e80ee00b40b300b80b207e80ef1a79ffe64b40b300b869e915805e36284da0048ce61c080067ff807666c9d2674780ee6f2402f017801200b92c23c6403f74d8dce74c402f00f80121c0819e00b80b207e8706038c87a64b402f00f8706136805e0048ce61c08a96038802e4be887a141850a3af989203c8f15038c006067820217e80e203d993203b908269a824672340f7081819d03bc05604a99322258165038c12a001819e75d9d3e69d90fa64c403f136805e00487022a5819e7f9809a3c68bbe4b0a0e611a820217e803e86a812a1198c9612d908640c818606780b317e820e118409b1c18a96191872101dc00e22e8149004c07688a80767bd801101dc0761be809a01d8eba0178ec6761824a067810204380f6038a1923c68c66124862a02c81ed038cebe2908a360178f0e39d8f8614f8f820a5825232b80ee38289b606e409b01d8eba0178ec67618ebe2908a36092809a03d80e215781de3c380125a4a12e3aa8bd227a815607541df067a1923c684922a7409b1be8077077807686681f20a78a963c7805e03d80e206f855e)) (q (ReplayFast.packedGroup 6 0x68016001803207e8002002819e00d80c274299166f08022139802b01099ad008c02600c83260029bc20019d0a000991600f99e6071802a0088222129802e0134037006802600e80160018032000800a7f483760b88036444804a00a802208884a600b8782013db560e9404b00c802644e803a0dd800600680020b8803644480161d681ca1398072783824226b8daa1e08069006c026017803a1d682ca0018032000819e0129fd27c6913a0dd9c260b8803600682564449c062b881ca17284e601c9c6a09089ae027a2ba122810a382404b06780470309c2500ec19e0369c26005819e036803a001804a0138046742404f06780da0009915012c19e036800a6f0404700987060c9803207e803e010819e03699e601199ad010c12a010830e64c4047009803207281c600180021b984e6062822293f80220f8804a386864900fc12e025403b06780da009800a3d787c60b39a5500dc00a017a3120208295009c0261c1803e0058a6a06780361a281d200c800227e82ea0529ea65278eb22bd9ece83289360b8827e03e97d208f82a6070803900fc01629a819e00d868a017896239587062a6403700580d629a403300d800200c820e082990900cc03200098be085998500dc0622a8835d00cd26e004805e00d803e64b80de2d182b22a89ef25a483061aa80461d587063a7a4e22a28b1e00c4047004800201782e62a2804d00fc03649b8012000805e1c18e9e2a2992e0ac830689794460b9403700f803605484e649b819e07aa0d651180d100fc6aa0374037139926e067992e2d182b27628aa27bc83061a78062032885e8a2821a068400f0b88003003926e003804600f819e0b7800200d8c89000c00e64b8002014813204d4053000804601782de00f8012008800e0199d7e01582fe05f803a02a8b820144057011805e004a25e028813a013c7063a7400f000804600f8066067805e087818a05d843a09482564448c8a2bd841238f8106237800e24c82a22bf826d011c19e00f85c60119af2695805a0019d0a709803e6bc800a6f0869e736808614480221659d06420845e8374047067803e17180466b1869e23b404706785ea68a803e171869e1da9a6500fc4e6000c002002819e017996e66b802a01ba07e66199c611c8006672803e658848692a81f63c6a1e100fcc9a11c850e2f880b212b403764b869e0504003000815a00ac00a0244003056805e01ba07e00180020f3a4aa3398b5e01f812a005802a07e803600f8c9a029804500fc1fa04a9c627599d360588056755815e089902a67b907a15291566e4804e75c403700a81fa005807e04a806e01780020f38b8a2d78ce692a800681f803600f9c627599d363778056755815e089902e67b90161489b92013d0b21548772749403f04a8006326804600f889602240470679c6a70e828a396807500ac01601f812a01b805e00083ce2e28ce692a800681f819e00a9c627599d7674d808e01581ce0579d5640b902a440804620487b23c68e564d84047923831a6e499ee11184b100ac01601f812a0178002339806e92a815a001819e326802a71a8a1270e80560a2807a05b402b01f8c9a017a07e01b80060008ce60f38b8a005812a2d7a4aa083808a225803e00a9da2467907a12e9f02142a3aa6df402b0178002339806e92a9d3e81f9d3262b815a001803e0f38b8a01f801608381a604a8b5e0678e4e39180ae013802a01180624e089c239940af0e4902e40a917e41e8be212e9b7e14290b1022cc9a001816a40b9036440901e337808a00f408f0839c61022c19e3268dce2e79d6d01fc06e0178002339a4aa001a07e002819e6f99bea6e8807e6fb9bd2373808e0058089023c00a0839ba1022c16a053807b40b8e5a0a04003056800a01e80021e09ba101fc00a0019bea22188922259bda20d9bd1000c15a01e848610a8006017a07e06780ae02d9c5a6d09c622f88c9a01f8b8e0238cde46791a2469808a418919640c8c2e30c866a20483ee08c800268a831205b40b736a848602b9b42017a07e7168be210a800671880360e68dca6759c4e089890e07f89b102cd08240586620f940af05680a71e08079023cc9a221889278488362049d4e6e181ae713408b46891961e09c5a828844e6d0407f017a07e067848641a9c3a74c9b7e2e39f0242091961a2844d01ec00a0179c266f0800613e9d0a01ba07e7418dce01e83ce3398b5e739918a143850a8ea9b6d01edd0a2e38dce326842a1219b6e2f881ae0de88122219e12918402b001800a69c993669a802a686406b001800a74299ae6f09ce600acc9a08382ed002c70606784da1ab807a171805e01a86a20218e9e00a89e21ae83367bc8a52002402b2bd86a201f808a017806a0218e9e023813a7bc802a64b408b1ab84da067807a171407f01786a2021806a3a78a8a731808a344800b01e805e01a86a20218e9e26f9cc612f86ae136819e002807e2b88bce84b81aa0848f2a2ac851e6db408b017806a1a880863a78a8a) (ReplayFast.packedGroup 2 0x1803207e8002002819e00580c2742991600a9bc1007c0261cf800e139801a001803207e8002002805e007945274299166f099ae0c48041007c0261d3801d003c02600b8022067800e01140230058036067800e0308021003c01a097800d00dc02e009401b009801a00be442007401b))) (ReplayFast.packedGroup 1 0x829a70a400300080122bd802e000c706001817200040070268003000801a09782e2007808600384e6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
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
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z687:=zu 13 0 [15,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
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
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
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
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  intro h16 h22 h32 h78 h81 h88 h92 h93 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u96 := (R u32 (m.sepC 31 (by decide)) 32)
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
  have good : Claims4 f s25735 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u32 (zu 63 0 [61,47,31] (by decide)) 32),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z971,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z184,(zb 33 2 (by decide)),Z184,Z184⟩,⟨Z1146,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1146,Z1146⟩,⟨Z2022,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2022,Z2022⟩,⟨Z2770,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z359,(m.conC 6 (by decide)),Z359,Z359⟩,⟨Z1327,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,17,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1552 93),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [17,33,63] [] 0 0 (by decide)) u128 128),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 13 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z995,(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),Z995,Z995⟩,⟨Z1880,(zp false [17,51] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2660,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z2660,Z2660⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1173,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z2052,(zp false [5,17,39] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2797,(zp false [39,51,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1385,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1385,Z1385⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z776,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u93 Z1611 93),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u88 88) u128 128),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,bk45.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1014,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1014,Z1014⟩,⟨Z1939,(R (zp false [24,63] [46] 0 1 (by decide)) u128 128),Z1939,Z1939⟩,⟨Z2676,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z285,(zb 48 3 (by decide)),Z285,Z285⟩,⟨(R u32 Z1219 32),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2069,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2069,Z2069⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨Z501,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z501,Z501⟩,⟨(R u32 Z1424 32),(zp true [19,55,61] [] 0 0 (by decide)),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zp true [7,14,59] [] 0 0 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zu 61 1 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u93 Z1076 93),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,(zp false [3,9,17] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨Z2731,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z333,(m.conC 2 (by decide)),Z333,Z333⟩,⟨Z1309,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,51,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [22,61] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1503 93),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z927,(zp true [7,37,55] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1771,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 0 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z982,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z982,Z982⟩,⟨Z1837,(zp false [3,51] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2628,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z188,(zb 35 1 (by decide)),Z188,Z188⟩,⟨Z1150,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1150,Z1150⟩,⟨Z2034,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2034,Z2034⟩,⟨Z2774,(R (R (zp false [27,54,63] [] 0 0 (by decide)) u92 92) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z369,(zb 62 4 (by decide)),Z369,Z369⟩,⟨Z1342,(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),Z1342,Z1342⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,18,33] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨(R u16 Z682 16),(R (zp true [47,62] [16] 0 0 (by decide)) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1572,(zp true [22,59,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z999,(zp true [11,25,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1886,(R (zp false [17,63] [46] 0 1 (by decide)) u128 128),Z1886,Z1886⟩,⟨Z2664,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1192,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z2057,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2057,Z2057⟩,⟨Z2809,(zp false [39,53,54] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,61] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1408 u92 92),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R u16 Z781 16),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1615,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1615,Z1615⟩,⟨bk49.1.1.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨Z88,(zb 22 2 (by decide)),Z88,Z88⟩,⟨Z1031,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z1031,Z1031⟩,⟨Z1959,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1959,Z1959⟩,⟨Z2680,(zp false [24,39,51] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨(R Z294 u78 78),(zb 51 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1258,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1258,Z1258⟩,⟨Z2079,(zp false [5,24,51] [] 0 0 (by decide)),Z2079,Z2079⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z509,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z509,Z509⟩,⟨(R u32 Z1430 32),(R (zp true [21,22,61] [] 0 0 (by decide)) u22 22),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,22,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z166,(zb 26 4 (by decide)),Z166,Z166⟩,⟨(R u93 Z1088 93),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1992,(zp false [3,9,33] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2745,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2745,Z2745⟩⟩,⟨⟨Z340,(m.conC 8 (by decide)),Z340,Z340⟩,⟨Z1315,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2176,(R (zp false [5,57,63] [] 0 0 (by decide)) u128 128),Z2176,Z2176⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨Z559,(zp true [26,61] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u93 Z1514 93),(R (zp true [21,55,62] [] 0 0 (by decide)) u22 22),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z934 u81 81),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1778,(zp true [41,55,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zu 63 0 [62,61,59] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 10 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z986 u81 81),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1859,(zp false [17,20] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨Z2646,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z193,(zb 38 0 (by decide)),Z193,Z193⟩,⟨Z1154,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1154,Z1154⟩,⟨Z2043,(R (zp false [3,54,63] [] 0 0 (by decide)) u128 128),Z2043,Z2043⟩,⟨Z2778,(R (zp false [30,39,63] [] 0 0 (by decide)) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z383,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z383,Z383⟩,⟨Z1353,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1353,Z1353⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk49.2.2.2.1.1⟩,⟨⟨Z696,(zp true [61,62] [32] 0 1 (by decide)),Z696,Z696⟩,⟨(R u32 Z1580 32),(zp true [25,26,59] [] 0 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1003,(zp true [11,26,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1890,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1890,Z1890⟩,⟨Z2668,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u88 88) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z269,(zb 47 1 (by decide)),Z269,Z269⟩,⟨(R Z1196 u88 88),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2061,(R (zp false [5,18,63] [] 0 0 (by decide)) u128 128),Z2061,Z2061⟩,⟨Z2818,(zp false [51,53,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z475,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨(R u32 Z1414 32),(zp true [19,25,59] [] 0 0 (by decide)),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1623 u96 96),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1972,(R (R (zp false [27,63] [40] 1 0 (by decide)) u92 92) u128 128),Z1972,Z1972⟩,⟨bk113.2.2.1.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 53 2 (by decide)),Z320,Z320⟩,⟨Z1284,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2088,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1494 93),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.2.1.1.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z906 u22 22),(zp true [7,22,62] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u88 88) u128 128),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 31 0 (by decide)),Z175,Z175⟩,⟨Z1130,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1996,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1996,Z1996⟩,⟨(R Z2758 u22 22),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z344,(m.conC 0 (by decide)),Z344,Z344⟩,⟨Z1319,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨Z2197,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2197,Z2197⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1518 93),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z957,(zp true [7,55,61] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1784,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,51,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(R u32 (zu 63 0 [62,59,31] (by decide)) 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 5 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z991,(zp true [11,19,26] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1873,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1873,Z1873⟩,⟨Z2651,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u88 88) u128 128),Z2651,Z2651⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 39 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1160,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2048,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z2048,Z2048⟩,⟨Z2783,(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,24,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1007,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1007,Z1007⟩,⟨bk109.1.1.2.1.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2672,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z2672,Z2672⟩⟩,⟨⟨(R Z273 u22 22),(m.conC 10 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u32 Z1206 32),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2065,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2065,Z2065⟩,⟨Z2822,(R (zp false [53,54,63] [] 0 0 (by decide)) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z489,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z489,Z489⟩,⟨(R u32 Z1419 32),(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(zp true [7,14,35] [] 0 0 (by decide)),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk113.1.1.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1981,(R (zp false [54,63] [46] 0 1 (by decide)) u128 128),Z1981,Z1981⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z329,(zb 55 2 (by decide)),Z329,Z329⟩,⟨(R u93 Z1293 93),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2100 u112 112),(R (zp false [5,30,63] [] 0 0 (by decide)) u128 128),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,35] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1498 93),(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z922,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z922,Z922⟩,⟨Z1755,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z180,(zb 31 5 (by decide)),Z180,Z180⟩,⟨(R Z1142 u88 88),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2017,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨Z2763,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z2763,Z2763⟩⟩,⟨⟨Z349,(m.conC 7 (by decide)),Z349,Z349⟩,⟨Z1323,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1323,Z1323⟩,⟨Z2202,(zp false [9,17,24] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [37,55] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u32 Z1535 32),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2328 109),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u92 92) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨Z967,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z967,Z967⟩,⟨Z1807,(zp true [55,59,61] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zu 63 0 [61,59,55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u32 (zu 63 0 [59,55,31] (by decide)) 32),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z972,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z972,Z972⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u88 88) u128 128),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z185,(zb 33 4 (by decide)),Z185,Z185⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2025,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2025,Z2025⟩,⟨Z2771,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u92 92) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z363,(zb 62 1 (by decide)),Z363,Z363⟩,⟨Z1330,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨bk43.2.1.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 55 1 [54,53,51,63,39] (by decide)) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1554 93),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 13 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z996,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),Z996,Z996⟩,⟨Z1882,(zp false [17,54] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2661,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1187,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z2053,(zp false [5,17,51] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2802,(zp false [39,51,54] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1401,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1401,Z1401⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1612 93),(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,bk109.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1018,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z1018,Z1018⟩,⟨Z1943,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1943,Z1943⟩,⟨Z2677,(zp false [24,33,51] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z286,(zb 48 4 (by decide)),Z286,Z286⟩,⟨(R u32 Z1221 32),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2072,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u88 88) u128 128),Z2072,Z2072⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 Z1425 32),(zp true [19,59,61] [] 0 0 (by decide)),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 (R u16 Z1644 16) 32),(zp true [37,38,55] [] 0 0 (by decide)),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [18,39,63] [] 0 0 (by decide)) u128 128),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 26 0 (by decide)),Z139,Z139⟩,⟨(R u93 Z1077 93),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1988,(zp false [3,9,20] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2734,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z334,(zb 59 0 (by decide)),Z334,Z334⟩,⟨Z1310,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,51,63] [] 0 0 (by decide)) u128 128),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1506 93),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u88 88) u128 128),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R Z930 u81 81),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1772,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.2.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z983 u81 81),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1849,(zp false [6,17] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2637,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z2637,Z2637⟩⟩,⟨⟨Z190,(zb 35 2 (by decide)),Z190,Z190⟩,⟨Z1151,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),Z1151,Z1151⟩,⟨Z2035,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z2035,Z2035⟩,⟨Z2775,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u92 92) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z370 16),(zb 62 5 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1343,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1343,Z1343⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,18,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨(R u16 Z683 16),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1577 32),(zp true [22,59,62] [] 0 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,54,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1000,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1000,Z1000⟩,⟨Z1887,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1887,Z1887⟩,⟨Z2665,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z244,(zb 42 4 (by decide)),Z244,Z244⟩,⟨Z1193,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2058,(zp false [5,18,29] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2815,(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1409 u92 92),(zp true [19,22,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2241 107),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u92 92) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1616,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1616,Z1616⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 22 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z1962,Z1962⟩,⟨Z2681,(R (zp false [24,39,63] [] 0 0 (by decide)) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u78 78),(zb 51 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1276 u29 29),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2081,(zp false [5,24,57] [] 0 0 (by decide)),Z2081,Z2081⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 Z1431 32),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨bk107.2.2.1.1.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [18,54,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z167,(zb 26 5 (by decide)),Z167,Z167⟩,⟨(R Z1091 u81 81),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1993,(zp false [3,9,53] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2748,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2748,Z2748⟩⟩,⟨⟨Z341,(zb 59 3 (by decide)),Z341,Z341⟩,⟨Z1316,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2177,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u88 88) u128 128),Z2177,Z2177⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨Z565,(zp true [35,37] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u93 Z1515 93),(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk109.2.1.1.1.2,(zp false [17,24,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z936,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1780,(zp true [41,61,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zu 63 0 [62,61,55] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 3 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z988 u81 81),(zp true [11,14,19] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1863,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1863,Z1863⟩,⟨Z2647,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z194,(zb 38 3 (by decide)),Z194,Z194⟩,⟨Z1155,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Z1155,Z1155⟩,⟨Z2044,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2044,Z2044⟩,⟨Z2779,(R (zp false [30,53,63] [] 0 0 (by decide)) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z386,(zp true [7,14] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R Z1354 u92 92),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z724,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u32 Z1581 32),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨bk109.2.1.2.1.2,(zp false [18,20,51] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1004,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1004,Z1004⟩,⟨bk45.1.1.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2669,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u88 88) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z270 u22 22),(zb 47 2 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1197 u88 88),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2062,(zp false [5,20,33] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2819,(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z478,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z478,Z478⟩,⟨Z1415,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1415,Z1415⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp true [35,37,55] [] 0 0 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1973,(R (R (zp false [27,63] [46] 0 1 (by decide)) u92 92) u128 128),Z1973,Z1973⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [24,53,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z321,(zb 53 4 (by decide)),Z321,Z321⟩,⟨(R u93 Z1286 93),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2091,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2091,Z2091⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1495 93),(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z908 u22 22),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1731,(zp true [38,41,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨Z176,(zb 31 1 (by decide)),Z176,Z176⟩,⟨Z1138,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1138,Z1138⟩,⟨Z2003,(zp false [3,17,51] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R Z2759 u22 22),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u92 92) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z345,(m.conC 1 (by decide)),Z345,Z345⟩,⟨Z1320,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1320,Z1320⟩,⟨Z2199,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z2199,Z2199⟩,(zl 55 0 [54,53,51,63,23] (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [35,61] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1519,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z958,(zp true [7,59,61] [] 0 0 (by decide)),Z958,Z958⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zu 63 0 [62,55,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 5 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z992,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1876,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1876,Z1876⟩,⟨Z2653,(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z2653,Z2653⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1161,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2049,(R (zp false [5,9,63] [] 0 0 (by decide)) u128 128),Z2049,Z2049⟩,⟨Z2787,(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1381,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,bk45.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 19 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1008,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.2,(zp false [24,39] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2673,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2673,Z2673⟩⟩,⟨⟨Z276,(zb 48 0 (by decide)),Z276,Z276⟩,⟨(R u32 Z1209 32),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2066,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z2066,Z2066⟩,⟨Z2823,(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),Z2823,Z2823⟩⟩,⟨⟨Z495,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z495,Z495⟩,⟨(R u32 Z1420 32),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,57,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R u16 Z792 16),(zp true [7,14,37] [] 0 0 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1067 u22 22) u29 29),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1983,(R (zp false [57,63] [40] 1 0 (by decide)) u128 128),Z1983,Z1983⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z330,(zb 55 3 (by decide)),Z330,Z330⟩,⟨(R u93 Z1299 93),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2101 u112 112),(zp false [5,33,54] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [22,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1499 93),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z923,(zp true [7,35,55] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1756,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z181,(m.conC 11 (by decide)),Z181,Z181⟩,⟨(R Z1143 u88 88),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2018,(zp false [3,18,51] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2764,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u92 92) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z352,(zb 61 2 (by decide)),Z352,Z352⟩,⟨Z1324,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2203,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [37,61] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1538,(zp true [22,41,55] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨Z2329,(zp false [17,29,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z968,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨bk107.1.1.2.1.2.2,(zp true [55,59,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zu 63 0 [61,59,47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u32 (zu 63 0 [59,47,31] (by decide)) 32),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z979,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zb 33 5 (by decide)),Z186,Z186⟩,⟨Z1148,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1148,Z1148⟩,⟨Z2026,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u88 88) u128 128),Z2026,Z2026⟩,⟨Z2772,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u92 92) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z364 16),(zb 62 2 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1333,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1333,Z1333⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1563,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z1563,Z1563⟩,⟨bk45.2.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z997,(zp true [11,22,26] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1884,(zp false [17,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2662,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z2662,Z2662⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1190,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2054,(R (zp false [5,17,63] [] 0 0 (by decide)) u128 128),Z2054,Z2054⟩,⟨Z2805,(zp false [39,51,57] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1403,(zp true [14,55,61] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1613 93),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2456,(zp false [18,24,39] [] 0 0 (by decide)),Z2456,Z2456⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1019,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1019,Z1019⟩,⟨Z1955,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2678,(zp false [24,33,57] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z289,(zb 48 5 (by decide)),Z289,Z289⟩,⟨(R Z1224 u22 22),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2076,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2076,Z2076⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1426 32),(zp true [19,61,62] [] 0 0 (by decide)),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u32 (R u16 Z1645 16) 32),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨Z2522,(zp false [18,51,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z141,(zb 26 2 (by decide)),Z141,Z141⟩,⟨(R u93 Z1082 93),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1990,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z1990,Z1990⟩,⟨Z2736,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z335,(zb 59 1 (by decide)),Z335,Z335⟩,⟨Z1311,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,53,63] [] 0 0 (by decide)) u128 128),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1507 93),(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z931 u81 81),(zp true [7,38,55] [] 0 0 (by decide)),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1774,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z984 u81 81),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1853,(R (zp false [9,63] [46] 0 1 (by decide)) u128 128),Z1853,Z1853⟩,⟨Z2639,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z2639,Z2639⟩⟩,⟨⟨Z191,(zb 37 0 (by decide)),Z191,Z191⟩,⟨Z1152,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u78 78),Z1152,Z1152⟩,⟨Z2038,(R (zp false [3,30,63] [] 0 0 (by decide)) u128 128),Z2038,Z2038⟩,⟨Z2776,(R (zp false [29,54,63] [] 0 0 (by decide)) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,11] [32] 0 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1350,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1350,Z1350⟩,⟨(R u43 Z2225 43),(R (zp false [9,20,63] [] 0 0 (by decide)) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨(R u16 Z685 16),(zp true [59,61] [32] 0 1 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u32 Z1578 32),(zp true [22,61,62] [] 0 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk45.2.2.1.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1001,(zp true [11,25,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1888,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1888,Z1888⟩,⟨Z2666,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u88 88) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z247,(m.conC 4 (by decide)),Z247,Z247⟩,⟨Z1194,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1194,Z1194⟩,⟨Z2059,(zp false [5,18,33] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2816,(R (zp false [39,54,63] [] 0 0 (by decide)) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z455,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨(R Z1410 u92 92),(zp true [19,22,61] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,(zp false [9,29,30] [] 0 0 (by decide)),Z2242,Z2242⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1617,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 22 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1964,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1964,Z1964⟩,⟨bk49.2.1.2.2.2.2,(zp false [24,51,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 51 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1279 u29 29),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2082,(R (zp false [5,24,63] [] 0 0 (by decide)) u128 128),Z2082,Z2082⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [14,47] [32] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1432 32),(R (zp true [21,25,61] [] 0 0 (by decide)) u22 22),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨bk45.1.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨Z883,(zp true [7,22,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.1,(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 29 2 (by decide)),Z172,Z172⟩,⟨Z1126,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z1994,(zp false [3,17,18] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R Z2756 u22 22),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u92 92) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z342,(zb 59 4 (by decide)),Z342,Z342⟩,⟨Z1317,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2178,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),Z2178,Z2178⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨Z593,(zp true [35,38] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R u93 Z1516 93),(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z941,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z941,Z941⟩,⟨Z1781,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨Z2575,(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),Z2575,Z2575⟩,(zu 63 0 [62,61,47] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 5 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z989,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z989,Z989⟩,⟨Z1866,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1866,Z1866⟩,⟨Z2648,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1158,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2046,(zp false [5,9,17] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2780,(R (zp false [30,57,63] [] 0 0 (by decide)) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z392,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),Z392,Z392⟩,⟨(R Z1355 u92 92),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u88 88) u128 128),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z750,(zp true [7,11,14] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u32 Z1582 32),(zp true [25,35,59] [] 0 0 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1005,(zp true [11,35,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.1.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2670,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u88 88) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z271 u22 22),(zb 47 3 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1198 u88 88),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2063,(zp false [5,20,51] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2820,(R (zp false [51,54,63] [] 0 0 (by decide)) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z480,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z480,Z480⟩,⟨Z1417,(zp true [19,26,59] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,33,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 Z1630 32),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1063 u22 22) u29 29),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1975,(R (zp false [30,63] [40] 1 0 (by decide)) u128 128),Z1975,Z1975⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,54,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z323,(zb 53 5 (by decide)),Z323,Z323⟩,⟨(R u93 Z1287 93),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2094,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2094,Z2094⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u93 Z1496 93),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z920,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z920,Z920⟩,⟨Z1742,(zp true [38,41,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,24,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z178,(zb 31 2 (by decide)),Z178,Z178⟩,⟨Z1139,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z2006,(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),Z2006,Z2006⟩,⟨(R Z2760 u22 22),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z346,(zb 61 0 (by decide)),Z346,Z346⟩,⟨Z1321,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1321,Z1321⟩,⟨Z2200,(R (zp false [6,29,63] [] 0 0 (by decide)) u128 128),Z2200,Z2200⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [37,38] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u32 Z1531 32),(zp true [22,38,41] [] 0 0 (by decide)),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z959,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(R u32 (zu 63 0 [62,55,31] (by decide)) 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 6 4 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z993,(zp true [11,19,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1877,(zp false [17,39] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨Z2654,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u88 88) u128 128),Z2654,Z2654⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 41 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1164,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2050,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2050,Z2050⟩,⟨Z2795,(R (zp false [33,54,63] [] 0 0 (by decide)) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [11,22] [32] 0 1 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1382,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1382,Z1382⟩,⟨bk107.1.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1609 93),(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,bk45.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1009,(zp true [11,41,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk109.1.1.2.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2674,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z277,(zb 48 1 (by decide)),Z277,Z277⟩,⟨(R u32 Z1210 32),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2067,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2067,Z2067⟩,⟨Z2827,(R (zp false [54,57,63] [] 0 0 (by decide)) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z499,(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),Z499,Z499⟩,⟨Z1421,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z1421,Z1421⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk113.1.2.1.1.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 25 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1068 u29 29),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1984,(R (zp false [57,63] [46] 0 1 (by decide)) u128 128),Z1984,Z1984⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z331,(m.conC 9 (by decide)),Z331,Z331⟩,⟨(R Z1304 u81 81),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,33,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1500 93),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z924,(zp true [7,37,38] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1768,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z182,(zb 33 0 (by decide)),Z182,Z182⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2020,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2020,Z2020⟩,⟨Z2768,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z353,(zb 61 4 (by decide)),Z353,Z353⟩,⟨Z1325,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2204,(zp false [9,17,29] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z618,(zp true [37,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R (R Z1544 u22 22) u29 29),(zp true [22,41,62] [] 0 0 (by decide)),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z969,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨bk107.1.1.2.2.1.2,(zp true [55,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(R u32 (zu 63 0 [61,59,31] (by decide)) 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u32 (zu 63 0 [55,47,31] (by decide)) 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1833,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 34 5 (by decide)),Z187,Z187⟩,⟨Z1149,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1149,Z1149⟩,⟨Z2032,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2032,Z2032⟩,⟨Z2773,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 3 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1339,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1339,Z1339⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp true [22,55,61] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z998,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z998,Z998⟩,⟨Z1885,(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),Z1885,Z1885⟩,⟨Z2663,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u88 88) u128 128),Z2663,Z2663⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1191,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z2055,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z2055,Z2055⟩,⟨Z2807,(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1407 u92 92),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1614 93),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,24,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨Z87,(zb 22 0 (by decide)),Z87,Z87⟩,⟨Z1025,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1956,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2679,(R (zp false [24,33,63] [] 0 0 (by decide)) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z292,(zb 51 0 (by decide)),Z292,Z292⟩,⟨Z1254,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2078,(zp false [5,24,39] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1428,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),Z1428,Z1428⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u32 Z1647 32),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z160,(zb 26 3 (by decide)),Z160,Z160⟩,⟨(R u93 Z1083 93),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1991,(zp false [3,9,30] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2737,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z2737,Z2737⟩⟩,⟨⟨Z336,(zb 59 2 (by decide)),Z336,Z336⟩,⟨Z1313,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2155,(R (zp false [5,54,63] [] 0 0 (by decide)) u128 128),Z2155,Z2155⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1513 93),(R (zp true [21,55,61] [] 0 0 (by decide)) u22 22),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk109.2.1.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z933 u81 81),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1775,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.2.1.1.1.1,(zp false [20,33,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z985 u81 81),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1858,(zp false [17,18] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2645,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z2645,Z2645⟩⟩,⟨⟨Z192,(zb 37 1 (by decide)),Z192,Z192⟩,⟨Z1153,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1153,Z1153⟩,⟨Z2041,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),Z2041,Z2041⟩,⟨Z2777,(R (zp false [30,33,63] [] 0 0 (by decide)) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z380,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z380,Z380⟩,⟨Z1352,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1352,Z1352⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u16 Z687 16),(zp true [59,62] [32] 0 1 (by decide)),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u32 Z1579 32),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1002,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1002,Z1002⟩,⟨Z1889,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1889,Z1889⟩,⟨Z2667,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z268 u22 22),(zb 47 0 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1195 u88 88),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2060,(zp false [5,18,51] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2817,(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z459,(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78),Z459,Z459⟩,⟨(R Z1411 u92 92),(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1618,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1618,Z1618⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 22 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z1038 u88 88),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1965,Z1965⟩,⟨bk49.2.2.1.2.1,(zp false [24,51,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z300,(zb 53 0 (by decide)),Z300,Z300⟩,⟨(R u93 Z1281 93),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2085,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2085,Z2085⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z512,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.1.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z898,(zp true [7,22,61] [] 0 0 (by decide)),Z898,Z898⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [37,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z173,(m.conC 5 (by decide)),Z173,Z173⟩,⟨Z1129,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z1995,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1995,Z1995⟩,⟨(R Z2757 u22 22),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z343,(zb 59 5 (by decide)),Z343,Z343⟩,⟨Z1318,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨Z2180,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2180,Z2180⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z606,(zp true [35,41] [32] 0 1 (by decide)),Z606,Z606⟩,⟨(R u93 Z1517 93),(R (zp true [21,61,62] [] 0 0 (by decide)) u22 22),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z954,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z954,Z954⟩,⟨Z1782,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(R u32 (zu 63 0 [62,61,31] (by decide)) 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 5 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z990,(zp true [11,19,25] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1869,(zp false [17,24] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2650,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u88 88) u128 128),Z2650,Z2650⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1159,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2047,(zp false [5,9,18] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2781,(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1359 u92 92),(zp true [14,37,55] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z764,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z764,Z764⟩,⟨Z1589,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1006,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1006,Z1006⟩,⟨bk109.1.1.2.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2671,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2671,Z2671⟩⟩,⟨⟨(R Z272 u22 22),(zb 47 4 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1199 u88 88),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2064,(R (zp false [5,20,63] [] 0 0 (by decide)) u128 128),Z2064,Z2064⟩,⟨Z2821,(R (zp false [51,57,63] [] 0 0 (by decide)) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z488,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z488,Z488⟩,⟨(R u32 Z1418 32),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R u16 Z790 16),(zp true [7,14,19] [] 0 0 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1064 u22 22) u29 29),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1976,(R (zp false [33,63] [46] 0 1 (by decide)) u128 128),Z1976,Z1976⟩,⟨bk113.2.2.2.1.1,(R (zp false [24,54,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z328,(zb 54 5 (by decide)),Z328,Z328⟩,⟨(R u93 Z1292 93),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2096 u112 112),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u92 92) u128 128),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [22,26] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1497 93),(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z921,(zp true [7,35,37] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1754,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,24,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z179,(zb 31 3 (by decide)),Z179,Z179⟩,⟨Z1141,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z2015,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2015,Z2015⟩,⟨Z2762,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z2762,Z2762⟩⟩,⟨⟨Z347,(zb 61 1 (by decide)),Z347,Z347⟩,⟨Z1322,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1322,Z1322⟩,⟨Z2201,(R (zp false [6,53,63] [] 0 0 (by decide)) u128 128),Z2201,Z2201⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u32 Z1532 32),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z960,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [20,57,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(R u32 (zu 63 0 [62,47,31] (by decide)) 32)⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 9 0 (by decide)),Z35,Z35⟩,⟨Z994,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z994,Z994⟩,⟨Z1879,(zp false [17,39] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨Z2659,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2659,Z2659⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 41 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1167,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),Z1167,Z1167⟩,⟨Z2051,(zp false [5,17,29] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2796,(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [11,26] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1383,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1383,Z1383⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1610 93),(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,bk45.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1011,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1011,Z1011⟩,⟨bk109.1.2.1.1.1,(R (zp false [24,63] [40] 1 0 (by decide)) u128 128),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2675,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z283,(zb 48 2 (by decide)),Z283,Z283⟩,⟨(R u32 Z1218 32),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2068,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2068,Z2068⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z500,(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),Z500,Z500⟩,⟨Z1422,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1422,Z1422⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(zp true [7,14,55] [] 0 0 (by decide)),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp true [35,61,62] [] 0 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [18,33,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 25 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u93 Z1070 93),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1986,(R (zp false [3,5,63] [] 0 0 (by decide)) u128 128),Z1986,Z1986⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z332,(zb 55 4 (by decide)),Z332,Z332⟩,⟨Z1307,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,39,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,55] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1501 93),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z926,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z926,Z926⟩,⟨Z1769,(zp true [38,55,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z183,(zb 33 1 (by decide)),Z183,Z183⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2021,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2021,Z2021⟩,⟨Z2769,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z356,(zb 62 0 (by decide)),Z356,Z356⟩,⟨Z1326,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2205,(zp false [9,17,33] [] 0 0 (by decide)),Z2205,Z2205⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1550 93),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk45.2.2.1.1.1,(zp false [17,33,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z970,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨bk107.1.1.2.2.1.1,(zp true [59,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(R u32 (zu 63 0 [61,55,31] (by decide)) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
