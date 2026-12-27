import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131065) (lf 950367284923760682) (lf 57349)) (node (lf 29140078370853) (lf 1080953530968047640) (lf 101165807665208) (lf 29140078370853)) (node (lf 136351858475160) (lf 1116976278524985368) (lf 136351858475160) (lf 136351858475160)) (node (lf 14564368537) (lf 9372062976718496792620) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605869319544422404) (lf 3293443) (lf 6789140484234552836104) (lf 79791760605869319544422404)) (node (lf 8633913991695749628042) (lf 100066497396790) (lf 1071946878650122276) (lf 8633913991695749628042)) (node (lf 140200551866527) (lf 1116976278794076184) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852564517) (lf 1144026463994478644) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3391803) (lf 6493920524759159963662) (lf 44533509398537)) (node (lf 8781505959783715651750) (lf 1144046259834699888) (lf 1098975073886765104) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 9371873817837565493278) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 918844280247222336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330428896601853558792) (lf 3162479) (lf 765693304540315668) (lf 10330428896601853558792)) (node (lf 64325524332597) (lf 7822239221555506102288) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434513) (lf 1080977167783411752) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194609) (lf 9371900865823608832078) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1335431) (lf 1121530463204868280) (lf 116012436029500) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 900827138461597726) (lf 1044949473497514064) (lf 88859811084653856798556166)) (node (lf 102816351084699) (lf 8855220865286147522584) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 837765192497971246) (lf 2056395) (lf 2056395))) (node (node (lf 1269899) (lf 3522833) (lf 8781397851398063046664) (lf 1269899)) (node (lf 130303739125925) (lf 107214866972730) (lf 8560081975002093977638) (lf 130303739125925)) (node (lf 35738222010417) (lf 774706001621647390) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927719) (lf 9150422830154240180278) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805715081) (lf 3260741) (lf 738668408241160206) (lf 10805715081)) (node (lf 62126769446957) (lf 7600743184681767469072) (lf 9002839868166017318962) (lf 62126769446957)) (node (lf 13893214411) (lf 918828887084204072) (lf 13893214411) (lf 13893214411)) (node (lf 8855504637150434525356) (lf 113258019799104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 9002893894868871446548) (lf 7969822186296669536392)) (node (lf 105015777091763) (lf 1143993478645547024) (lf 105015777091763) (lf 105015777091763)) (node (lf 16174948497) (lf 7527055302971760164908) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 1144050653250683000) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 11074084997) (lf 8389500989) (lf 6051171642093026263048) (lf 11074084997)) (node (lf 31339370061863) (lf 10939170856) (lf 6494019616045590200356) (lf 31339370061863)) (node (lf 68723570810925) (lf 7379535382582227583000) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 9371873826633658515502) (lf 843877) (lf 843877))) (node (node (lf 1679505) (lf 3227941) (lf 7674647250169005228040) (lf 1679505)) (node (lf 61026184060943) (lf 13087244352) (lf 7010555475006696325162) (lf 61026184060943)) (node (lf 125907840344261) (lf 1116979577059967006) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 8855364996966898057270) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 828740400788733966) (lf 7748434236364146507923)) (node (lf 131953275027600) (lf 837748699420753936) (lf 8781505964177399201848) (lf 131953275027600)) (node (lf 13758980293) (lf 136347495333928) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735783) (lf 918844283468480584) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269909) (lf 107212047908880) (lf 91270203015206) (lf 1269909)) (node (lf 9076653869361651925158) (lf 9150512881256066826256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109332) (lf 7527109346167288709164) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 116008006680590) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 140204243271870) (lf 747685508200841224) (lf 10134610055)) (node (lf 1400875) (lf 107214061666350) (lf 801730897652367396) (lf 1400875)) (node (lf 34638576148527) (lf 900803496679899160) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 1116994970222805044) (lf 1990891) (lf 1990891))) (node (node (lf 113810124955787) (lf 3178801) (lf 1098953083654209544) (lf 113810124955787)) (node (lf 97318524477583) (lf 1144026468625399884) (lf 8707718980185845383210) (lf 97318524477583)) (node (lf 8486430125394151096454) (lf 927828389891932190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621449416) (lf 9371846811632964010042) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 2080579607) (lf 3318163) (lf 801728704534691860) (lf 2080579607)) (node (lf 1089973376620322978) (lf 774698309066784784) (lf 1071971067906097212) (lf 1089973376620322978)) (node (lf 131405666967751) (lf 116553870213160) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372022478413690945710) (lf 9150512914241415659596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 855771350710796430) (lf 107212048400400) (lf 96767761154096) (lf 855771350710796430)) (node (lf 35737953542169) (lf 711652308303462424) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023635) (lf 9371846803936382615596) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 129756533358700) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 90119) (lf 136905775554793) (lf 1071972721200316458) (lf 90119)) (node (lf 88255274378863047984037892) (lf 107212585271320) (lf 1062950677867495480) (lf 88255274378863047984037892)) (node (lf 34638710399027) (lf 6862963498122637312024) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885001) (lf 918829986595897390) (lf 16711885001) (lf 16711885001))) (node (node (lf 110511187435657) (lf 3547567) (lf 7674584199774221926408) (lf 110511187435657)) (node (lf 59926672416811) (lf 1080971125167358006) (lf 8707745998485074772004) (lf 59926672416811)) (node (lf 140200551768223) (lf 783713199668396062) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241477) (lf 1144027563506122804) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023082331250702) (lf 3162431) (lf 792721504877281294) (lf 1225023082331250702)) (node (lf 8781505959233624260750) (lf 1144050657881211000) (lf 8560172052492199690288) (lf 8781505959233624260750)) (node (lf 128107668971721) (lf 9371900839435329765406) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824881924623630630956) (lf 1117002666804314176) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10330573028832560988168) (lf 3342703) (lf 792714902304587796) (lf 10330573028832560988168)) (node (lf 33538661720085) (lf 7600896307069098344464) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843385361) (lf 1144030862041055272) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 1117005965608026190) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597579) (lf 17114816755) (lf 1044951124778221630) (lf 1597579)) (node (lf 127005875364007) (lf 954852741804097566) (lf 1099005863165591656) (lf 127005875364007)) (node (lf 1126004372998078618) (lf 83567179104280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 900815587818078254) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3408153) (lf 7674611221371986198536) (lf 11476787339)) (node (lf 15906218149) (lf 109962102112320) (lf 8707691956389057855526) (lf 15906218149)) (node (lf 11806208975238779568176) (lf 774706005648179230) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 918834384642506806) (lf 15638257831) (lf 15638257831))) (node (node (lf 14027071633) (lf 3408201) (lf 7010510423617259749390) (lf 14027071633)) (node (lf 62125695639569) (lf 684626316519211024) (lf 1098976173398392882) (lf 62125695639569)) (node (lf 8634004080183119200394) (lf 1116987273641295912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 116556554731584) (lf 1957999) (lf 1957999))) (node (node (lf 3959644171) (lf 684626312694005776) (lf 801730904363253796) (lf 3959644171)) (node (lf 105015777091751) (lf 8855337954478412857360) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 9150368781461153497132) (lf 1745107) (lf 1745107)) (node (lf 1085498367650955440) (lf 828737103797354504) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1613957) (lf 114852565098911132447113276) (lf 639585917903945736) (lf 1613957)) (node (lf 57728185999399) (lf 113262784528424) (lf 7674611236765148987428) (lf 57728185999399)) (node (lf 11658900736126696718380) (lf 837753101896597528) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 942183) (lf 9372026949020989390894) (lf 942183) (lf 942183))) (node (node (lf 1679533) (lf 3162407) (lf 7231952413996934955016) (lf 1679533)) (node (lf 34637770743823) (lf 927851487487967304) (lf 8707655929791062081578) (lf 34637770743823)) (node (lf 7822338331541218279556) (lf 819741997895434270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803303) (lf 1116992771468492854) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46730922074117) (lf 3424597) (lf 882783596854083598) (lf 46730922074117)) (node (lf 32439284424723) (lf 954842291477217296) (lf 8707800052675719594040) (lf 32439284424723)) (node (lf 15906480325) (lf 1116992771199516712) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735727) (lf 9371873840927309676616) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551960965571011592206) (lf 927820693310562320) (lf 1098969579281874982) (lf 10551960965571011592206)) (node (lf 9076653868811560468630) (lf 9150539902853831098384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 837764097012875308) (lf 974937) (lf 974937)) (node (lf 66528305913909) (lf 950352989795991572) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13356032135) (lf 8523849793) (lf 828750301493657608) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 102265520603188) (lf 828752495416639524) (lf 90068884532266470469812234)) (node (lf 69823216705583) (lf 9150503878454858579992) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990819) (lf 113254932676660) (lf 1990819) (lf 1990819))) (node (node (lf 113811198697607) (lf 3162419) (lf 7674728314962298044424) (lf 113811198697607)) (node (lf 131403519221903) (lf 113262784905294) (lf 6789203556619568693296) (lf 131403519221903)) (node (lf 57729259970569) (lf 86869740617758) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 8855364999165921312826) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 3309923) (lf 1044923084413141012) (lf 10671562903)) (node (lf 33538930286643) (lf 7379481334988652527632) (lf 1071986461069115452) (lf 33538930286643)) (node (lf 131405532684431) (lf 139646432968744) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 9150539935839179931724) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805780625) (lf 878288798956634136) (lf 1044931881311469616) (lf 10805780625)) (node (lf 66524279119897) (lf 9150296712871999160344) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023575) (lf 9371864818334892130348) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 116009483075620) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641238713) (lf 950367285326413872) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 107212987236382) (lf 107762877497404) (lf 125355869642914)) (node (lf 67624059232299) (lf 8855211858086892765208) (lf 67624059232299) (lf 67624059232299)) (node (lf 761883) (lf 1116988373152989230) (lf 761883) (lf 761883))) (node (node (lf 900803497552822404) (lf 3293449) (lf 6272640657369000624136) (lf 900803497552822404)) (node (lf 33538393350181) (lf 107214866481210) (lf 8781695104366632828964) (lf 33538393350181)) (node (lf 1144019321196232862) (lf 900806791724859422) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15906676901) (lf 1117024657037197364) (lf 15906676901) (lf 15906676901))) (node (node (lf 10805715087) (lf 3375425) (lf 882793497424855054) (lf 10805715087)) (node (lf 26941189333009) (lf 6346364587667236257808) (lf 8781587024572645507120) (lf 26941189333009)) (node (lf 8560262142083443769540) (lf 1116979577328959518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873069) (lf 954875276826345536) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88520954912905) (lf 3309941) (lf 8781451901190661357588) (lf 88520954912905)) (node (lf 93091568025198314593337364) (lf 837748703850086416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 136347764326440) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107185) (lf 1080980467123880020) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1089541) (lf 16846250171) (lf 1062965523690389572) (lf 1089541)) (node (lf 1035927981531652258) (lf 1116999920575774750) (lf 6567788577942053109796) (lf 1035927981531652258)) (node (lf 35738222026797) (lf 1116976278525083672) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 1116988373153087534) (lf 1040479) (lf 1040479))) (node (node (lf 1187979) (lf 3359007) (lf 792708305234821128) (lf 1187979)) (node (lf 34637904994347) (lf 112163272884288) (lf 1062940778772791334) (lf 34637904994347)) (node (lf 1663171) (lf 783713200876404766) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1116992771199598646) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844690577) (lf 3375437) (lf 792711603769704462) (lf 114910844690577)) (node (lf 91882494582086001678942224) (lf 711647910256951312) (lf 882806686598266936) (lf 91882494582086001678942224)) (node (lf 59929625468997) (lf 837765192095219752) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438094895) (lf 1144046255204073536) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1532059) (lf 79169333821456) (lf 936838893184614436) (lf 1532059)) (node (lf 135802102669479) (lf 7600977371862391160848) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 94562295382060) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 950373879711924232) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1105927) (lf 115457101795695841518534718) (lf 6051198663690790535176) (lf 1105927)) (node (lf 57727649128485) (lf 1080971124496269356) (lf 792723698397610020) (lf 57727649128485)) (node (lf 35738356244511) (lf 927825091357048856) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 100059853537332) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3309863) (lf 8781478916191355863048) (lf 25840603766799)) (node (lf 61027123585063) (lf 109964250021960) (lf 7010591503803715354666) (lf 61027123585063)) (node (lf 1630279) (lf 837756396404949022) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 927843783054721082) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182981059645284720644) (lf 3359063) (lf 8781505941087655018510) (lf 10182981059645284720644)) (node (lf 92487031301390908245950482) (lf 1143993478645350416) (lf 936853181466918972) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 900822184887795752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 9150666034429723279432) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86441664369572064459407374) (lf 1080953530431176720) (lf 93469226270762) (lf 86441664369572064459407374)) (node (lf 31339772813337) (lf 1080943083728535568) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 954857684640202796) (lf 974919) (lf 974919)) (node (lf 136905641320661) (lf 116009483894820) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 40133315338247) (lf 8389599345) (lf 936836692550746120) (lf 40133315338247)) (node (lf 129204361732267) (lf 113260637044788) (lf 8560118002699601379364) (lf 129204361732267)) (node (lf 69823216672799) (lf 9150512885654113337368) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 8322023476) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600842263877932630150) (lf 3309875) (lf 8560226073697495678984) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 1117009268907638868) (lf 8560118009296671146032) (lf 105015105904783)) (node (lf 99135754527527676485877768) (lf 9371846796239801221150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 8855392020763685584954) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3228009) (lf 6567779561946705330196) (lf 12282159251)) (node (lf 33538661834789) (lf 783705508321542160) (lf 8560226103384309628990) (lf 33538661834789)) (node (lf 1071971074416623758) (lf 1117002666804314152) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856913457) (lf 1080976069077368908) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 319523) (lf 89620398637080) (lf 828760198708920370) (lf 319523)) (node (lf 66524279021593) (lf 783709901133512728) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 9371873825534146887724) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 950356289538883622) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335429) (lf 1121531563521933496) (lf 116010422599730) (lf 1335429)) (node (lf 1368103) (lf 878304192522305566) (lf 130852622024764) (lf 1368103)) (node (lf 105015911276699) (lf 783709901536215064) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 819750793988456494) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885804043) (lf 3375377) (lf 7010510420318724866056) (lf 2885804043)) (node (lf 97318390292645) (lf 1080966176089964602) (lf 8560054953404329705510) (lf 97318390292645)) (node (lf 4362592317) (lf 86869740421150) (lf 4362592317) (lf 4362592317)) (node (lf 9003074085041038983332) (lf 1144050653250650164) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97316511015049) (lf 3547567) (lf 1098966279539032078) (lf 97316511015049)) (node (lf 35737416605737) (lf 6862873421732043227152) (lf 8781713125362212110384) (lf 35737416605737)) (node (lf 8560262142083443769480) (lf 94561490010152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057627309) (lf 1144026463994478656) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715631349897) (lf 3473785) (lf 9002839851673342902292) (lf 101715631349897)) (node (lf 34638441930791) (lf 954842291477413904) (lf 34638441930791) (lf 34638441930791)) (node (lf 16174948557) (lf 6715398563727063498796) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 1144030862041382996) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630683653) (lf 68727732019261) (lf 1071984268823871592) (lf 4630683653)) (node (lf 26940786663461) (lf 1144021518340046878) (lf 7674593222366639472676) (lf 26940786663461)) (node (lf 68723570860077) (lf 8855256894083166552088) (lf 68723570860077) (lf 68723570860077)) (node (lf 14497218720) (lf 900815591307804718) (lf 14497218720) (lf 14497218720))) (node (node (lf 13758734475) (lf 3490079) (lf 8707655911099364409352) (lf 13758734475)) (node (lf 26941189316623) (lf 131952334995520) (lf 8707908129171172032550) (lf 26941189316623)) (node (lf 97926681079912863791333380) (lf 837756396002246686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 9150485880549023481910) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3539277) (lf 8707655914397899292686) (lf 10134659219)) (node (lf 132503030849681) (lf 711647914283483152) (lf 1071957873766400056) (lf 132503030849681)) (node (lf 12249124504285802504266) (lf 102258474123304) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110621361578709332299202606) (lf 7600977402648716738632) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12550627475) (lf 878301992559493136) (lf 1098968479770247204) (lf 12550627475)) (node (lf 100617327796375) (lf 918813497142902800) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 9150404810258172526636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846348531) (lf 950352989393338382) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 9597689991) (lf 140204310388927) (lf 7674512142180183867400) (lf 9597689991)) (node (lf 31339370061833) (lf 878304193596047406) (lf 8560081973902582349860) (lf 31339370061833)) (node (lf 69823350956087) (lf 83571205734424) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 1144014369366392884) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 3244331) (lf 936823494652952584) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 954875284275494988) (lf 936842186350624810) (lf 105015240155307)) (node (lf 13490512007) (lf 837756400431480862) (lf 13490512007) (lf 13490512007)) (node (lf 1117024664621465828) (lf 102262903406650) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14295441557) (lf 3359067) (lf 8781713106670514438158) (lf 14295441557)) (node (lf 133603213631667) (lf 7379472327789397770256) (lf 1044942872669356092) (lf 133603213631667)) (node (lf 100949364644899552838074382) (lf 1144016568389681192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372026984762366017710) (lf 9372062992111659581512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 720663361889681550) (lf 1116971880478695440) (lf 1062942981286101034) (lf 720663361889681550)) (node (lf 31339772715033) (lf 1143993478646038544) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 1144008871808335916) (lf 1777863) (lf 1777863)) (node (lf 136355885498580) (lf 116010826072120) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 40134926016521) (lf 3162371) (lf 6125057697579801018376) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 10939760692) (lf 855774093315112996) (lf 6862972516324592599178)) (node (lf 105015911309471) (lf 954846692208443416) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852630117) (lf 109959484866612) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 3424567) (lf 8707908112678497615880) (lf 1187857)) (node (lf 131404458746023) (lf 1117024662070427760) (lf 936845484885508144) (lf 131404458746023)) (node (lf 128107132035271) (lf 918821193724297246) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 9372026955618059157562) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 3195245) (lf 8781388850795878055956) (lf 6715326495144419672198)) (node (lf 64324987412517) (lf 1116971880478572560) (lf 8707908152260916215888) (lf 64324987412517)) (node (lf 62127843434573) (lf 1080976068271767592) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194665) (lf 1144026463994871884) (lf 7584194665) (lf 7584194665))) (node (node (lf 1368227) (lf 107212584779800) (lf 1044932980823097394) (lf 1368227)) (node (lf 136901614297241) (lf 83567179005976) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901657) (lf 9150666019036560490540) (lf 8120901657) (lf 8120901657)) (node (lf 9372063017957968363702) (lf 950357389318963242) (lf 9372063017957968363702) (lf 9372063017957968363702)))))) (node (node (node (node (node (lf 90117) (lf 66528306077753) (lf 950373881993625642) (lf 90117)) (node (lf 55528894308389) (lf 1080971123154092056) (lf 855785095008075832) (lf 55528894308389)) (node (lf 136351858475160) (lf 83571205537816) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777865) (lf 1144008871808827436) (lf 1777865) (lf 1777865))) (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 738665109706276872) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 900827140072210486) (lf 1098968476816998436) (lf 1417261)) (node (lf 105015642808479) (lf 9372062965723380514840) (lf 105015642808479) (lf 105015642808479)) (node (lf 6778560549) (lf 1080977167783411764) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225005488064806920) (lf 3178813) (lf 666610814203101198) (lf 1225005488064806920)) (node (lf 8781442908838841073806) (lf 136350381604984) (lf 8707718983484380266544) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 8855392005370522796062) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 927851479636181056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330573011789929414664) (lf 3211631) (lf 8707628896098669903892) (lf 10330573011789929414664)) (node (lf 31339638464533) (lf 8855256889685120040976) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 113258019799080) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 9150666037728258162766) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597575) (lf 2056315) (lf 127557509644348) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 918823944785068062) (lf 1071971071261786192) (lf 88859811120682653817520134)) (node (lf 138001260109995) (lf 9150368770466037219352) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 9150422825756193669166) (lf 1663131) (lf 1663131))) (node (node (lf 1400971) (lf 3277077) (lf 6494019600652427411464) (lf 1400971)) (node (lf 15906218155) (lf 1144016570873266234) (lf 801731997163995174) (lf 15906218155)) (node (lf 4362575929) (lf 7600833264370896437278) (lf 4362575929) (lf 4362575929)) (node (lf 16040927463) (lf 837769594571014198) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879456905) (lf 3293509) (lf 8707601871202370748430) (lf 11879456905)) (node (lf 62125695672337) (lf 7822104113566684741648) (lf 855781789896507442) (lf 62125695672337)) (node (lf 15772262603) (lf 927836086473162792) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218401956012) (lf 1144027563506122816) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7969822190145161576584) (lf 3506557) (lf 747687708834709540) (lf 7969822190145161576584)) (node (lf 101717107957927) (lf 7527172381168909221904) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855378520966094717072) (lf 7600842279266732589100) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587504) (lf 116009215262728) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221568645) (lf 8389369917) (lf 6124958618387998687240) (lf 13221568645)) (node (lf 26940786663433) (lf 107214866432040) (lf 6567806592340562624548) (lf 26940786663433)) (node (lf 11658630518499585720364) (lf 7600896311467144855576) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 876645) (lf 8855392014166615818286) (lf 876645) (lf 876645))) (node (node (lf 1417349) (lf 3260709) (lf 8560090965708674318344) (lf 1417349)) (node (lf 34637770743847) (lf 139648916504640) (lf 7231916403891613597738) (lf 34637770743847)) (node (lf 117111478853765) (lf 86869740519454) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820840) (lf 9150666024534118629430) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1220629) (lf 3539279) (lf 8707691943194918322190) (lf 1220629)) (node (lf 131953275011216) (lf 79169132494864) (lf 7674728341350577111096) (lf 131953275011216)) (node (lf 15906480331) (lf 8321925160) (lf 15906480331) (lf 15906480331)) (node (lf 132507192058063) (lf 8855365006862502707272) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1319061) (lf 900799095143686160) (lf 936839992696242214) (lf 1319061)) (node (lf 9076653869361651925142) (lf 927820696397660176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 7600896322462261133356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 64329148440629) (lf 1062965520066510862) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208351879) (lf 1148555360443678910) (lf 765699906710355976) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 1144009973803499566) (lf 7231925407792333471780) (lf 90067113590792198824411146)) (node (lf 34638576148511) (lf 9371846792941266337816) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 102262903357492) (lf 1925315) (lf 1925315))) (node (node (lf 113811198697611) (lf 3211569) (lf 7231979435594699227144) (lf 113811198697611)) (node (lf 131403519221927) (lf 1080977173353726030) (lf 9002866885365735079978) (lf 131403519221927)) (node (lf 1646665) (lf 954849988058808350) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 8855355991966666555450) (lf 1925227) (lf 1925227))) (node (node (lf 3691192343) (lf 3514795) (lf 828750302298963988) (lf 3691192343)) (node (lf 1089971177395601554) (lf 9371720687753653223440) (lf 1062977062656868412) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 131948912050216) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 927853681746493516) (lf 1974385) (lf 1974385))) (node (node (lf 1319071) (lf 1144003925214478352) (lf 855780696961564720) (lf 1319071)) (node (lf 66524816023605) (lf 7379409281792660979736) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728663) (lf 8855355984270085161004) (lf 1728663) (lf 1728663)) (node (lf 8121147447) (lf 950352990869733412) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 155655) (lf 136905775554745) (lf 1098994318964588586) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1144003925751349272) (lf 1071957877122252856) (lf 88255274414891845003001860)) (node (lf 34638710399019) (lf 774702703086764056) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564270233) (lf 927837185984856110) (lf 14564270233) (lf 14564270233))) (node (node (lf 684626317392527492) (lf 3178761) (lf 8560027915313891016712) (lf 684626317392527492)) (node (lf 33538124898341) (lf 1144014371850010678) (lf 8560226089090658467876) (lf 33538124898341)) (node (lf 860289795624386718) (lf 819741997224230942) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638241445) (lf 1080980466318344244) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750792) (lf 3211583) (lf 801728704132038670) (lf 10035389090457605750792)) (node (lf 1450033) (lf 139648916504700) (lf 8707746005082144538672) (lf 1450033)) (node (lf 119311039013001) (lf 9150666011339979096094) (lf 119311039013001) (lf 119311039013001)) (node (lf 110016382146554406048989228) (lf 109959484866624) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560971784) (lf 3482023) (lf 8707655917696434176020) (lf 10330573028832560971784)) (node (lf 64325524299813) (lf 7822257235954015617040) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 1117024657037197352) (lf 114912858317001) (lf 114912858317001)) (node (lf 7583965233) (lf 9372062995410194464846) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1335443) (lf 17114816747) (lf 1062965523287736382) (lf 1335443)) (node (lf 127005338427527) (lf 1080953531370700830) (lf 1071986464424575084) (lf 127005338427527)) (node (lf 1126004372998013082) (lf 900803493190074392) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369941) (lf 927837185984954414) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624270987) (lf 3424537) (lf 8560054936911655288840) (lf 13624270987)) (node (lf 1062946280693907620) (lf 109955995164736) (lf 855775192826740774) (lf 1062946280693907620)) (node (lf 565315) (lf 9371720695450234617886) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 927841584031465526) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027202705) (lf 3424585) (lf 6494019603950962294798) (lf 14027202705)) (node (lf 62126769446929) (lf 9371630615761105649680) (lf 8707718984583891894322) (lf 62126769446929)) (node (lf 1679437) (lf 94566321848360) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 1144030862041055296) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302683) (lf 734173610343907344) (lf 828752502127525924) (lf 1302683)) (node (lf 105015777091735) (lf 9150485859658302554128) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 783720901484331052) (lf 1728707) (lf 1728707)) (node (lf 1085497268139327664) (lf 950360685572194312) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 11074183301) (lf 2089087) (lf 7674485120582419595272) (lf 11074183301)) (node (lf 57727112241161) (lf 13087244328) (lf 8560054952304818077732) (lf 57727112241161)) (node (lf 1564735) (lf 9371783742546483036184) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1116988373421981742) (lf 942187) (lf 942187))) (node (node (lf 918828891648376964) (lf 3211559) (lf 7674674271766769500168) (lf 918828891648376964)) (node (lf 61027123585067) (lf 1080973874818842696) (lf 8781442906086034505770) (lf 61027123585067)) (node (lf 8412634141899923931268) (lf 8855256897381701435422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 1144014369366966326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801155093) (lf 3473749) (lf 936826793187835918) (lf 46732801155093)) (node (lf 63225878470707) (lf 1080943082922639376) (lf 9002947957855609290808) (lf 63225878470707)) (node (lf 1062963875027697860) (lf 100063880069160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507191861423) (lf 9150539933640156676168) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10551960982613777399830) (lf 927848735286345744) (lf 792727003643379754) (lf 10551960982613777399830)) (node (lf 1515577) (lf 954842294161932304) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 900814488306450476) (lf 729111) (lf 729111)) (node (lf 68727329169461) (lf 950357387842568212) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7305658333200028598407) (lf 8523817073) (lf 87970057519112) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 10939269172) (lf 7010591500505180471332) (lf 90068884532267569981440010)) (node (lf 69823216705567) (lf 918817895189413912) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 116553870213172) (lf 1597603) (lf 1597603))) (node (node (lf 113811198828687) (lf 3195187) (lf 8560172030501967134728) (lf 113811198828687)) (node (lf 105015105904807) (lf 1144027565989544014) (lf 801737494722134064) (lf 105015105904807)) (node (lf 57729796874249) (lf 1144001175226941470) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 9150512904345811009594) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3342691) (lf 1098966279941685268) (lf 10268893319)) (node (lf 31339638579237) (lf 7600842263873569800208) (lf 1099008059235991612) (lf 31339638579237)) (node (lf 1071971074416656582) (lf 918844280247222312) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946225) (lf 954875279510765644) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1319065) (lf 774708756306296856) (lf 1062946279820984368) (lf 1319065)) (node (lf 35737953443865) (lf 711652312329994264) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108004269683425430) (lf 8855364991469339918380) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130791) (lf 950373881590972452) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1106053) (lf 136905641107641) (lf 1044951123838697520) (lf 1106053)) (node (lf 1026915284114751620) (lf 878297595452440606) (lf 114359947362364) (lf 1026915284114751620)) (node (lf 34638576115755) (lf 9150359763266782461976) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 95665833541678) (lf 680011) (lf 680011))) (node (node (lf 900803498022609030) (lf 3326217) (lf 6494001586253917896712) (lf 900803498022609030)) (node (lf 59926672416805) (lf 900827140340645946) (lf 8781713118765142343716) (lf 59926672416805)) (node (lf 1144019320927797406) (lf 918821190502776862) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16443547845) (lf 131949717749812) (lf 16443547845) (lf 16443547845))) (node (node (lf 11879456911) (lf 3408193) (lf 936836692953399310) (lf 11879456911)) (node (lf 35737416622097) (lf 6420151563962208682000) (lf 9002947953457562779696) (lf 35737416622097)) (node (lf 7969930299079227113608) (lf 9372062969021915398174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307900154029) (lf 1080976068271767616) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715631349909) (lf 3252619) (lf 9002812830075578630164) (lf 101715631349909)) (node (lf 1499191) (lf 900799095143661584) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 1144050653250650152) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 9372026969911710318676) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2483101701) (lf 1144052310303654074) (lf 1062965524495695952) (lf 2483101701)) (node (lf 1035923583015338118) (lf 89620801880094) (lf 6789149506826970382372) (lf 1035923583015338118)) (node (lf 68723839311931) (lf 83571205636120) (lf 68723839311931) (lf 68723839311931)) (node (lf 778271) (lf 95665833639982) (lf 778271) (lf 778271))) (node (node (lf 11611021451) (lf 3408159) (lf 7231916385199915925512) (lf 11611021451)) (node (lf 26941189349391) (lf 113260637044800) (lf 1071947978161750054) (lf 26941189349391)) (node (lf 1613893) (lf 9150368773764572102686) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 100063880151094) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850312) (lf 3391821) (lf 7010555459613533536270) (lf 7674638256168252850312)) (node (lf 91882494649641645491191824) (lf 7822131135164449013776) (lf 936849882932019256) (lf 91882494649641645491191824)) (node (lf 100344827939109294114947140) (lf 95661806960680) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361578709332567834670) (lf 136347764326464) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671579283) (lf 878297594512916496) (lf 1044925284241702948) (lf 10671579283)) (node (lf 105015642841255) (lf 7822338300747308433424) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1080958476085526572) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1062965519663857672) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1006706695) (lf 140204578889967) (lf 6567707497755597504520) (lf 1006706695)) (node (lf 31338833158153) (lf 94568939749420) (lf 7010555471708161441828) (lf 31338833158153)) (node (lf 69823350956091) (lf 954846689523925016) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 1080963973643681844) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3326247) (lf 9002839845076273135624) (lf 43432789811215)) (node (lf 61026049777679) (lf 1144024267454660680) (lf 7674674290458467172394) (lf 61026049777679)) (node (lf 5302198343) (lf 7379535385880762466334) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899593) (lf 954865381221597242) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268876947) (lf 3424599) (lf 7674728318260832927758) (lf 10268876947)) (node (lf 92487031319405306755432466) (lf 6420241635954756255760) (lf 1044939574134423612) (lf 92487031319405306755432466)) (node (lf 100948774286038799349235726) (lf 954865381221548072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452463) (lf 1080973870054113352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357582479) (lf 1080943082922860560) (lf 855777398426681386) (lf 88521357582479)) (node (lf 66524279136309) (lf 9372026932528314974224) (lf 66524279136309) (lf 66524279136309)) (node (lf 581655) (lf 1080958476085624876) (lf 581655) (lf 581655)) (node (lf 136905641205973) (lf 116009886548010) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13745036271621) (lf 8389599297) (lf 1044923083607834632) (lf 13745036271621)) (node (lf 129205167038635) (lf 131952334995508) (lf 8707691955289546227748) (lf 129205167038635)) (node (lf 69823216607263) (lf 927825094444171288) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852597349) (lf 139646432968756) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842271574581174410) (lf 3506485) (lf 8707800026287440527368) (lf 7600842271574581174410)) (node (lf 131404458746027) (lf 116561319788628) (lf 8707691961886615994416) (lf 131404458746027)) (node (lf 99135754527527676485861384) (lf 7822338308443889827870) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 954865383906115642) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3309929) (lf 6789140490831622602772) (lf 10671546503)) (node (lf 33538661834773) (lf 837748699420852240) (lf 8707908142365311565886) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 109959484866600) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211025) (lf 9372026965513663807564) (lf 7584211025) (lf 7584211025))) (node (node (lf 352291) (lf 878301993096364056) (lf 97867272781874) (lf 352291)) (node (lf 94298575369917379513745432) (lf 83566373699608) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 8855392013067104190508) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 950360687585460262) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1597573) (lf 1121531563521802424) (lf 1044951124375568440) (lf 1597573)) (node (lf 30239724216359) (lf 89620801388574) (lf 134151156957244) (lf 30239724216359)) (node (lf 138001528610995) (lf 783709902341521432) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 8855256906177794457646) (lf 1728715) (lf 1728715))) (node (node (lf 2885902347) (lf 3408145) (lf 7674593206973476683784) (lf 2885902347)) (node (lf 11879686315) (lf 1080971125435793466) (lf 6789194543922755797030) (lf 11879686315)) (node (lf 35738356228145) (lf 1144001175226744862) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892455) (lf 139646433460276) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 3178821) (lf 6272631653468280750094) (lf 114908697059465)) (node (lf 26941055115281) (lf 684626312492679184) (lf 9003074054247129382960) (lf 26941055115281)) (node (lf 8560262142083443753096) (lf 837764092583575592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307497500845) (lf 954876376337989696) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007049) (lf 3539321) (lf 882786895388966932) (lf 119309428007049)) (node (lf 34638307680295) (lf 1080943082922835984) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 6862972516317008347180) (lf 14027432081) (lf 14027432081)) (node (lf 132507057856689) (lf 1117024657305698416) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630814725) (lf 8389566573) (lf 1071986467847127148) (lf 4630814725)) (node (lf 31338833174565) (lf 94568939094056) (lf 8560036937906308562980) (lf 31338833174565)) (node (lf 35738221977645) (lf 9150404799263056248856) (lf 35738221977645) (lf 35738221977645)) (node (lf 1769632) (lf 9371846805035894243374) (lf 1769632) (lf 1769632))) (node (node (lf 1187973) (lf 3522847) (lf 8781442887394336833544) (lf 1187973)) (node (lf 61026184060967) (lf 131954482479168) (lf 8781695105466144456742) (lf 61026184060967)) (node (lf 97926681115941660810297348) (lf 86865713987614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 900819989354315830) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3359055) (lf 8781442890692871716878) (lf 12013707411)) (node (lf 97318457409680) (lf 9371657637358869921808) (lf 1098979471933276216) (lf 97318457409680)) (node (lf 12249124504285802504260) (lf 4295393320) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203907735787) (lf 7822338331533634011208) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550627467) (lf 878304191582781456) (lf 792724804620124198) (lf 12550627467)) (node (lf 135801968418983) (lf 9371864802941729341456) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 819749698503360556) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 950356287928270862) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 140204511772910) (lf 8707529810309797806088) (lf 10134560903)) (node (lf 57728186064937) (lf 107214061174830) (lf 8707655926492527198244) (lf 57728186064937)) (node (lf 35738356146207) (lf 1143997876692058136) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990887) (lf 102258876825652) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723245044590043146) (lf 3260715) (lf 1044909887320457224) (lf 81605370723245044590043146)) (node (lf 97318524510351) (lf 1080976073842098252) (lf 1044928579018129450) (lf 97318524510351)) (node (lf 15503843527) (lf 9371783745845017919518) (lf 15503843527) (lf 15503843527)) (node (lf 1080992019110461640) (lf 1144016568389730362) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14295408773) (lf 3391835) (lf 738678309751390228) (lf 14295408773)) (node (lf 133602945163411) (lf 7600833256674315042832) (lf 1062957271447273532) (lf 133602945163411)) (node (lf 114912858300615) (lf 109955995140136) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 1144024264971616328) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 855771900802187414) (lf 1116999919636250640) (lf 1071950180540858410) (lf 855771900802187414)) (node (lf 66524279136297) (lf 711652306692849688) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 8855337969871575646252) (lf 2023641) (lf 2023641)) (node (lf 1117027414004498644) (lf 14161281084) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 6272631650169745866760) (lf 40134926082057)) (node (lf 8633913991695816810658) (lf 139648916504628) (lf 936838887815741476) (lf 8633913991695816810658)) (node (lf 140200551866551) (lf 9150666008041444212760) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315693637) (lf 1144024264971190324) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854089) (lf 3506487) (lf 8781695088973470040072) (lf 26939175854089)) (node (lf 131403384938639) (lf 131952335093872) (lf 1044931877553012784) (lf 131403384938639)) (node (lf 114912455614601) (lf 9371864810638310735902) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1116994970491748410) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3244397) (lf 9002749779680795328532) (lf 1253401)) (node (lf 64324987412501) (lf 79173159125008) (lf 8781695128555888640080) (lf 64324987412501)) (node (lf 44535523155985) (lf 112158508154920) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 8855392031758801862734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400995) (lf 900827138058944536) (lf 1062947379332612146) (lf 1400995)) (node (lf 12416630936) (lf 918817891967893528) (lf 12416630936) (lf 12416630936)) (node (lf 1777877) (lf 1080958476891324460) (lf 1777877) (lf 1777877)) (node (lf 2039929) (lf 950360687853895722) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 155653) (lf 8121032761) (lf 1044951123436044330) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1116999920173121560) (lf 882806692772347960) (lf 88253503491431971867082756)) (node (lf 16644513944) (lf 1143997876691861528) (lf 16644513944) (lf 16644513944)) (node (lf 2040025) (lf 95661807009838) (lf 2040025) (lf 2040025))) (node (node (lf 79791760605869320014209028) (lf 3326211) (lf 7010501413119470108680) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 918841538581725238) (lf 8560145024297365651492) (lf 26941055131685)) (node (lf 140200551833775) (lf 1143997876692549656) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906709733) (lf 1117005965339246644) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250851336) (lf 3244349) (lf 738678309348737038) (lf 1225023080250851336)) (node (lf 8781505959783715651726) (lf 136352529088632) (lf 8781505959779352690736) (lf 8781505959783715651726)) (node (lf 128107668906181) (lf 9150539910550412492830) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 954873077803057216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028832560988180) (lf 3244399) (lf 6567833605142233874452) (lf 10330573028832560988180)) (node (lf 64325255864357) (lf 837748699823554576) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 1144027563506122792) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584161873) (lf 1080977168588996686) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1204363) (lf 8389615675) (lf 129756532932668) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 918841536971112478) (lf 1062977066146562152) (lf 88859811120685952352403462)) (node (lf 855786745484361882) (lf 783709906368053272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 837765196524503086) (lf 2056347) (lf 2056347))) (node (node (lf 1663115) (lf 3293461) (lf 6789167505832317108232) (lf 1663115)) (node (lf 11879686309) (lf 1144021520219095098) (lf 828753594928267302) (lf 11879686309)) (node (lf 4362575921) (lf 8855211861385427648542) (lf 4362575921) (lf 4362575921)) (node (lf 16577798375) (lf 9371783759039157452854) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940553) (lf 3342661) (lf 6494001589552452780046) (lf 14026940553)) (node (lf 35737416572945) (lf 8855121781696298680336) (lf 1062947375842558002) (lf 35737416572945)) (node (lf 15772278987) (lf 954857684640038952) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 1080980466318344256) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 3383707) (lf 765702107344224292) (lf 1269787)) (node (lf 101717107957911) (lf 7600959357463881646096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 7822203208151649861676) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 950352988990685192) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1220741) (lf 68727329366077) (lf 6493893499862860808200) (lf 1220741)) (node (lf 57727649128487) (lf 13086752808) (lf 6789167521225479897124) (lf 57727649128487)) (node (lf 95509714830349899919687724) (lf 8855274908481676066840) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 942181) (lf 9150666020136072118318) (lf 942181) (lf 942181))) (node (node (lf 1679493) (lf 3309861) (lf 828737102253850632) (lf 1679493)) (node (lf 25841409253391) (lf 139651063988288) (lf 7674638261661448142890) (lf 25841409253391)) (node (lf 125908377247941) (lf 1144001175226843166) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807456308923179341512744) (lf 1080963974449463350) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074131) (lf 3375445) (lf 9002839848374808018958) (lf 46730922074131)) (node (lf 1466419) (lf 918813493921382416) (lf 8707746009480191049784) (lf 1466419)) (node (lf 14027432133) (lf 100059853537320) (lf 14027432133) (lf 14027432133)) (node (lf 132507192058031) (lf 9150512912042392404040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10738679956) (lf 918813493921603600) (lf 1044926383753330726) (lf 10738679956)) (node (lf 9076626847213796245654) (lf 9371873810140984098832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729171) (lf 8855274919476792344620) (lf 729171) (lf 729171)) (node (lf 68727597867093) (lf 1071972719321268238) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13355835527) (lf 8523849849) (lf 792721504474628104) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 1144021519413788718) (lf 8560090981101837107236) (lf 90068884532267570048622626)) (node (lf 69823216705591) (lf 7822338305145354944536) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925283) (lf 109955995140148) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3244337) (lf 7674701293364533772296) (lf 96217938911367)) (node (lf 105015240155279) (lf 1117005970372755534) (lf 8707800044979138199594) (lf 105015240155279)) (node (lf 57729796874309) (lf 1080950779504230430) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 9150503897146556252218) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 3162467) (lf 87970862825492) (lf 3691241495)) (node (lf 1089973376418857106) (lf 783705503489703952) (lf 1071984262045827132) (lf 1089973376418857106)) (node (lf 131405666967695) (lf 136347495432232) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 9371873843126332932172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805829785) (lf 1144021517400522768) (lf 882802294725836848) (lf 10805829785)) (node (lf 31339638497305) (lf 7600770210677578252312) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 9150503889449974857772) (lf 2023623) (lf 2023623)) (node (lf 7986798647) (lf 950356289404665892) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 155659) (lf 136905775456441) (lf 950360688256548912) (lf 155659)) (node (lf 88255274414894044026257412) (lf 1144021517937393688) (lf 1098979474886524984) (lf 88255274414894044026257412)) (node (lf 33539064487979) (lf 7379472332187444281368) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 954858784151732270) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379382255801213173892) (lf 3211529) (lf 8707601867903835865096) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 1144021519950659638) (lf 8707800041680603316260) (lf 59926403964965)) (node (lf 1144019321196298414) (lf 837756396002148382) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16443613413) (lf 1117009263874179124) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023082331250696) (lf 3326271) (lf 828750301896310798) (lf 1225023082331250696)) (node (lf 26941189365777) (lf 139651063988348) (lf 8560226095687728234544) (lf 26941189365777)) (node (lf 128107132035209) (lf 1080950780309930014) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016824868412175078228012) (lf 1144024264971190336) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715631349911) (lf 3228021) (lf 6789203541226405904404) (lf 101715631349911)) (node (lf 64325524299797) (lf 8855274904083629555728) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448525) (lf 131949717749800) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 1144027563506499662) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1597587) (lf 17114816699) (lf 1071972722542493758) (lf 1597587)) (node (lf 127005875298439) (lf 1080971123556745246) (lf 6272640672762163413028) (lf 127005875298439)) (node (lf 1126002723126591642) (lf 954846689523826712) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369933) (lf 954858784151830574) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476885643) (lf 3473689) (lf 8707628889501600137224) (lf 11476885643)) (node (lf 1433647) (lf 109964249595968) (lf 936839987327369254) (lf 1433647)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 954863182198341686) (lf 16040911047) (lf 16040911047))) (node (node (lf 97317584773257) (lf 3457353) (lf 765690006005432334) (lf 97317584773257)) (node (lf 91880723694654925561987088) (lf 6346391609265000529936) (lf 8781713126461723738162) (lf 91880723694654925561987088)) (node (lf 59928551710789) (lf 1144008871808172072) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 1117024657037197376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 711647910458277904) (lf 90170691387428) (lf 1269907)) (node (lf 135802505339063) (lf 900799098633388048) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 9371729710346070769708) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 828737104602660872) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221666949) (lf 8523800687) (lf 8559928836122088685576) (lf 13221666949)) (node (lf 31339370061861) (lf 139651063988264) (lf 8707628904894762926116) (lf 31339370061861)) (node (lf 35738356244535) (lf 900803493190172696) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 9372062977818008420398) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3227943) (lf 8560117987306438590472) (lf 1171471)) (node (lf 61026049810447) (lf 1117002671837872200) (lf 8707664936990316838954) (lf 61026049810447)) (node (lf 8412670170696942895236) (lf 819742001921966110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 900822184887844922) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182836929063844724740) (lf 3490133) (lf 1044913185855340558) (lf 10182836929063844724740)) (node (lf 92484965266054652776169490) (lf 1116971880478474256) (lf 8781713129760258621496) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 1144014369366392872) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 954873080487510088) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10551960982613777399822) (lf 954852740864573456) (lf 801734202898137130) (lf 10551960982613777399822)) (node (lf 35737953558581) (lf 9371900831738748370960) (lf 35737953558581) (lf 35737953558581)) (node (lf 680007) (lf 918828887084367916) (lf 680007) (lf 680007)) (node (lf 112434676557187077582389300) (lf 116008409333780) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1122313) (lf 8523817025) (lf 855771899257929736) (lf 1122313)) (node (lf 102816082665643) (lf 13086752820) (lf 7231952429390097743908) (lf 102816082665643)) (node (lf 34638307647519) (lf 9371864807339775852568) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 131948912050228) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3227955) (lf 8707745983091911983112) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 1144027568137027662) (lf 828759092486406192) (lf 96218744414351)) (node (lf 99135754527527676485877828) (lf 9150485867354883948574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 927843786141843514) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 3178857) (lf 6125057704176870785044) (lf 12282175639)) (node (lf 31339638579221) (lf 7822203192758487072784) (lf 7674728344649111994430) (lf 31339638579221)) (node (lf 936862535504150670) (lf 954873077803057192) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211049) (lf 9371900864724097204300) (lf 7584211049) (lf 7584211049))) (node (node (lf 1319057) (lf 878296495538143256) (lf 1071953479075741744) (lf 1319057)) (node (lf 66524816023593) (lf 9371657641756916432920) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 9150512896649229615148) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 1062965521542905892) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1138821) (lf 136904835801273) (lf 1062965522348212272) (lf 1138821)) (node (lf 125355399856260) (lf 89620801290270) (lf 127554087092284) (lf 125355399856260)) (node (lf 94905178124558541550665754) (lf 774702707113295896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 679963) (lf 1144009971319865390) (lf 679963) (lf 679963))) (node (node (lf 900803498022609028) (lf 3162383) (lf 6789149491433807593480) (lf 900803498022609028)) (node (lf 59927477755949) (lf 918841538850160698) (lf 9003074047650059616292) (lf 59927477755949)) (node (lf 35738356260921) (lf 954849988058611742) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443547813) (lf 1144046255204073524) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026940559) (lf 3440961) (lf 1044923084010487822) (lf 14026940559)) (node (lf 62126769446959) (lf 684626311687372816) (lf 8707908134668730171440) (lf 62126769446959)) (node (lf 8560226109437932765320) (lf 1144001175227432990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823949) (lf 1117004865827602496) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 3408249) (lf 828743699323617300) (lf 101715094446217)) (node (lf 34638441930803) (lf 918813493921579024) (lf 34638441930803) (lf 34638441930803)) (node (lf 14027448465) (lf 139646433460264) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 1117009264142909524) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630585349) (lf 8389615725) (lf 1071972723750453328) (lf 4630585349)) (node (lf 1035927981061849222) (lf 107212987924510) (lf 747687702123823140) (lf 1035927981061849222)) (node (lf 33539064504365) (lf 1143997876691959832) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564335777) (lf 1144009971319963694) (lf 14564335777) (lf 14564335777))) (node (node (lf 1417355) (lf 3440927) (lf 7674638242969750470664) (lf 1417355)) (node (lf 61026184060971) (lf 113262784528448) (lf 8560145025396877279270) (lf 61026184060971)) (node (lf 46734412161093) (lf 783713204902936606) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 1144014369366474806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3440973) (lf 7231916388498450808846) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 8855148803294062952464) (lf 1044936275599523896) (lf 91882494649641645491159056)) (node (lf 12249052440094493458500) (lf 900815587817930792) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110620845065368920025317422) (lf 1144050653250650176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671579275) (lf 89619861766160) (lf 1062939682751217700) (lf 10671579275)) (node (lf 105015642841239) (lf 8855355968876922372112) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 94566321913900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 950340894765252622) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2617319431) (lf 140204578889919) (lf 6789068426640514777096) (lf 2617319431)) (node (lf 57728185999397) (lf 107213927448620) (lf 7231916400593078714404) (lf 57728185999397)) (node (lf 35738356211759) (lf 1080947480969347096) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876163) (lf 1116992771199516724) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3162411) (lf 855758700152324104) (lf 43433863553039)) (node (lf 61027123585039) (lf 1144024269602144328) (lf 8707691958588081111082) (lf 61027123585039)) (node (lf 13893181639) (lf 8855274911780210950174) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803273) (lf 1080966172667019322) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295408787) (lf 3473751) (lf 8707908115977032499214) (lf 14295408787)) (node (lf 92487031319406406267060242) (lf 6862963493724590800912) (lf 1062953972912341052) (lf 92487031319406406267060242)) (node (lf 100949364644900102929465358) (lf 1080966172666970152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 9372026963314640552008) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 105014166282391) (lf 1080971122617221136) (lf 936842191719497770) (lf 105014166282391)) (node (lf 35737953558553) (lf 1116971880747565072) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1116987273641459756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 116010289201200) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 22541666230281) (lf 8389533761) (lf 1062937482117349384) (lf 22541666230281)) (node (lf 102816082649227) (lf 131954482479156) (lf 8781478931584518651940) (lf 102816082649227)) (node (lf 96114251527134608856891438) (lf 9371873814539030609944) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7047258181) (lf 1080973869248479284) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574581174406) (lf 3359031) (lf 8781587002582412951560) (lf 7600842271574581174406)) (node (lf 131403384971407) (lf 1144030864524427348) (lf 855780690384879664) (lf 131403384971407)) (node (lf 114912455614661) (lf 8855355976573503766558) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 9150666026733141884986) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3342697) (lf 738671706776043540) (lf 12282224791)) (node (lf 64325524299827) (lf 79169132593168) (lf 8781695118660283990078) (lf 64325524299827)) (node (lf 1712209) (lf 1144024264971190312) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 1117004866096398412) (lf 7584210993) (lf 7584210993))) (node (node (lf 417827) (lf 878304192119652376) (lf 855781796473192498) (lf 417827)) (node (lf 94300641436780481776877608) (lf 819738698689347608) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8120901705) (lf 9150539918246993887276) (lf 8120901705) (lf 8120901705)) (node (lf 17114783927) (lf 950373881725190182) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138823) (lf 9187586568371679461560) (lf 1098994319904112696) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 107212987432990) (lf 1044939577892864062) (lf 88858040197222780681601030)) (node (lf 105015911211163) (lf 7379481339386699038744) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 9150404811357684154414) (lf 2056403) (lf 2056403))) (node (node (lf 5033517067) (lf 3440913) (lf 8560036922513145774088) (lf 5033517067)) (node (lf 130304007577771) (lf 1116999922454822970) (lf 792724797909237798) (lf 130304007577771)) (node (lf 4362592313) (lf 6420241643651337650206) (lf 4362592313) (lf 4362592313)) (node (lf 7449944167) (lf 837769590544482358) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773263) (lf 3195205) (lf 6567779558648170446862) (lf 97317584773263)) (node (lf 62125695672361) (lf 7379382255796850196496) (lf 828760191998033970) (lf 62125695672361)) (node (lf 1663051) (lf 94562295316520) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 1080977167783411776) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 1062930883168141332) (lf 7969714099905612644488)) (node (lf 93696104730989123407855638) (lf 1116971880478670864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 783720897457799212) (lf 16174948553) (lf 16174948553)) (node (lf 132507057660081) (lf 9372063014101892137072) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1122437) (lf 8389566525) (lf 1099008065611399276) (lf 1122437)) (node (lf 22542605918217) (lf 107213926793256) (lf 8707610890496253411364) (lf 22542605918217)) (node (lf 68723839311925) (lf 819738703387082776) (lf 68723839311925) (lf 68723839311925)) (node (lf 1704096) (lf 9150512897748741242926) (lf 1704096) (lf 1704096))) (node (node (lf 11611021445) (lf 3178789) (lf 6789203534629336137736) (lf 11611021445)) (node (lf 34637904994319) (lf 136352529055808) (lf 6789194546121779052586) (lf 34637904994319)) (node (lf 97926681115943859833552900) (lf 954849988058710046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 8855355989767643299894) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3408207) (lf 9002803819577788989454) (lf 12013723795)) (node (lf 131953275027628) (lf 774698303698042896) (lf 8560145035292481929272) (lf 131953275027628)) (node (lf 14027432139) (lf 109955995041832) (lf 14027432139) (lf 14027432139)) (node (lf 132507192090831) (lf 8855355999663247949896) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805797013) (lf 89619861864464) (lf 801732003874881574) (lf 10805797013)) (node (lf 135802505322663) (lf 7822347307946563190800) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 837764092986343468) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 950357387439915022) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208302727) (lf 140204511772862) (lf 8781316786604770230280) (lf 11208302727)) (node (lf 57727649128457) (lf 1080971124630487086) (lf 9002803831672416895012) (lf 57727649128457)) (node (lf 69823350956079) (lf 7822320290746845429784) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892547) (lf 900822184887795764) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723245044590043142) (lf 3309867) (lf 1062924286098374664) (lf 81605370723245044590043142)) (node (lf 131403519221931) (lf 1117004870861127756) (lf 1062942977796046890) (lf 131403519221931)) (node (lf 13893165191) (lf 900806791725056030) (lf 13893165191) (lf 13893165191)) (node (lf 1117020816129425608) (lf 9150485882748046737466) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 954846693886673028) (lf 3473755) (lf 747685509006147604) (lf 954846693886673028)) (node (lf 133603213598867) (lf 8855211853688846254096) (lf 1044949469739221052) (lf 133603213598867)) (node (lf 131405666967755) (lf 112155286831144) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762365821102) (lf 7822347340931912024140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 855771900802187406) (lf 89619862355984) (lf 801737501433020464) (lf 855771900802187406)) (node (lf 66524279136281) (lf 6420178589958019465240) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 9150485875051465343020) (lf 1777815) (lf 1777815)) (node (lf 134706416615636) (lf 116012436684880) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 6493992579054663139336) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 837769597188259894) (lf 1044925280483246116) (lf 8633859947400709554314)) (node (lf 105015911243935) (lf 1080947481775046680) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315693605) (lf 1080976068271767604) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 3211577) (lf 8781713103371979554824) (lf 44531361898505)) (node (lf 131404458745999) (lf 131954482577520) (lf 1062946276330930224) (lf 131404458745999)) (node (lf 128106595147913) (lf 9150512888952648220702) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 9372062984415078187066) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 3260781) (lf 6567788569145960087572) (lf 13745439023113)) (node (lf 33538930286629) (lf 1143993478645448720) (lf 8781713142954398154832) (lf 33538930286629)) (node (lf 62127843434569) (lf 1144026463994478632) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 9150539936938691559502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1466531) (lf 918841536568459288) (lf 1071954578587369522) (lf 1466531)) (node (lf 16644513974) (lf 954846689523728408) (lf 16644513974) (lf 16644513974)) (node (lf 14564368585) (lf 9372026947921477763116) (lf 14564368585) (lf 14564368585)) (node (lf 8121147497) (lf 116009885728810) (lf 8121147497) (lf 8121147497)))))) (node (node (node (node (node (lf 548869) (lf 113643491687329514818043960) (lf 1062965521945559082) (lf 548869)) (node (lf 88255274414894044227608610) (lf 89620399226904) (lf 1044936279357980728) (lf 88255274414894044227608610)) (node (lf 1531963) (lf 6420241640352802766872) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 900815587817979950) (lf 1777817) (lf 1777817))) (node (node (lf 110511187370119) (lf 3350935) (lf 7231862342004387381256) (lf 110511187370119)) (node (lf 33538393350187) (lf 1080963977066709046) (lf 8707718976887310499876) (lf 33538393350187)) (node (lf 140200551833759) (lf 774706000279437342) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580645) (lf 113258019799092) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3277117) (lf 765699907113009166) (lf 10035389090457605750792)) (node (lf 8781505959783715618958) (lf 1144050655733727352) (lf 7674728336952530599984) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 954849990743326750) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1080973869248479296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 6789194534027151147028) (lf 84628054252196339615170568)) (node (lf 64325255864341) (lf 7379535378184181071888) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 116556554731560) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584161841) (lf 9372026966613175435342) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1335435) (lf 8523833403) (lf 134154579509308) (lf 1335435)) (node (lf 100617059360903) (lf 927848736225869854) (lf 1071984265401319528) (lf 100617059360903)) (node (lf 1126004372998078634) (lf 837753097467363352) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 137453047988378) (lf 9371783754641110941742) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 10403045515) (lf 3375385) (lf 765686707470549000) (lf 10403045515)) (node (lf 15906250925) (lf 109955995140131) (lf 8560118003799113007142) (lf 15906250925)) (node (lf 4362543153) (lf 9150359766565317345310) (lf 4362543153) (lf 4362543153)) (node (lf 15638257863) (lf 900819985864589366) (lf 15638257863) (lf 15638257863))) (node (node (lf 11879587985) (lf 3375433) (lf 747675607495917582) (lf 11879587985)) (node (lf 62126769446953) (lf 9150269686876188377104) (lf 1071954575231516722) (lf 62126769446953)) (node (lf 13893197963) (lf 1080958476085461032) (lf 13893197963) (lf 13893197963)) (node (lf 1080994217999302828) (lf 1117009263874179136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3959676955) (lf 3539327) (lf 792723705108496420) (lf 3959676955)) (node (lf 135802102669491) (lf 7822320286348798918672) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 8855220876281263800364) (lf 696403) (lf 696403)) (node (lf 1085498367919390896) (lf 950356287525617672) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 6789041405042750504968) (lf 1351813)) (node (lf 31338833174537) (lf 113260637044776) (lf 765702100633337892) (lf 31338833174537)) (node (lf 11658900734477227950124) (lf 9150422813661565763608) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 876647) (lf 1080959576402952238) (lf 876647) (lf 876647))) (node (node (lf 13758734469) (lf 3326245) (lf 7010591485112017682440) (lf 13758734469)) (node (lf 61026049810471) (lf 918844288233209928) (lf 8560081977201117233194) (lf 61026049810471)) (node (lf 8412670172896167502018) (lf 6863008537417445982238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751456828358694338600) (lf 9372026953419035902006) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801122323) (lf 3391829) (lf 855761998687207438) (lf 46732801122323)) (node (lf 32439284441139) (lf 927820693310341136) (lf 8781532985775163473976) (lf 32439284441139)) (node (lf 15906513101) (lf 1080963973643681832) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 927851482723237960) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302559) (lf 918841536031588368) (lf 1062940782262845478) (lf 1302559)) (node (lf 9076653869361651826838) (lf 8855391997673941401616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 9150422824656682041388) (lf 729159) (lf 729159)) (node (lf 68727597867061) (lf 950349691261059092) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11208417415) (lf 8523849841) (lf 801728703729385480) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 100066497314868) (lf 9002812838871671652388) (lf 90068884478223274941366282)) (node (lf 34638576082975) (lf 8855355973274968883224) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990851) (lf 112155286831156) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955783) (lf 3309873) (lf 8560145008904202862600) (lf 113810124955783)) (node (lf 131404458762415) (lf 113260637421646) (lf 8707908131370195288106) (lf 131404458762415)) (node (lf 44535120437257) (lf 1116979577060065310) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 918836586887086138) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893331) (lf 3228003) (lf 936836693356052500) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 783705504295010320) (lf 1099005860212703292) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 8322023464) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211053) (lf 8855392030659290234956) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805829777) (lf 734173610880778264) (lf 936845490254381104) (lf 10805829777)) (node (lf 66524279119913) (lf 8855148807692109463576) (lf 66524279119913) (lf 66524279119913)) (node (lf 1630359) (lf 918828890305691692) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 950357388916310052) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 548883) (lf 136905641238745) (lf 116010288382000) (lf 548883)) (node (lf 94569074278532) (lf 89620801191966) (lf 104464342564924) (lf 94569074278532)) (node (lf 33539064422427) (lf 7600833261072361553944) (lf 33539064422427) (lf 33539064422427)) (node (lf 761931) (lf 1080959575597154350) (lf 761931) (lf 761931))) (node (node (lf 900799099506311300) (lf 3227913) (lf 8781388844198808289288) (lf 900799099506311300)) (node (lf 59927477723179) (lf 102265520652346) (lf 8707908128071660404772) (lf 59927477723179)) (node (lf 1144019321196298398) (lf 86865713889310) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15906676933) (lf 116556554731572) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956873) (lf 3350935) (lf 87970460172302) (lf 9731956873)) (node (lf 35737416622121) (lf 5829855753602429288464) (lf 8707800048277673082928) (lf 35737416622121)) (node (lf 128107668906121) (lf 9372026940224896368670) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 927853678659469376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 101715094462601) (lf 3277173) (lf 801722101559345172) (lf 101715094462601)) (node (lf 64324987297813) (lf 9150422809263519252496) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 1144046255204073512) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 9150666041026793046100) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 7158066364012550996100) (lf 16846315707) (lf 950373883738456132) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1116982328389730334) (lf 6494001601647080685604) (lf 819750800901554310)) (node (lf 35738222026805) (lf 1080947480969248792) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 1080959575597252654) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3522841) (lf 6789194527430081380360) (lf 13624500363)) (node (lf 26941189349415) (lf 112161125400640) (lf 1044926379994873894) (lf 26941189349415)) (node (lf 1630403) (lf 6862972508620426952734) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1080963973643763766) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817673) (lf 3539273) (lf 8707628892800135020558) (lf 114909770817673)) (node (lf 91882494649641645491191848) (lf 6715326490739862650896) (lf 855785088431390776) (lf 91882494649641645491191848)) (node (lf 59928820162629) (lf 95661001654312) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856700463) (lf 131949717749824) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269899) (lf 878288798419763216) (lf 855774099891798052) (lf 1269899)) (node (lf 101717107859607) (lf 9371846788543219826704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 837764092583641132) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 116007604027400) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221798021) (lf 8523735103) (lf 8707502788712033533960) (lf 13221798021)) (node (lf 26940786647049) (lf 1080958479508570156) (lf 6789194542823244169252) (lf 26940786647049)) (node (lf 35738356244527) (lf 918817891968090136) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 1144009971320455214) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226315) (lf 3260711) (lf 8707691939896383438856) (lf 25839664226315)) (node (lf 34637770711055) (lf 109962102538312) (lf 828755793951522858) (lf 34637770711055)) (node (lf 8412670172895966150788) (lf 9371765731446508404766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803301) (lf 918836583665762362) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981059645083369476) (lf 3539285) (lf 1062927584633257998) (lf 10182981059645083369476)) (node (lf 92487031319406406334308386) (lf 79173159026704) (lf 9003074058645175894072) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 102258876825640) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 9371900862525073948744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551960982613777367054) (lf 954870333050617872) (lf 828755800662409258) (lf 10551960982613777367054)) (node (lf 31339772813353) (lf 9150666003643397701648) (lf 31339772813353) (lf 31339772813353)) (node (lf 679959) (lf 927836086473326636) (lf 679959) (lf 679959)) (node (lf 112434676543674628493180980) (lf 1062965520469164052) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13745036271623) (lf 8523751489) (lf 882793497022201864) (lf 13745036271623)) (node (lf 96218878664843) (lf 112161125400628) (lf 7674674287159932289060) (lf 96218878664843)) (node (lf 69823216672815) (lf 8855364980474223640600) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 136347495432244) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3277107) (lf 8781532959386884407304) (lf 7600770206283894702214)) (node (lf 131403384971431) (lf 1080980471888609364) (lf 7010591507102250238000) (lf 131403384971431)) (node (lf 99135164195684672269221896) (lf 900806795214782494) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 9371873833230728282170) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3211625) (lf 6272631656766815633428) (lf 10671546515)) (node (lf 64325255864371) (lf 9150368766067990708240) (lf 8560172060188781084734) (lf 64325255864371)) (node (lf 1071971074416656526) (lf 1080973869248479272) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856913489) (lf 9150666036628746534988) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 303139) (lf 878297595049787416) (lf 1098975076840013872) (lf 303139)) (node (lf 66524816023577) (lf 774702701744554008) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 927836089560449068) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 950352991003951142) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204357) (lf 1121531563521933528) (lf 1071972721602969648) (lf 1204357)) (node (lf 1026915284114751620) (lf 837759151492251678) (lf 129753110380604) (lf 1026915284114751620)) (node (lf 105015911276715) (lf 9371720692151699734552) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 6863008546213539004462) (lf 614427) (lf 614427))) (node (node (lf 1138699) (lf 3293455) (lf 747672308961034248) (lf 1138699)) (node (lf 59927477723173) (lf 927848738104918074) (lf 765703200144965670) (lf 59927477723173)) (node (lf 35738356260913) (lf 1080950779504033822) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369543845) (lf 136347764326452) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992841) (lf 3506497) (lf 1062937482520002574) (lf 88520417992841)) (node (lf 62125695688721) (lf 6715299469142098378768) (lf 8781695110963702595632) (lf 62125695688721)) (node (lf 8560262138234951729288) (lf 783720896249823272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 112158508154944) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119309428007061) (lf 3449251) (lf 7231952420594004721684) (lf 119309428007061)) (node (lf 31339772796967) (lf 927820693310537744) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 783720896652492844) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 9372062998708729348180) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2483200005) (lf 8389615677) (lf 1062977069569114216) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1144003926154002462) (lf 7010510435711887654948) (lf 8486322024707295297670)) (node (lf 68723570860085) (lf 819738699360550936) (lf 68723570860085) (lf 68723570860085)) (node (lf 1769680) (lf 9150485876150976970798) (lf 1769680) (lf 1769680))) (node (node (lf 1679499) (lf 3473695) (lf 8560081958509419560968) (lf 1679499)) (node (lf 34637904994343) (lf 116561319460928) (lf 8560226090190170095654) (lf 34637904994343)) (node (lf 55531042086981) (lf 9371729702649489375262) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 8855337975369133785142) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3457357) (lf 7674638246268285353998) (lf 3422724115)) (node (lf 132503030849709) (lf 9150296708473952649232) (lf 1062950674377441336) (lf 132503030849709)) (node (lf 12249124497688531386436) (lf 1144009971319816232) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110621361578709332567638062) (lf 139646433460288) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12550660251) (lf 107212047810576) (lf 1071946882005975076) (lf 12550660251)) (node (lf 135802505322675) (lf 9150503874056812068880) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 6863008545114027376684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 950349690858405902) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617368583) (lf 140204578824383) (lf 666607515668217864) (lf 2617368583)) (node (lf 57727112224777) (lf 837765199141748782) (lf 7674638258362913259556) (lf 57727112224777)) (node (lf 35738356211743) (lf 1116976278525181976) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 100063880069172) (lf 1876131) (lf 1876131))) (node (node (lf 43433863667727) (lf 3195179) (lf 882780298319200264) (lf 43433863667727)) (node (lf 97318524510375) (lf 954875282128011340) (lf 855777391849996330) (lf 97318524510375)) (node (lf 15503794375) (lf 9150422816960100646942) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579048063176) (lf 1116994970222854202) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268876933) (lf 3539287) (lf 8781695092272004923406) (lf 10268876933)) (node (lf 102816619585683) (lf 774698305040252944) (lf 936856480001851452) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 102262903357480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 1117002667073142856) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014166282383) (lf 1116971880478433296) (lf 1044928582776586282) (lf 105014166282383)) (node (lf 66524816023607) (lf 9372062961325334003728) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 94566322012204) (lf 1777875) (lf 1777875)) (node (lf 136355885498596) (lf 116010423418930) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 40133852274697) (lf 8121098305) (lf 1098966279136378888) (lf 40133852274697)) (node (lf 129205167055019) (lf 136350381572148) (lf 9002839860469435924516) (lf 129205167055019)) (node (lf 105015911309487) (lf 9150539907251877609496) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047258149) (lf 1117002666804314164) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574514024582) (lf 3408183) (lf 9002947931467330224136) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1144030866671910996) (lf 882802288551755824) (lf 105015105872015)) (node (lf 128106595147973) (lf 9150503881753393463326) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1080966173472718906) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3178861) (lf 8560027921910960783380) (lf 12282159239)) (node (lf 29140480991253) (lf 1080943082922737680) (lf 9002947964452679057476) (lf 29140480991253)) (node (lf 44535523156041) (lf 927853678659469352) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 9372062994310682837068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351843) (lf 89620398735384) (lf 936846589766008882) (lf 1351843)) (node (lf 94300641436780481642561560) (lf 837753097467265048) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 5973286937) (lf 954857687324721196) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 950356289807319082) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204359) (lf 1121531562716496056) (lf 116011630624828) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 900809546275553310) (lf 1062957274937262148) (lf 88859811120685952419553314)) (node (lf 138001528610987) (lf 7600842268271616311320) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 819750798014988334) (lf 1728667) (lf 1728667))) (node (node (lf 1171595) (lf 3457297) (lf 8707610875103090622472) (lf 1171595)) (node (lf 11611234469) (lf 102265521143866) (lf 7674638259462424887334) (lf 11611234469)) (node (lf 4362592305) (lf 6862963501421172195358) (lf 4362592305) (lf 4362592305)) (node (lf 7047274535) (lf 8855274924974350483510) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559503) (lf 3227973) (lf 6789140487533087719438) (lf 114910844559503)) (node (lf 35737416605713) (lf 7526956208386795044880) (lf 7010591508201761865778) (lf 35737416605713)) (node (lf 5302231115) (lf 900814488306286632) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 1117005965339246656) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 1098959680723976212) (lf 7969822190145161576596)) (node (lf 93696104730989123407757334) (lf 79173159223312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027399313) (lf 7379481350381815316524) (lf 14027399313) (lf 14027399313)) (node (lf 132506789224625) (lf 1144046255204171888) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10000343173) (lf 8389501021) (lf 720654014831771656) (lf 10000343173)) (node (lf 57727112241189) (lf 95668450738216) (lf 8781397866791225835556) (lf 57727112241189)) (node (lf 68723839311917) (lf 837753097870065688) (lf 68723839311917) (lf 68723839311917)) (node (lf 14497218720) (lf 927837189072076846) (lf 14497218720) (lf 14497218720))) (node (node (lf 1417361) (lf 3195173) (lf 801715504489578504) (lf 1417361)) (node (lf 61027123601455) (lf 10939760704) (lf 792726996932493354) (lf 61027123601455)) (node (lf 117111747322053) (lf 1080950779504132126) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 918834387863830582) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013756563) (lf 3440975) (lf 801718803024461838) (lf 12013756563)) (node (lf 1080961229026328720) (lf 783705503087001616) (lf 8707718987882426777656) (lf 1080961229026328720)) (node (lf 130305886871749) (lf 131948911951912) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 9150503904843137646664) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1319067) (lf 79169334018064) (lf 828753601639153702) (lf 1319067)) (node (lf 7010591510958326464662) (lf 8855364976076177129488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972894631594852500) (lf 7379535393577343860780) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9224480056519836713138) (lf 950360685974847502) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 140204511707326) (lf 738678308946083848) (lf 13355786375)) (node (lf 57728185999369) (lf 95668451377198) (lf 6789203550022498926628) (lf 57728185999369)) (node (lf 69823350956063) (lf 9150485864056349065240) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 1080966172666970164) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3326251) (lf 1071931485487333384) (lf 96217938911371)) (node (lf 105015240155303) (lf 112163273277516) (lf 8560145027595900534826) (lf 105015240155303)) (node (lf 15503777927) (lf 918821190502973470) (lf 15503777927) (lf 15503777927)) (node (lf 1117024664621465800) (lf 900822188377571386) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1237015) (lf 3539291) (lf 792721505279934484) (lf 1237015)) (node (lf 837769598262853778) (lf 9150359758868735950864) (lf 1062963868517138492) (lf 837769598262853778)) (node (lf 114912858300559) (lf 113254932676648) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 8855365009061525962828) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 855771900802154638) (lf 79173159247888) (lf 828759099197292592) (lf 855771900802154638)) (node (lf 35737953542185) (lf 6862900447727854010392) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728711) (lf 900814491796176940) (lf 1728711) (lf 1728711)) (node (lf 136355885383892) (lf 127557510103144) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 6567779555349635563528) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 878304194132918326) (lf 1062939679261163556) (lf 8633913990596238000266)) (node (lf 140200551866543) (lf 9372026936926361485336) (lf 140200551866543) (lf 140200551866543)) (node (lf 7852564549) (lf 1117004865827602484) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398543) (lf 3277113) (lf 9003074032256896827400) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 1144046257687216240) (lf 1071953475719888944) (lf 7010555477762724118670)) (node (lf 119311039013061) (lf 927828392979054622) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792478797) (lf 1144016568390221882) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 31337759285257) (lf 3342701) (lf 6494019607249497178132) (lf 31337759285257)) (node (lf 33538930286613) (lf 819734301314039824) (lf 8781713156148537688168) (lf 33538930286613)) (node (lf 44535523123217) (lf 954876376337989672) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194641) (lf 954876379022393422) (lf 7584194641) (lf 7584194641))) (node (node (lf 1351717) (lf 927848735823216664) (lf 1098976176351641650) (lf 1351717)) (node (lf 136351858475160) (lf 1080947480969150488) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711885013) (lf 1116987273910353964) (lf 16711885013) (lf 16711885013)) (node (lf 8121131113) (lf 950363986388828202) (lf 8121131113) (lf 8121131113)))))))
set_option maxRecDepth 524288 in
private def p35548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3ca5b90f31a5e34e4a5d90a90dd243d417e90e5089a34eaa5bc6e30dce52dca5ec281215152ee151827ea9731d8c38e54b78dce1b9485482f521e952d6108908903de0e4c1d1909b0472087aa59c40b21b152c600f835ea95f0e9409e8362a95b13dc2f586a70db952ae34387b7295320443eb54a18422528484454a79022432aa52c6870db5528e87b94a187164362a4fc78d0db5202635481f9042242240f78fb1041a19bc33e86810d0643cc87b90e90f6e12b433687110db21b6c40484f70772019c11a549d8b761f7aa4dc0690469526602693b4904307e4108908921b22e941b8838b218243dc1d187b72705206640c85db104125c64c98970a92f1bac38f5495837606e4017549383e6232446a822129230024133548f8f0243caa46c32f10d60fd2a45d0f505fa412aa44c8d928824fcaa43c6e921e921ee46a887b1206110a43cc87900215216176806304fa196411b5483907a1112a40c2bf065d51fe378871ea8fb07c41cb834ea8df0ab4a36805721ca51bc110547b8f6e43daa3cc6910e3d51de0eb9070a8e751cc87b5475a1e651ce4228446a8e307c4156821f04420e6c02b90e505e2412aa37c6a105e643d2a36c2ad03e20e6410f821d0d42015c87a82f5209551ae4c9897aa8d312b4a33c549099d5196255867f0b6612f229fc53f0c4d084602382109323267447448af8312222644488ae8f9f1f3c0a788831321518e0fb8691042951763e7852b28b95186372869d0e1219344bb899d12c90846a0c81f7042a1a2c34890f10f560842a2fc2f921c9064e0c984048423511c87b90d921e62114a0c90b50efa0844749545d8b6216cc26790e8a8b701942f55459895a133aa2bc0690bd521fe35186da889321fc4828448a8ab267c4715453a1ea412ca28c0a90ebd513e35490f0a89b1a54a1142118422511c87b5445881a4362108c1f7042208540259059071a4362108d445042207dc34a943121ee42a486c840d070243048658407081643941d0836106be1edc09d90f7071a4162a25c13b2811221e443897ea8932674464544583e650c4854420f83ee083aa18c29f280d08460fb8211041f0a0c107421183ee50c434882a9042150c60fb9445288e43dca03829f215243cc33c9419216a07dc329868b21e21df486c8375071a21148609059272a4e0c4bb943910f62354a18540f83ee013ca07420f808e083aa23c1f70d2a51160238214a887088402b904aa88321fc466496b8c9a221c4b54193832641c2356c4af00ca15a435684e0a87f1b9c132543d8e3a50ee37686ef0c4d50c61419430a87342a485a93d105620ecc8725437865e50d6464899d11c108b6336802f045a19b401787f702ee0f1aa19c8e1066150c613286e7055243caa17c8cb285b267c46b542b826e0d329fbc2c327ee42a2a14c84f08e9509e0d88428a7ef0ab416882cf27ed5096a0d8902842f07dc10b542383ee0842a10c4ad009e1a5c265541f895a013c34b84cc9107220c452541d83ee1a2c108541b933a2352a0cc2a5280d505e465899f11d550560fa800b00a20d441c98234a827049c8385411838641c2a07c697042950362fe85c0a817264c48f54098f6e0d92a03c0472805501616c8278a80707dc107421383ee013c34b8212a80325ec9ffc99311814ff60318232a7f719f401b820ca7f31bec057827ea7ef412c87a80a927eb1bdc13e47278bf618e2391c7230ca21c9a9f9c1f300ae0b1411053f18cb21c729f7c89927db269445853eb90e221ac43b8f3681eb3cb49f28f2e81e703cc00e80f4a7d321cc5e84f3d9a162f3c0698f829e731edc3ed4bb59e0e21c47854ba990e63d4a5d2d08921b20e2482c4ba3974a2ed45d185830aee2efa5d2cf3917462ea42bc8ba49e733ce479e857b1e853ce62c385811e714f9e86c84a321954f96438886510e63cc27afcb7917921f2c5ea4bb58b1216142bf8f5e97632de461880771ced2e8e5d88bb50afa2e8a9f1c0550d3e08829f0cf0918be0f8473b53df815e189a053c5d7014e4f760558626a7b707b42ca863ca7b302a43788280a7af18d442d86210ad54f562eb8626933326649e9c98b12594f4684d90b5055e42a2370c6030b3e18e236fc6e10c9e1b7a9e7c32b062630829e6c5a90bf617aa9e5c2450472422a9e4c6050c754f1e2c685210ad94f160d581d88a0b0bbc9e144f78a0a13dc2f553c38dee1d6a9e0c41706ce198414053bf8df209f29ded3b30ead4eee21693b9906220bc33653b7a72207840da802e8a371a7c11145158a36176428a53b5895a16ec34984ce97cb0ab40688be4a7671bd4379862697cb2f7406a8be4a76306b40d7802ea75f26844a345358a3e14d29d6c6030b2218da9d5c4d50ae14ea626a85910ad94e9e416885ea74b165c31b53a38a42152a9d0c7f5105a218c17a842aa73f424c8578249216d1d7e37b82808ebb1d7c32c875ca73b18cc2fc816107de073c9cdc189273322c44d288a6a72f0fe430681a2884f09e413e81b10df21bec3134425884e189421253958dce1c229c9c69d0dd21cd29c8c16f0366078236bc6870dad4e3e0db81daa71b0d1c1ce538b8ede1da49b153898356076a72ad3891caa3ac41e88e6ea713315c61d83cd186139561f083d51ca94e1e87a90f30ed642d29c2c0a1014a189a165c1f30596102c132538382760d8a9c0c1ef0411) (ReplayFast.packedGroup 6 0x133c29f81fd042242247d8828b052e42a487984230de209f445280cb06721c8a452c5430c4d1006108813b20b2133c1ae8135174a1004879947321ee1a341089089006e07bc3eb87dd102216c4878814f0cee22941068961118951ce1089089006e07bc34094ea880304ec1088ba521b241642678407211207bc9fd88c113262414a39813b04222e9484481ef20b24fec4608993120a25ec86c8135295a532c0bd8400a997084484481ef27f6230c4c388a3006e0532a56c211211219f42678407102243c43bc8841088a4e5424c90a9082e4392a54c23f21355286a0d8266a8a32044a54498f8d0e1f5a267d4e903fa084484481ef29da0e4c1d083a321ca426c267898f294243c433b869f047e082445e899d1192088c10f8057055a0b0c168904b2152514487a54a1a9da0e9c1d281fd1f62528487b87b728122044343813b29531f6c2028601295a16faa50d4a1099d528e4278f36931f07f41089089006e416409d94092945133ea7683a321360e8487283a7074a0e4ca74853f03fa084484481ef1f62133c1b294090ca6199c3de90f70d02263c1068207006200ec01b823f21d2416487884f70382132ca21c5410c4d263e3308211211207bc45e899d1192263c878869f047e146c10f8057055a0b0c82590a901520a024c7c8c3130e263c460899312f6532c86c44cfa9da0e8c84d83a121ca0e9c1d2839329d214fc108908903de005c016813502760d6c82c8037099e43dca2187dd0b62053c4518987118652a41065443842242240f786510cde1a1c10690f1117a1a7c11f899d1192510a267c211211200dc0fe81ef0d02083445e88c3133a261c46488a3029e16c42d990e9099e194434490f10d3e08fca21d443043e0b0c85444cf842242240f78fb1099e133427b90f10d3e08fc10f80c927ed53b6a7481fd042242240f7836106be1edc09a813b21ee41643408037071e53ae10688c3130e228c0a6817b07f553a6108908903fa14fca7190a929cf0a2c86c54e3a1b20844844829729c5539614582972152538e87980a30de25352a70c2db21ea412c35094df80ae0892a6ec2c308160994131864700120892a6dc6e70e195366352866ca88707f4108908903de510c140802501520d9c825839300ae088aa21c211211207bc15682db2885535e1728340a9ab0a6c13f54b78eca52daa30c76528c1532e3d6865b0ca60844844868129961b643fd883d0f99532e10890890d021d8c3ca879b21ea43cc42294b6a72f12ac2d984ba8a7f42d410890890a7e08e484d83a303fa094487886a9046a019c034801f1f624e5c1b154af83de0a1404c826311b2264c460820ca72f194c3dd85eb102a100430586dc8a7f42d40fe853f0746532c2039397215252bc11a82112112196c35786a921ea43c433b94d6a95f101c03194af20954e5e85a853f29a20ab4108908905de0bac87a90e521b20a443ba9396a9a30e8c0fe94d129aa08baa6bc1fd042242240f78285056a1ba413288d913262304104803727064162a6ac3a329a707f400f8362a9a30e8c0fe865b046152be108908903de0acc142809904c623644c988c1295d52c6a588236891b212c24654cf83fa19643308237299b007c1b354cb8a7e0e8c0fe94cd2962532aa66c53f074607f432d8360a8bf0264a2f54cb8a7e0e8c0fe8234a99343d487282cb8dd20b2a9cbd397092e531e45f9455065d517e1089089052207bc13394bf0dd2102ca2f90f4a97b07f415694bd2987007401282370cb60d9aa5ec2ad03fa530c11b801f00c60d9c8258661056652f2a61c2ad0cb21abc14090f5056a42a229fd0b503fa426c29f82ad05724f4415d82b7209643d487280a90dee105c140453fa16a14fc4ce88bd295f4e5c86c54a98422422434090f70f6e0844844866f0cee52a4878539783fa084484481ef052252d487b87b7295e530c879867d040e08245d2803100764e0c09d90e90d2616ec0ae87db03864e5aa61c1fd0f6e52bc108908903de3ec43469467040a08245d286830cee4e0c87490f1074e12b402685bb09ee1332a33c68d04224224018803b006e43a482c84ad0b76519aa5ac1ef0d020e2c103453fa13642d4a5a853ea96f1b9438454b59212235446481fd042242240f78393296a0e8410e869b0c82191c35090e50002002402b90f52096520c1048267117e42a44cf86f705ea02a44718281080e436424b832f08ea1d8c4258758a9070844a6290888a7f426c85a81fd0422422429f835f06c61edc87b94c504224224340840703de5174854841721ca436424b838b040e23044c989052905517646a88c904ca098c3238009044114fe46a90b503fa084484481ef004a005c0168135027e04ec82c8037296e530c1b086530cc21eb43de87b721ee1a041c7820b1182230c4c9898712f6228c4c794c721b20844844838f0d0214fc879884528ba1c3229fc21121120e3c01b8fb1029e16c42d990e90a7e133aa63c21121120a0c142827f2151530e10890892986531614890d8a987101c108908920b200dc0f782652152105c87290d9174a125ca608204a96f0844844813b20b200dc46a88c9213642d40f786430c8e087c110800900ae412ca5b8407297e42a420b90e521b22e941488497041653064608993120a110aa5fc1ef050a098aa5bc6e30422422409d9059004a07f41b087b721ee)) (q (ReplayFast.packedGroup 6 0x27ca09d04b059a0b1487a909b0d5e0ecc11b43db855a4edc1ed904aa76f044ca3b80ca87b70b3487a87910e450b5616a83db042242247d881b121b20a5c14590f32152108c452941307b6202420090cb03fa084484481ef01464364065837d052e00c402490f321d21bc4341827d05ae133c84d88c9047651d26dbc2ad05ae0b2c85443dba1ca202420090cb07b612746d843db8802432c10894a921110f66a3d90d885ab0b5487288090802432c0fe8211211207bc1ed823b04aa36dc84d90f12152513c82582c90132436424a94e5081630241318d9b07b2235c171899f21ea242ca1447bb83fa1eec1dd94cd04690f6ea8390e485ab540c87281fd21b253941ed90a905aa36de4048401219607f410890890476095484d90f10d524eda1edc1fd29ca100486584951012084484481ef1f62102c68d823b04aa426c87886a9289e412c16480991b36098c17188d721ea267c48583db072650a21edcd1b03fa36dc11a83db003e01a40338dc706ce18343dd85eaaa131abc8258063046d0b56a3d88bd117e26744cf88c911fa0b52a72c21129ca4222a83c40121961274a818d3aaa0b1e6c34286a90db14ede16b8279003a08ca16ac17b2a0643944048401219607f4267827904f6007400a8025005202a433086f706ce412c87a839302da0b541f993b71b36114464e55038802432c108908907060e1482c944b21ed54060fe83b30d520b7c118544b83fa512aa7fc6e9292521ee0fe8211211207bc43d8231003e018c32d86af06ce412c87a840701321ba4166826aa9c343d482594dd8dd20b3404c8266a7cf07f41af480985060a6c85493e72136202403182e110f64362a64c06310f721ec20090cb042242241be947b117a267446a81fd046608bc35783b32991513e17086a927f921ee20090cb03fa08448448255289e08ca404d3e721360a6c854904b10120b2416694dd21c9202614d90a901324f9c84d82830802432c108908903de43641be880910f651ec45e899d11aa099c37494dda1ea1abca70547b842242240f794dc90f70a0c108908903de4394205826311b2264c46082070cfa0a9c87948098802432c108908921b20df49f3909b10f60a6c854828303fa07bc12a90f10d52538487284950816098c46c88d51326267446089031012111401d82a721d243cc2568689108a51ec33654fd80ae0b140f794fd04421904323820729f253b2a7ec1ef1192232c4ce899f117a235c103864329d9537610394b5040a19f487b946721e54f9e20090cb0422422411d82830802432c108908903de43649f3837d054e43cc33e8841040e112622488c0a9530df486c53d78bb2176c9eb4907930e241a1fac1ef0cee201410383f5117e267c47e487b853642a414184012196084484481ef0dc60a9c87990d90cfa0df443d909b0476081c45e899d11922354a5490e5292643d417394ed2096044c7d894dd08324ecaa6ed07103ae537424854ed81320b1413354dd8e9a03caa49c2c70d42524aa54c39929b921ee20090cb0422422486c837d054e43cc33e86e30cb20a6c854828303de52a4106800329c2439424a840b10f609a2a70c1fd05be0ecc11854a9a1b21b8c1418211211207bc45e899d11aa52a4134840727ed52a64608993120a10048658211211243641be82a721e6196414181fd0132412c03182e1046e0ecc8728495081651464208444a7ef1b8c108908903de09a4133840b055a43941d994ce90130a0c20090cb042242240f7820d040a19dc11d90f11012426a5d2c8410e1914fe0f7823b05a2087a267c21121120b5c16c909b21ca08eca364401a1b210041d1909b074243942678359074e0e941c9853f03fa084484481ef1f62504482c8ba5006e53f48548421084653fca288283052e4fdc87980a3114a1bc413e82dd05b643d4a76904b0d421c8402b8685044a43c4464823f28eb267445e820aa8a353f48548211174a4364203908903de52a445e88c1133a264c464890528a243dca3a93f71b2e0b74a705475853a51d2a28c211211207bc7d8945121e208fc34f821f05364fdaa7fc21121123ec4340867729fd52a6108908920b200dc5d281ef1f6252a2a7ec2112112416401b8ba521b207bc7d8828b29fa267445e94a9841a52a434094ffa1e2514487b54fd91922354a6e42cb8422422414581ef0596098c87a809905d2412aa7ad4130685532e3b18340a95b191c11254518d0e5142200c211211252b48798401052e4362200d4ad21e60844844840129f643dc34084cf080e07bc86c94f5108a53f4a655477802651dc07654fda95a43cc29f94fd053642a4373840129f643dc86c884529ea08448448681099e101c0fe81ef000600dc134905911b24e0c4c987ad131a1f343fd83fca9fb52b4879840129f643dc86c94f5108a36d2a7cd41b117952b626794f9036252b2a7dc1fd0f6e0d8aa7cc40129ef07f43de8362a95b3ec445294ac9247258449154ad8a7e0a9ca5654f583fa0844844838b28f60d8aa79c71d0d1a20f487b54f18d0a1c72a77d449117953b687a90e5042242243cd90f1274e08fc24c884f1ad153ae108908903de0ab4173948704c952a610890890cee07bca5454e983fa194c1b154cb841a23044c98905088d52a61068209104252a2a56c40103fa0d8ca39c6530cc21c92200c025002e04fc20090d90506) (q (ReplayFast.packedGroup 6 0x1e0f783790f62001c106440185aa23b446080310422422485a824d04720944865909b21e20ac48608211211207bc22290f706f21ec41068005080111161d483da85ab23b401882b12182084484481ef0c8a080c16a9059026e1006a22835287b720441fe42d58422422434090f70cfa43cc34190e9009a15249da403185624304108908903de0b5484d82df05d60be417b90b5215243d482582850dd2537446c88df1326243c460897f07b20ddc1bc836b20b243dc86580310cde1a0c33b90e921e216ec40887de80630ac4860821121120f641bc90f706ee41640f78209006200eca3390e921e64e1c9da852b0e150b5616a90d885fb07bc46088cd0412000410e42d585aa42a415890c1042242241b8828b05aa42a4108908907b253f445e904b133a0bf4a7f90f4800f001c32642d585624304108908905b20bcc85a90f50d4251c4464899d117a531415890c1042242241ec82bd86e24362158c211211207bc20090cb05aa42d412683db2a06202422288bd133a2324158909b057a1234872872121520bc4a37904a8e43123487282bd0562426c1ed95031012111445e899d0802432c108908905aa42d412694ff29fa522a246c2bd055a0ac484d83db2a06202422288bd133a235446484012196084484482d5216a09340f7839928da087c10e90a90c8e524215ec4012196084484482d5216a093415882bd27a20f6ca818d2e857b1c8482582b121360f6ca818809088a22f44ce898111921004865821121120b5485a824d03fa07bc15e80a927b24394140875f270e1b8c87a82bb0d42087c399839309191c86158909b07b6540c4048445117a267446484012196084484482d5216a09340fe81ef057253f402b90a904421a8487a80a30ebd0ac61ed95031012111445e899d11aa07f4108908903de0ac487283b310f6533ca0987210502412c85494dd21ea1abc118487b856243941ed95031012111445e899d11aa084484481ef05d60be417b94e121511c86031822e8563202439090d9057a42a41ed82b10726540c4048445117a267446a887a90130b54a4190b48e430b5485a83db05620e4ca5e84012196126ca8182112112093422288bf133e238c19793f72152202482582fb0e4120261ed9503088a22f44ce88d505aa42d4a5e8808a7ef0f6c16a81fd05de50149c342b18802432c16a90b509360f6ca818211211209340fe81ef05620ab49fb90a905de501487993870cfa0a4c1978419040d501637880a329754fde15882ad0802432c16a90b509360f6ca818211211209341428445117a22fc4ce899f11aa238c197872105f6412c404d45f21b11c8640490b48563100486582d5216a126c1ed95030422422412682bd21520a141588445117e267c471832f0e4220263ba90f48e431004865821121120b5485a824d057a42a4158849b050a0f6ca818445117e267c471832f291e1abc16a90b5057a42a415884012196126c1089089050a09341ed9503088a22fc4cf88e3065e1d8c45e899d12121bac3ac884b296611d215ec40121960b5485a849b057a028c1ed95030802432c108908905aa42d412681fd04f21d7c14082830de24e1ca6384448833515445f42bd87b60b5485a81fd057e0af4a2943db8802432c108908905aa42d420383db21ca126c86c837d0522530420c453f87321a8429f44458802432c108908905aa42d412683d888331004865821121120b5485a824d06fa51ea1edc4070802432c108908905aa42d412681ef082e106c20c90a921b20a141be947b117a267446a83db21ea0ad4374826487b71004865821121120b5485a824d21b20df4854828528f622f44ce81ef07b60ab417c945d21350f6e20090cb0422422486c837d05aa42d4854828509420934a3d88c11326241422288bf133e25bc45e899d11aa3ec41ed86e30c86191c37390f30e422294a7947218802432c108908905aa42d412687630f1a43c440286c287b70b5485a8211211242a414281fd03de09a4132809927a250e4a8440ad815a189a16ac1fd07b60b54a7290d885ab07f440482d507b64edc854872121b14ede05194048e4350a41ed950328f622f44ce88d505aa1c845d2c2e7290e4eda390cba521e650a41ed950328f622f44ce872127ee43d437494932992426a9fbc11310121e4419f4721974a43cca1483db2a0651ec45e899d11aa0b5440481fd042242240f7904b013253f484d83b327ee537487a86af0f2208dc3ad801f00d20d9c2b686530a861c82a09c1fd29852e96a1483db2a0651ec45e899d11aa0b540fe8211211207bc37393b7174a007404b809f2826099a9dbc211211207bc15682e504ce02648254ba590122e9416a94750dce50a41ed950328f622f44ce88d505aa07f4108908903de0264a7e826721360b341d990f50d5e52c25d2c6e70422422433e942907b6540ca3d88c1132625ec5d243dba8520b5440484012196084484481ef080e105c85490d906fa0a2ca3d88bd118226744c988d512f653ac1ed90f30cfa1b9c13480970132412c9db8ba58a562e921edc2d5082e42a4108908921b20a2c203840121960df4a14947b117a267446a94eb0832106c40481ef1f6222941ed8263012e0264a3ad3b7209550a616a840121960844844823b04aa426ca8090f087b73ec416a841b0832229420b90a9101207f415683db003a) (ReplayFast.packedGroup 6 0x439415681ef0c96099485482ef21ea1dc4197849721b1001615e8031001e42d400390e5055a0ac48608211211200148658395049a126c1ec88bd117e26744cf890911fa238ca468474800b0b2c87b82bd07b6426c35481f9000a00c400790b5000e43941588fb10326203424f8e5b1b6229b469d83291ce239b441d86cf21e64ee438887bf0cd9064e15890c1059643dc3d8821121121a0415e83db213600c41fe86a905624304108908903de3ec41c983af07620d3c0c988ef21d2261c01d820285970af41ed909b0d5200c400790b5055a0ac48608211211207bc7d888110d0e1b641fe8393075e0ec40c990e90d0600ec10682cb117a003409b899d20b223541aa94bf0f4e0bbc85442bd8562430410882bd21110d5634694670062003c85a800721ca0ab410890890d52204436c86dd06aa1f7c3c684e321d216c424f90f509561a0c42784bb08ea2494487890c800b003c85a800721ca127c00243db801e42d4108908904720ac4860800721ca0e6c01882ad03de0f6445e899d119223a410e800b06990bf64c888bc85971aa415890c1042242240f78fb107260ebc1d8834d032623bc87489870d06080e461820c800b00c400790b5000e439415682b12182084484481ef000a412c101909b05f60bb487a90a90dd2099446b899f11c61dd41994203873608e419688e51326080c17e4005801e42d400390e5055a0ac48608211211207bc002909b073608e402b832d286a0872002c2cb000a432a1aac69329390b5634286d88597003c85a82ad05624304108908906d60934196841907b100164108031001e42d400390e5055a0ac48608211211207bc16a90f505de42a404c94bf11b2235c4c9899f118223b447182cb21ee1a043d8820d000a0d4a16ac1ef0eea213c19988e511c2264c4ce88c111da260416a820d000a0d4c32586490e650b5632086430e650b2e00790b5055a0844844832d066608e412887630eea426c87890f50d5e09ae40882258d0e1b620c9c68909ee1b72018c00721ca0ac41ed90c0801f001c87282ad05624304108908903de064c87b83790d021ec40078407082642a40fd82db05ae0b74825909b21ea015c1cd86a1044a2324465899d133e22f44758351000a538c106400f856243040c990f70f620844844868106f2001c87282ad03de3ec416590a90062426c0fc82e305c20b5487a904b013209ac46c8993118223b44b3834f06a60e4c1ca8005001e432c106864d051a1a6c34e90f3046a43c4a82806900ce203440a85ea80630b2c85482b12182064c87b87b1042242241bc800721ca0ab40f7839b069e23bc4c388cf11b60d5482582e921ea1ba4350803086ab026402b94ad04d50b2e15890c1032643dc3d8821121120de400390e5055a07bc16d82d705ba412c84d90f50736015c350834f282e08920c9c21121120d540c9866f0cfa19dc87990f10f360b2c14e947e85970d540c9800721ca0ab415890c1042242248548413091a412c170909b05960e6c46c899304050b2e00390e50562430420982ad05964362101c6450c8207bc46688ed043e080c1a7448d800e439415890c12152104c24690f5042242241aa81930cee43c433e90f3055a07bc0668099061209aca8288d911ae20444c9899f21962334485884f099d12361aa81930c82001c87282ad05624304108908903de0b7417182e92152426c82584130736015c04c8225285e09aa1aac00721ca0ab415890c1042242240f786e30c8e0b5484d839b06aa43d416e82e9091a42a482590f30826015c04c868d0f220894465899f11ae098c200c2830e3d0d5615890c1000e43941aa83db881243621aac2ad042242240f782d52136191c15890c1000e43941cd86e921520b6c8258057044a232c4cf88eb0c960af41a742d585ae0b8ca4390a88327001c87282b121820b540c9839307360e5484d90cb05c643d434e83db21e1064e34d800721ca0ab415890c1042242240f7819321ea0b7417182e92152426c82584130d3e015c04c90f104d61a1c3ca88d91326233410e823b294e1b620c9c649000e439415682b12182084484481ef0d421a7484d90f105ae0b84854904b0826026413588d9132623b41aa834f026e0dac82c90cb1022064a16ac2d521e6123420090f4891b001c87282ad05624304108908903de0b7417182e92152426c825851b0736015c46c94410449100616a90f3000e439415682b12182084484481ef091a267c46b851b21520b6c16b904b2136015c1cd8225119a264c4c284008a3707bc209828d287d133e00390e5055a0ac48608395099e1274854841308e9123616a90f3000e439415689830803213c3b3873285ab519c20090f105aa4362222c84f0eda1cca16ac00721ca0ac48608211211207bc1b882d5051642a416d82d72096426c02b839b047e146ca77820a8803519c3cd90d905aa0a0ca7a42d585624304108908906e2001c8728409055a07bc10688bd133a232446a82651b6e42a484d82db0736537c8254031844a002413540078422422401890a929ce001a018c0310422422416c82eb216a08e484d40078062084484481ef000e264c46c8ba5216a08e484d82f905ee5382003c031055a0ac48608211211207bc46088cd12ce0b5420082df05ca0b9c84d904b21ea08ec11f80570dd21a8486590f1044a0e4c00383db21ed)))) (q (q (ReplayFast.packedGroup 6 0x229c278810b04b6529a2decc0b08ea36c42de48aba1761d9c85c45bd88ea18145f78b571ba60ca46058075068618dc31d81e3194205846de80931f4e372c35e90b70bee15d4a538b59115622b4408899713162274496810b09e6034c2598dcf0b7a1634a0b4dbd8c6615d49d285911b9a373c28f80d3021622644d288b1127607240e78555034e112c394884f1b7a4e9c6ec54a783c6529c0c44db187ca36c2a53c1611941527e0e486170aa5527600f815ca93700f40455493825e024a28dc7f30a35519e0a59466a9231a9436e548f816200baa46c387071e49a2a45c4fd0bd551ae2cb8638923f51ac48f49a39232268aa43c4d30a6a13bc410c8211265520e34586daa8ff21ec276547b8c6605840e5492b920a0622485c997125522e645c890b095151de48884a891db264c47654758fda0fe440f547183ce349aa2fc07928bd51be35f8079096a13caa36d3b5124d16de2d385b6a8cf1f24390545fa70e042c49589971139517626984f0a8ab4ed444c53d18aea18cc69585930b32514c6e58dcf1b9a249c06984d30a3e26949e854539a56164c6e593871b9d51163f683f9103550e640f86a70bd550a63f4881a9b3b11cc6ce54179b9a12d46e8488180222584440541182c20612a06c23923bd4fde2788963a7a622b24a6c589261924664b1894c9143246445053f583024f66482889ca1430194078508fa1f6423c11f90a0a7a324ec2a953b5934a24ea9cfc327064a2d725acc475012642bc588c07500f2303247ecb5900f62c420c5c1fb11f906060c585cb03014e3e0f2909a9a2f205c68b9058a71b241448a43db8b520f6a9c3c6bf0bea01e4269857f09e14c8e3f586c9102d480e2f588170daa138287bc7e910b943d6950825f273d0f062908626877f0efc2f483c0a1e7169c3e285b89203159407948f78b52503220ac41511ee268448050c18b4e12d42da50a9807a032a47ac9a511e9426e303863a8e9f1d3c6db508989a625464d289510ba936de3f787f30cd934ae2ce8d298c0618da68ec371235525064c5894088eb11d46948d2b1a3934b603b81889a5721cc69543d38fc60f4c9c64d278b4218f2691c481271d23ae9dc88ea9a4316b431348eb88ee10a4215835911d5347e2cc86369a3701dc0c148bb923222ea4c6d20124360e148d648f9932e23e2482c9971155235e3f587e70cd911d668e847511ae34b23e6c7cd120a264c4c6447588ea347268cc82b105219b268bc5ad10521efa643c82d0902218a2e0c5a90b8128ee342871e9253480c25091e2919b16a42de447592521fa44668605102e28ec42d84750f2628f60f6863e94771fa44668605102e28ec51e882920b224a25f7c1ed0c750d7e09d835e974b4e640c24b3d82c2232223acba5190e2cf43f488cd147628f423a89a5127624a44bf8d1717de216c414908897df1fa446687290e8e348c31780d50c0a205c36a8d1f0afe134c2ab497f891213de3a48860812b13642f540938126004c04a44758fd22cf45d28c8717de233451d8a3d1222181440b881b079613dc225885d10c220ac41486a31a5619b4367847489ef12a449487e9147628f436784f710522174240897f1a552fbe1898d211a2e12244304ba5967a1fa44668a3b147a34645f78161174a20b44148d1b1a5610cc22888c9116226944888db70656349c844c605102e416636784f6974b2cf468c8bef1a5605843f488cd10ba216c2258d21174a22c44d289111b6e10cc68d847f067621d441e88411a4e4c6c7d8c6050f1e18da6dbc8cd09520f2c302881a9a4b1a8c342949e9a3334646954d2186560c4c69387491a2d2e9631988c9039e2e9468d4d198c1a071c59e87e9119a28ec51e8875102e349c36784f71a3220a421e885b0e921d1c3ca8d1701e603441899130974b03440698d171a4611fc3aa8862919b23344868bee93071adc4a3c3cb103d24a623a8d2a922f1d3c3a9866c919b347448b8d2d147628f40bd86051a56233469287d10fa618dc23a86050fd21d0427b85990b42218442d881f10560fec392848506761e8a466c8cd130617cc695862b0b4e18143e085b9128e268449486370aea16642ce85a10b26348468f8b3d1a4612d42698a6d80ee13ba4c1cd2b08ea34724bfc4331a35259e1a393228e831cec3a0866c92930f441ce491791ae3472486c1eb27911c862f985a70e41242e4b189169213182436a881e91fb1bc413e48ef82b20712475c2770cd923a623c8175271d235e4348d2a840711ec10148d5834e20943198165068e118c20a8901134222cc0e5415782ae054c01748cf89aa1462466c14b1a3123263198451034e072a460c4f310f7251c410c9a1125120264cb89488e4316e40c286b3928e2684454451b8d46216a27bc7e90d9219b4415873b10b5133e069810a897f258c45c448d91622694488447590ea349a0dac1b503b5082601d8208883317f42df43db897e16fa1ecc3ef0bf206221cac0a305de4fd21aac07f059723244ce888a857b1acc35885ea840720b40c9c7f510b900c633987ff0d85003e0fc86b32935001e3308665027e0d92002c2112112003c85a94c50062003c85a82b12182084484481ef057a0014878825107b222f44ce88e9000e0d4c09b941120b1001e15e800f216a0844844800521e209441ec88bf133e238c45e899d11aa0f6c84d8031000e) (ReplayFast.packedGroup 6 0x246447955618b3218f2a16d42d11c554960d89524aabf130c0ad8418aa8b5514288555d8e521e8aaadc0750301556630486d50a2155360b187cb2a99555e1ac87dcaaab005404655538bde51924c9c075021525ae054899280df0c5c085401192d601bc00854798de251e2aa8c79d0c6d553e2c9874b0f5155361e88720aa97028c13e554980ba526aaa3c363004a005c065554580865162aa1c4b10c4d55063a493a6aa7f01e4085553d88e654baa9dc4d301aa155aa9cc31701a2042aa9bc6a31a3154d642e88612852207c41588292a671a8c343866caa6311b4a97c0d1039d54b623381ccaa571a44a1155298d1a549e375866c92b7256c49184b8aa4b20b421454e381a6538c2aa552384ee10aaa90c0d30209547e06981c8aa3b08343a8c925118d16f62de86070c7607ac2de474d8ea21d34336551b8d1e132aa8cc4e10bd5545e069939eaa2b16d4a2f853aaa2718a429a945f0b6954464128956a9cf539c0e4550fa7da0732a86c693098d266e45d899aaa1720b4431550989aa15aaa83c2f52785541628f8956aa07012426455018d261332a7fc0d303990396269855081bf078406f80e5005d42ee26990baa747163c9d154f58fd2207aa79c7e910b553b61ac87bea9d71a5ca2c54e78ba6154aa72c463034e072a458c16b1161538e30b81c8a9c317ec31d54df8bca15caa6ec48703b5230625a8629118216daa6ac0490995060e0b080d3030653364829484a993027c06554c78bd2076aa15c59d2855531626980d3290a242c27853e382964f8ca6054c38c0618eaa60c62b02961f2c2dc54bf92565212a5ec5d3031152ee02c808ca177034c85d54b7890252ce416885ca8a706c44169452a963217442d844b0e52073c2aa94af928222da04ac061012952b60a58720a9531acc0c054a7a70a032a2eac5d527a613c239ec5250e7a15aa4b0c96112dd52862118626a93f00fc046548d89e621ec2da5485916a24fc85d547f8ba613baa3ac03d019600740464567a766159c294546f82c60f740c4539f89a6154a291c5230c4d05de0bb939ea8d7176431b5465896a16dc299945f926e252aa29c85b0aba189aa27c629096a51fc2db482189da2084299543f8c0a2fba0b7c16f005d50ae301863ea82f1a4c26547df8a4215aa3ecc7df0ca61f62a0ac6050c7d502628f8552a80b185c2a953fd8cee4e029fdc16f02814fe634484caa7c71acc0c153d18bf618da2a8c51f0aa14f2e2f2881ea78f013426553c18d6616da9dfc6050c6d4ede01f80430b7d4e960bb93a180be17aa262c4c511994e7e0b8802ea70714cc2a893b5126142ee317949e9bb315fca2f4dd7856652ba1fac25507e926960fc9414884f07ec21344458d3a11124d0c1fd2781267e23b93a0933b0e34a46499786324e7a104c6830411264e0fd9484931719c4a5b498985364eda4c3c1fb29a926060f894ec92f3090c9e541f583ea50aa4bac24b27c525a60f9943e92cb07bc9fd41cd8c66073210ec1f104390d460fa8350869f07d41a7435383ea0d4a1a6c1f5069908860f88220843f07c410f426783e6099a131c1f304c509a60f9826884cb07cc13244b9895612e225dc4ab097512f625584bc840f07bc103420d83de08322a9c62f0aa516e62d385b88b6b169c2da41d18c6607420e4c6330391073e31981ce90a318c442845598c5e15622abc62f0aad154631785508aab18bc2aa420b83de082a102c1ef040921f64c9887c911f264c447491d933e247245fc99f117d25864cf8978926f262c49b489f9316227a442c997110925564d08954926726844994957934a255a487c90f1311257e4878974924b243c492489792c2225a448c961112123fe4c388fe9147261c451464d933a193243cc99d10f125764ce8980912b267444a464d92ca19324adc9690c9918664af861892b3257430c495792b218624aac95b0c3117564aa85d492a7255c2ea488592a61752008c885002121f643e80109bab0a3c37381f310824e54a5089769ba71a7c111c1f10445072e0b28633039537463db813d074a0d8a6e7c60d28e90d7e0fe835e883316a420c47bb8d621eea6e6c03928c9372e0f994dc9b7b07e49fe439583f60e526d8c1fd2811141635785049b3b07ec9df475f83f61d7a10ac1f70429131e25684c6899b12b426647bf8b5a1efa0a0c5af028108d60fc8234846f07e411b427983f609e2119c1f9046508c60fc8230845f07e411745c38b52170a2dfc5a90b7d14a62588528899312b426444cb895a132a270c4af09c10a060fd828084f707ec13d427f83f609fa13ec1fb04f90d960fe836486cf07f41b3436383fa0d8a1b0c1fd06c132860fe93829817180ca354b5983f650125abc1f9289d24ee0fd93f8925b180c9d248b1805e055c0b3819c8b7b11d460585bd1baa2d646958dcb1a4e2d5c458863b0c7a17742ba94530b2616649e889271b9e373465089a50c5e134c28f93c5127603342a948b19a4e2d5c6958dcb00f617e41f881e3294e328445388ad02c24f444d2898b0c6e22c449685d90bf64e1c6e88dcf1b3a37342c2946e9b3b18cc9e38521019a15ac0e787470e9636746ec4d2783da349a5acc5bd1baa374c4388dd68b7b302c23a860517de18ec31b8b5703c615d403a8ca10c6616f46958d1f0b26372c6e68dcf0bee134c28f80d30aa624ec4d289271132)) (q (ReplayFast.packedGroup 6 0x56eaae1c6f72b855a3e0209402a8531814a1454dd82ea5372a60c5f3298108260f78208931307ec4c4568d8bf616fab45c1eb213517f62b8856f09ba17f2b44c7f30fde34643a0885ead0f4fb431988251192069c2e789568acf189c055c0ab0acd59ee0f686e0a707147c9c148078fc60f74403406f80ee01ba494c4ad0cce1954b3d44979252125424b91dead0b4b94987828726bd5a0eb41968507020e2c9395685a66e4dac1c2927ead074d3c94a837d26d55a062ff88cca47f17ec4665093895a12bc32e86550c06167c36c8510a11f424c847824b04ae48fab3dc7d711994dee4198626a6f317bc2fa8af0a5774de4986876b26f5424e87d92bb047a4a424bcd0932cf625e491d824f2139107620e8626acff1614a30567dab8e0aaaa7fc46b29fd570630095c0acf7424c85b9259047a4a82aacc4ad095e5562b3cc5ff0b7d59de30685ab095e1fb40b685eaaceb2ac425a8ab6ace72b8456a84b515ed261e0518986ace3573438e86ed10b559be0f6863cacdb16ec266566b88fe52cab34c6a30de619b2a9ac6050fd254d25add6691b4603445ad566981ae034c5a955d381521bdcae95667899a152ab32c013003a032aa34c0490d1e51a239fc7450e7e19b2b31c7311e3d598613c827b002a596ab2fc0d519fd5596051956492eb07f40fd842c8f7f1efc33641f183e225d217ec2fd06a555260919548acbb0174045565b8ca2085ab22d645041559660518278acaf047417280f2acab1ba41325653875259463548230ac9f069ca3d564d8d16592e0208216ac9325744b65647918a224403e564591222312b0dc27104de08acb0d8234ac871abc11a56418a1a023a115c65d045600bab1fc6a9046958f602e8059060558ee67184b519b95846b088ceaac7311ac74e56378d5258d602e8234ac671b9c1335631918e221c3845425a84a111ab17c72b1c7d58b63578230ac57018c117562988e63b6ab13ce2b01a62d9a9c9c54f2725589602e8232a85b01741174333a85a0ccab11c6a9046558863b8832eac3f53bcafd561d88be11642298cc6ac37008c336561988d635a2b0bc45319355856238846519a1584e02a95f6ac23118c76d560f8d5e08cab06c399043d582e164809904cd582602a8222ac0f53bc10356058dd2099ab01c6770ee21a74acc8206ac031dc4affc69d0d8957f620b848eabf7015c16995f69a631b943b388410e1132266988d3708d63222afcc45f1ab157de3508220abeb0264aea47138e2619b2af9c09f01dd57c602b869f044157be054875eabdb2d445a1886d169957ae36295e992be234aaf3c05901dd57963578dbcabc7183440f55e186fe0e0c94155df84a2095c85755dd8c12183404855db81520bb413e55d980664e02aebc06900c615b2aeac6e9056a0cc4a168266aba70bd413e55d18c82191c385518daba246341c4925eaba30dcc1b89172ab9f04f41da8362ab9b1bac38e55cb8e86136c2b555c98a0e1a2402184ccaa4307aca1555158af65482a30c5ef2a2922c6342868d102d02ee33894608163056430085bf0b821a4c05d80c10162132c04488b10339571e0518280a45748ac8f6877d244d5716150952aab870b7413e55c182b216faadfd5bf24e248ec123908aab7f56fc11d8253213956fe866823d254d56ce0e185bea127424c128824504ba41e2849d5b304ae08fc84955b3ab6641f2981d30325b649f414292faa6074c0c143829124954c0e92c828b258d4b0637b954aa50f08fc1035253a582494c14592f4a4f34c0cadf9287052a49e2adfc29105264d52981d25326060a5c97a55bd8d22085aaddc2ef046156e61bb9180ab6f163431b55b58dee09eaad9c24b245d039e42f88610fe63462070c0e701c200baad8c04b009e16fa4b1c6510eb5184e45b8941116a18cc30944f38bf21ae403b818912c613ca309c0d309a622143098552ab5f1d549d355ad8bf20612ad5c7d70d2616fa2fec527005d0f6e2fe83daab5317f428c55a7828200baad2c27d0dee1bc43d355a3808a01242df55a19b6e2182acfc04728c5567604f80f08e9f21743a7885eab37194c1b055998d8a257c463548fa3ba478420691caa7f706dc0ee48fb8cc21f6a46ac43711a91d4605d948e897f1d4425c41b383664fea20ac1a7086e209420a43d388c605941e981a711f612fc0e8559783560712acac89112e5564e28f8554ab230f4cac294e48e43052c390558f84da1092ac6c62110bd06e60dc836282df05cc0b74415868e118c20a83d2a11318bc844558b8e921e8a276c90b0ffe13b22eac62f09a61752ac4c59b0c790f4e0b283d2aa9b052caa65587835a14a43135585897e23eaabcc1ad0389545631484b52a290f4e23183d28e4318ac39048f381f644622dcc4d32af10e462dc88f30721560e2ee863aab030a14149829125b955fe145828d25f95276009949caafb012cabdc695042d2e960b08ba528f55196314851f289e1de4a32557980ee060aabbc6290b7155b628484f90bd51a9635386a50bd555ae314853928be16e2224c449040d559eab6956706ea55aaabac163030955b690d956d23fd16de25a85b6aae71f245bd554d8c565532ab8c4b52a2555be04c82b304c555b61b891b8aad70e2c8d45567aace47caab4c5930c79559e1bc91acaacb0a8c0c5556384da10aa139c2730cd92466022815c91e7) (q (ReplayFast.packedGroup 6 0x24829d1c31f064a11d22c7c5210b1e572c9d187150e1e3482b5dc0d71785038e07196baaf3708a4183579981a6538ea7185d30aad54b60d3952caa1314842c59508af2f572c690c66d27723482ac2c39d2b0a073aa73c0d329cd54b6068952caf2b1b2c28a546787d2519abc9c35702815e4620691d6ad135a2442e578f836225d21f3d78f17f20f9c614578f87d20fc469d578d851a4742b36c0330cfa082aafcc04d2cd9385e22b8e1692fb241c4be4bf3921e234a1f6c4512bf10f8e1f183ed07de2fcabc5c16508ae073abc4c1fd03f20f22752c45f1d495e1e14881e8af0b090cb095783892a126c8f05781a7da2322bbfc497241d5df60fe81fb08495dee1d18306aef3134c2bb84eeaeef0c14bbac06304695dce347868d119907264a188bb03915dc62338e34aedf196438f576d8cca1c7abb5c16127360722bb4c059005d30f60b0816518795d9e019820a9de73b7c7798ee6aecb2f2c5d684b517710f5e1f683d71a955d8ebb18313062a2f42bb1cb710656391abb0d28729de374abafc5452a05596e02380a3053e596c13e575da7de042abadce3f01a62dc2b8ad71503995aae189810a9c2f116c70b56a78cee0832322c9972d565a9c5a5435386a6191410654ff834e53fabacc68304194e169c28528aeaf018c0765743896a5d0c072c57701c95c7e48b971eaeab4f3c5898315164943ce31590f2a93f5274a4f575387de2e92ba8c31506262dda70fc45b08ae387aba7c7492e3d543ea878910ae9b0584390574b8ac217aaba4c4d32e7158e62389638ae875c2cba15747896a5d0aba2c51f2e614d0e2d99342ae8717c431485b4ae835ad4313573981a6147cb9c573f853e5b2223dc7f508f6542ab9ec68f098d02c6ae084ad0161307e06880d3183d5c5e28f80d32e6124e62c389392e2d5cee3a5856eae73073ca579730ad6b20b4b5a842b2e6f1bec29457358af614d2b99c3130211173e069851f0c5a18cc0d38451104a0734b8888b30b9e2552b87c1ed2e1d306e18b8c1aae6315ec2a955178b0a147ca8b572f8bc2216a1d2c3a50bd5550623f9540ae5b17ec2e0572b8c0613542c88512ae53161408649398212228449c57279132042ab92c5190092144ab91c89902115c86259968caddf17ecad196eeaa8b164426a86032a8a233a779c4b51de55c7e3fa848510c55c763fa848509ed5c6e05a8176ae33208c42f57178b0e1c1429c5715a7de04229ebc7470b2655a49eb8636ae2318ccb8857138fea216ab88c51f01a615ecb5481c90b9a2554459570f8b2a1c9a9efd3df084d5c36a579592a58302fc960460f8ebe183c0d78626ae1725044a55709a6760e2493b5707a31a49a498e837723294fc615e8234a6f7193c9f846678cce198c258937aae0b004c0655703813e53aab80c2a52d1d53ae02c80ec96472ff403c8b22809f013ca7556ffa7b2042ab7ec6510cb21b62b7dc04b04295be628686deadef027c07656f58ca2194c41956f382760d92b78d36b26360a4494a56ef8bf6505e2e094172d195bb60e086268c1f02bc140453b8de209fa29bc5370c1e14ea974d2ed06e64ba29fcc50127f143ce2f890f2add706c4416842aadd31ed441956e78ca219843eb56e581a6154ab71c05901155b8634a96df854a508ab6ec227078d5b6e14d96c8adb31a4cb6bc04928b15b56b6696c2876f0584a8f43b5876e0ed42f556d38fea2182b68c2a70e455b3e49d80a30c4e20ac13f56cd8ca6198438e56cb8a3e52c2a88c6332a215b2605180caad8f24140c356c58d2a0852b59c8f72d655b0e34687d4ad8313742b956bf84da0c02ad5d5ab0b8151863e294608207227c08156bd81a652c2b5dc0e9005d5ae6233964e8f93052c3e49576aa5f1c443364a898e0e14e20eec1612a5d05ce0d5938903ba027c0b94a87950e2a2401756b780ba023ab5ac82d27be10aab59d4210b855ac61ee83e91ca55876193832b169d30ae1f183ef18553a9622b84511d49333eb0e8ccf19b55abe3979592ad5b004c00a80ec919f180c2c888cead57265c18f8474ad53147c06981c9295e154ab53c327064211d2a33c62928cd056e0aa815b005d5a962178433086236d21ecc45102c2593c9cc83d8aac71c143838ef6a65732ac6f880d316c5246648c81c4a593496cabf92c8a25f11fc416912e8f8f4cac3e387c51cd54cae73887c91e514b8680a90370ee240ea897c1b12ac5448e8a79123051644ba966d2cd25c24cac2069354a59b5a9496e840925995a96209840b26495a8eb2d827ead4312bc2d585eaab0f00942d79586ad3f02cc05e802e8c030b8c16f886282b35704300941702b15a7616c82d7078d5a6e0b38140a4ab4bdc92a8297261508ae1158234ad3307f40fc83c4ad2f4bdc98085b32311333e2288cce8a331464289868928b15a5602c803d011d3efe7df85ea810b169c31489548107020c00080849183160c35c88c0aa23069ca885693946628d4017569184ea09b4065415982b21702ac1d58303bd23ee32888faac0705d424193888b6f18a42db417382e604e40174ccf889a114c66741e984a2580a058c1e901611c863e58720a7c717cc9f148c18bde2302a27c5ef289d201e2fc8806845707e4115561588b25852aefc2552bbd4a1e33b9286abc30e1caf0557f850a55faa98c1652a6151be2fc946eacdb1a4cb3655bb8d5e) (ReplayFast.packedGroup 6 0x4e2cab0936729c236946d0938b2856367c6d587c52e8e252c9e994e11b4a36849c5942b1b3e12d484d8c070be618f4ab485a11b462d4c03b9778a71736ac9e497cf1b514d9e9e48da8a4bf080cbf695b510b545ce8b9938b26ba1d949af5173a6c24d943bd9368979b2f34ac0957f257d2f36928927f0512491a5e5c0750be64e6cb274b99900a2e625e4c253048e48d25e3c03b2a3a12e24ced173133a5c225dec38b24bd2ece1ba927686f30de41b7838524c10de6934837926392e6640093669717161425a948c8ad315a40794b6d8f264162599c1d72cad254e0ca8952939b00ccb0494ef2701254e01f81192dc5175615d87348b9b134c2fc85d512a620144448d2c8ac71c1c3808df282e701140b945598b261e9a0dacb990ac62ccc31981b5034e2f2c412886910e621d45e68bc9178e18144e68d1f0e521d243a38bb316da2ef431680d70a3e5f3445988b712aa25042e68558836b2f2c0da98449703164c9df41b597162f2c0da882d1796158c59986050fd25f7cb35820316da2e040b28875178e347c3a38bb3177a035c28f94b129bb15d49df50a18c6624fc4a1888511765f922b1d687308e2f220dac873179105a60f2860702ea1fd424394dd02d206d430f86390bd6158c850584790e62f2ac22c8691799610e0348232b083121cbc156878c0a273e0f1863a939b1fa44e789cd2fbe41641318bcb1716112c21998410c0a4f249eb93bf0b3253d45de8bb30796147c31684a912225a1c0f18b32b08327344e7905906161e8c3f494f31052181440b88b10fb9416682c882929e560fe32d87dcaf0705d4bf041cb834e072abbfc4d30bee058431988a711124fb49da947b01ca18544268952a91318143f4881683970f3445c81ca92b712ac4ad4497aefe125cbc192008c9752244c042638fd22182006c26304ca000c00682fd8c86192c17e820c974f0bb45a4c6a91b790e1e5a4916524360e1c9004b499692458c1c0916a96930dfc1c6920c96472c8c5a4807b00ea2e9a591cb2318b960f634484ccac171b9cb05583b8a02131a747c5b31d1d60e6303863e9a6300dc1c48d30b06f1a1420058358bba0ebcc184413a3a6483c204841323a10d4e46c93ff11da0d4ab6bc6892dad259614b89649a6319f469857ddafba08528e9c409081a474ac19c6e704d160c6007823500ce17aac0ec12b068534c614b8d3128035004106561f8a0e6072994d61f04152dae07f854f16d5499e2b985a2a327499c994983107160dc48c95267b066499c941837b24c1499e1b9838d24cd60ce8b8917506ea45eac18d329231e0de48cf5329871e0e241bb9328b05f066c2878092b05b205428486deb0571a041c78037041560a604c8dcb01b2225c46e58278cee082ac12c23b0415608e46988df04cf08840048266aaeb0f54aba582181ae607e0b281ceb03b1a2436e4d2d8bee34b2b85c5b72e16154ac0dc74b0f4d606602c959cb02f06ac0f058158a5616c425a950320dd604e06996af2e4552a6a5485b6b023052ca5494c0a9b70a34a6d580f826e0532c06c69329a94dee9bd82d4b017503c10a868b0a2d5fce0548280afe35fc4bf95809815209e2c03c1ed29c105ce0e18172b00b19d40f898038972247446558018332022abedc683117e2474bed820aae8320b4ba045cb8b96174c278560d84825832990c6f904fd49de93b926726520df49905277a4ee4a0c1b5933aa4ef0da41b89276afff15ac2b784dd01d95ff63ee96790fad5fee02097f98d160852bfbc05705720882bfad24f24e2091491957f3a34e46ac12d91b2afe35fc4128824d240d5fc68f4825523bd5fbe91382c12229546615e9518afdb1be413d56f58f6a5bd43ee57eba76a4fb4a7357e98b5216b43ee406f8b1201babf3c6850db95f9630a81d0afc7078ca15416982d207940ef57e183c64e22befc82d10b55f7600b801306c6196c11a57db829612eabecc66106c95f5e04c826292d30a3c4b4475f882e1d7a8ccd3e706c2007c32d8236a2e746548cc838b22e55f562d09414afa721a42de57d18df609f2be7c8711b4d5f360d3845103995f1e0b687ed2f8d5f2e3fa8755090a2182be4c3cd09515f1e1fc9698ae3f3464b8f57c58da61b3468c57c3af8611ac2288f22af873b4422f8eeeaf833b6c3958ed4af33373c40d86872f755abe9da93ed2f3154fe192953ea9c7034c9f693b5280a112c430872929c55a56010802701d913163e985ff09893a962bc96ae999f3a9466740ab8c4602aaa76c7f129d916de2f785b6a99f043cb4a541387660bac20b9413299e0a02901d3232405586e0fc961a89e7162427954658afa5192309c57f0c2542ee2bf90baa91b17bca4654878aee521abdfd4df10c15ef603a8d8c90a3174442857bb8f6e1f72bdcc0751aa14f2e2ec93caaf6f034c0688e3c9c3b115c22d8e1c8393034c0e48554af6b20b4a79550b8a8a16fa6b6c47f2a150f0eaab83c296932d2403b8d6caf671b3440f57b18d1a1f72bd7c3e51acd2d365a680771ae15eb62d785ad06c55e9e06b97a6af571b5428a57a9804600a425780ed0ad950169da93ed01a6073c0e685d328095e6e0b081ce91d711dcbcd88ea8ff31aac3fc573381a25ccab9fc0472e7d5e9e22d81ceaf4b119c74e57a396fe53945c255438b56550abd0c31f02115e7e21a8ed8af3b14842b749219146))))) (q (q (q (ReplayFast.packedGroup 6 0x164c07988fd16b62cb406a8ca283cf079c243d68b07f50cf694e9131058a4afa0f3c51d02d21814822847507f2080c2de830f03ce30544f689eb181221d46d7844f1822121c1d083a91a2e2044a2693c9277e34aca4985a1067625e20f3c1690b7a4114101851d0c0a1fa41e5986310ea36bc0f3844b08b6113c131885d1b8a327c30e862502ea34ac2f586ad03c1079e23a851d0b7a0c3c3f4925f03ce121c1d583a9067a1474302929d257e403c16282c70bd644c497f8bef0ad10cf619e8d270675121e13192f5067a1e5c9df41e7890e4bd49e481e70675618e23a851d0b7a0c3c101884b1b6a37249e4842f089e12a448893ed2d7232a4c3181e706764bd2c32c4b5290d5dfe8d1825123895c2e12791a2aa1f0be4b1654a9875258b2a38c48507f54cae01f815ca08b16f4b45904510de21a40b48605079637ec60a8d1f277e273c6f38593195237bc22f81612efd44ee0b18d2ca267052ca545045a08a05a430283cb1c0621d46fe968719565a2c5b15045a08a16f2892d68702d14116822886910de34ac6fd50459a5637f443a8e02839710bc0e5416982d20ff23eac6870faa196c36e4b8b8c522e2a700d50f0951365e06996af2e4d05a60b485bc8d671acc0c34b1180ea069cbb541699bc21fd46f8971d24be11d428e830f02d20ea42438ca71bf22c4419d93d701e62d6c8928d9722752c466f08169090e329c6fc84751be25c7428e830f0fea215c3a38ded01ae5c2c079968b11fb11d46958093208a2c4447e4df99a4e37c20b4c4751be23784b8e851d061e5b4c3a38169194e116c6938df89bdb37bc4398dec9bf303cc19d8b5b226505a6b8e947102d210126f0cdf910d221b46ff4b63982e05842de8de1038e347c31b8bef0aea164c5b18de92656127cb7f4df99c0221cc7014ca7994e21cc6544df19be237ec43b8dfe9be321cc43a8df892cf11344b34daf887a5a946d74b838be62e0a6f4cb631bc237a4ba48df08b9b18bc2bf80770b995bfe03b96ff1a59618e7018487195161862ce93d0b0bf15d43d3585d939e32a2bbfc86f1bf616842ce8b611bbe5dfc696471f8d0a1e3438f585b8a8a4fe2c2cc68929a9615e34f824900ae0b14a15585585c6583aaf4c5eb07624fc29f9c69f04961b14af493f2a8870124a2194a6b03b1e7cc0e585383e602640298878b08b0a0ca0e467b849619eaaf5c7fb0fb119ee34f84e9006a19ecc0281f10e0a57aabc6c6fd2f1a083cc22539780724e5ac28c28304255a3e141968e9243373401c85b31241613e02d818f0115613628181590119612e6ad8d719aea21b46b8584990221012c23c00b029961168d291b5051e46b247bc049099623dca2c578d852e5e32bedd68b2a9125ce4b789732fb6224404058398ffe1a7ca1557e5ad161012018c76300615f3e2f28816af7f205c3f687e706c55e6633087dcaedf1a54bb3c2832845487e91284e9243d5d1e02594038506500ab85c85b0e920ceab84d709241a2014914570990021ffc903492192420542b55c4e301191f3e8e591eb051e47821bdc5b3007204dc3d8837b0f9d595e4398f78ac1301dcb55538da71a12a25c1c451034e2e0a0acc159099156d6170975680e707acc1c401180e60042ac6c03d01193b0e76185b6aaff01dc2bf81048b971624a9c80d1113222749f6890b0b96073aa52c7ed0c1a373ca52881aaae7134c2bf85569513147c5444d178fd2345a697c313064a34baa50c76b0efa40e2763c51f2e153b1622b84631da93b0e4a293b501c93b063f494b29d7b1084a504eb7ab1a5efa757c32502153a7e2fa87c52ae1394e35286da9c371f443e989169a8f12a42468b3c999701dc69684a7021530e61fd881a97070f840a58ba48deb3b145c18d468a531bd42944b8398723b045c14c399ca63a7c757886910e63af47638ec303c607ac9df87e92cd6332c61c85752966386c0b08075089603440e793ef2d55394e75b8e529d8307b475eceaf10e64f247614eb79d5e21cc761968b277e181461c89cf17de0f846658b83034e11440b0947b116a24146968eb7125a164475e85cf1d81547632786a30fba205a239c47308ce11a464d4473991a11cc6ac548d8d2a5bea1dfc1fd03f20efa0dbc1b7105a120421542678d421ba4163826693035124a0d93f30c8e2602a15c2212bd21b0a8a9c45f02c25ce2825d04b09d2454a9efc7ed07f21834bcc53d392761bc4056827ea6cf112c27b94b3195944ae219842f1d2d3d7e7af8cc3086632e27afc42f087a336270cc5ad06c9385e18b8e329b5b2bf44398af89b532e541948f129b4f19142de8da71ac60c8c5a14da786360c745cd4da583620712663c62d151132b66d28da7198e113c6564da7889a1154657416b82d64e826d2c4511c2d368e9c286269b4308d40c782bc9b3f193cbb74c079ebe301c0da47cb8f8e3ccc79387cb1cdd366e34097669b3307e40fd83029b2f0b1c8954c9d9c4232c42318e18980f1f14ab9451d8a3a301c0f58da096a706c420f93de8a3b36849b38da90b7a4efc0f681e30aea32740b08b531b3236ac6cb88692a9a23546d68da51b361fa441685a90362189ca29851d1b462d6ca584b539b5616f46cb83e11b42078c64e816103da2d4c9b38da9277e5f4c6d682031b36232443a88b51b4e24142ce8d2d1b3d4e2e2fb9574a6cf16f44398daa9b43) (ReplayFast.packedGroup 6 0x4efc5f7857513c2034c55a8ad11a562bf4525961d13252b264348a35167a22d445b8905113e21a44378605277e2fbc2ba8afd10d234ac56889e1156b05840698cca952f181468f4a4980ee305a513c1b12a8527fe3f68dba93972ad44e58aed10d22ba24e5cab513962b944398ae893975a2c4ff8ab50c0a1fa4b508dc3139e2fbc0af8a97144e272c59e88b5120a2ba443a8ae31a562b2452483eb1a59370e10194b7193d36ee30296a09b7318742f54db581a639026d9c76d22a91ce65e98d0f01a63e1a39bcf230e5e38d2323c7370c8e1ce2527c161149d36be38b952e9b370b846de4d35921e237a51dd43b1475346e1c28d9a9a2f19cc274939699571a54bdd4ca983ae0bc4a7541598a8a056223ac62f0a3e255c23a46b38bde1acc2db4ca7ad8a205a652d06320ce10348354c1d813e5c14ace4c1789a612d428f977928da154a5f8cc1717e201dc69a4c1780ea01e460e4c13a0ea20ec83b4c11ab360852606d083048648d25b0c4832f052d7e9d293b701152d7603b8c1294db08ec97849498c4e14f4a53488582c60d1c4a44631896a29b230ac5ff0b8111d64988538839701dc2fa8161298a201460441838ffe544a0b4c1692d0e060a0b4c18302d2072cbe98ca882d3072c302847502d2347c2de88691bcd05a60e5847516be5a2c0e586310c0a05a46088de302c224b4adb86371bb637ac2ba859b0bee134c5ae807701a65314a4286b7103e1f84309c613110a1854a8f4475981a11d40e585bd10d2349c5b04c158c2a2212606c1cb0b7a21a44378dfa88eb11d40e593bf0b7a21a44378c0d1bde164c6fd4c1387c244ca606c1cb0b7a21bc43484c71819303e1f0814b282130366fd8d2b1bbd11d60e584751a5616f4437968b182111d623a968b181911d623a81cb277e5a2c60785bd0b2621bc60844758b0a545c4a188a10b7a034ca9f847496bf21bc2de4a558bee346a493c5f70b711476b9a94051261060e0c18de10b79131e26991528307212c0e585bd1be2060c6938b5e8307060c42581cb0b7a37c46958927194e5a2c0f18c132ac2131a0c1c84b039616f46f88d2b03061d2428e93d71bda03543948ddd09a615fc2ab894311425a2cb048c12924f16f442581cb1be234ac2de884b039637c40c187490a3a4f5c6f680d50e52249c4398ddf0afe345c4a188bb2f1654b46dd82031b91249e06a8ddd09a615fc2ab894311765e2ca968db90406371a0c1c84b039616f46f893d71bda34ac0c1863d0c6e176c3038c1314aa2d7c4938ddd0afe01dc0f18ca701a63024a7184a72e4d295642581cb1bf216f2493c84b039616f46f88d2b10e6377c0c186370c0e304c1f7863d27ae37b460481e31951060e42581cb0b7a37c469593d71bda15d42d0859916be305c60a8635030621cc6ef968b18260fbc604985c8307212c0e58a551096072c2de8df127ae37b46958ddd09a617dc03b8927096612d46fa85bf0286060c4e78ca6924f01dc2fb884b039616f46f893d71bda134c2778927276a545c0f18ca6982b212c0e585bd1be24f5c6f68599182e147c2d08b5f0aea34aca70909b0c76176c2ee85ed2fbe304c2638dff1bea37746e384b509a601dc2e784ef194e249c9e293b5019a5cc2263d4e1182e16f40b4887307de131a609c5bd1096072c60988731829131e2638df7096a377a60bc5bd1096072c6f288731bcd2d7e2de884b03962d7c4398b609813034c2bf84d302c253346964b8b82c22d8ea7293991a59131e902950d098e1a24b84406f82c2034403781d094ab5a2c6094a538afe5312528d5b12af5293e2fb8077298919163f1978b02ca184a2b4c0d52dfd072e5b185bd0c0a273c2b481cb195221d465241cb838e05a4a1486050fd2207c34386b70b7a5a2c9df8bef0ad2293c52885910c8a21d452a8c1516c2377c356832b00ee112c2e5851d2cd612146da8dc9039636ea322c5bd0c0a56dc6e193bf0b222fbcb45816928521fa440f86b70f8237ec5ae8c111bb601dc5c58df30b52514c6d78db307c21912528c1c70ad2293cb45860517de4efc2ba87e902d2294c5288b5d182237ac0b080d329c622644538ccb1bb624b459696cb1bc5294eb45860517de4efc2ba87e910ea30545b08def0656034ca7188991812042a527ca5310ea293a2b4c60517de4efcb4581690fd2207c2c987930f3e15a4b8e8c9f16da008401380ef1b312d8e2de8605277e5a2c5f789cf182e32ac0b08e0310ea37f468f859d0b2637a424e8b629b8b075c0794645868619149764dc39bc621d46f34dc1a8ae5462026d3d12e5a48fc344804d27f214042cc86da9b7f1fac364881e9b5742bc84a8239210134768f88d1d240101be9f7806e9a2f1ca43a387491bde54ec6d54ca38d0e1ab2276c4ed127d327e011802d02f25a82604c07508e92d6e03b84d301aa15fc08594550aad2d561ea938d1a592cb63f486092f8a207a4f6d2a704a24a6a4f5c3e13021265e5e4909691fb11b4c1046ad8fd2098ca9b885c83cf1fa482c95e282d305a482287e903ce59ac1e58605224a5a2c5f785bd0d5a21d447e8c09193e37145aa81612e3a347c9b38d2b27ae37046df97491b8523f61e587e92cd65a2c3028bef0b7a1ab421985bd08ea0feca38971d0686265c652845125e91ab660a8dc916c232a459e845127464fb448896a5095115a623a851d061e)) (q (ReplayFast.packedGroup 6 0x47ac3b291e8924f0bd4af74619865e50d410f45b99a4617a4643446f89121d540758eb6839b035c22d81cc83cb15fc2dc40f783ca03dc2378ac10c32289a237c1e501ee289c4168ac683cb03dc0f2846f1521198e0f188e88cbb21c455d4619905a15a64328ac488df21cc550421b8fc6058c4a840f793b6079407b8a19140a28e450e8869146903de07b821b08de2814562446f8c3218145f780f70c32181431b85750cba2b044e580f71382034c55b861908de2a5c2b48ab1155a17bc60b80771569197607b86190c0a272c256968d1582050cb458bef13f227042378569124e2ab2237c8671575086e07b81e5152103de30c81e5139603dc4ff967702be086c23789f5154a197454d8a970ad25c7454a8a9314b2290c26985770bee035c1f5807b297d1976b3b89f50c0a19745f789ba8cbb1fb406985810656538c44c810b00ea290a237c21b0c3203dc4e5865d0ec611bc4db465dacee12b400d8023040628345808a970ad22b8456a8a4d012215dc1f5807b181227942d093d12ce643a210dc61901ee272c437886915fa59dc3028bef0ad22a5c4f08a0915be131c56840f78c3207944e5801b005a00a401180f714fe086c543846f10de2a32237c6190cc6197411bc7e913265f7a10dc21b140a2a3210dca97150a15a45418237043626e211bc6050b4228f210dc4d322a65a2c4f940f793b618640f280f704362a844348aa4843718143f4968b193d03de07b86190d7e18644e5821b161a5a2c3028a09046e2fbc4f0423787aa21bc6048afd0ad22b4210dc6190c0a272c434968b141a086c5f789e484370f546048ad50ad2271a07bc0f7043629944348a60843707945028a5881ef008c32e82370052276c07b845703ca272c06b846f091644a410d8a4288df272c06b845708de28164168a2688df008c32e82370052276c07b89cb0cc61d84249846f2252086c52649dbad0e18624e3c9b71601266e12d825520f9264eb35875a92531af4a2e46bf8fd259aa30cc1e5153a289c4168b09160a21a455e455380ea3aba237c73108de4542289c16117950fc64cd8806861f4b6496282912491079635f855307e207944e589c7061e264c06997cd117621b40d384510c5e12b42578603298607ac43b8b0114061fd42fc83d902c25d4c03681430a265a342ba859715de2b6c2d386290a3e186441194b0861f1afc2a983f103ca0c3c49449c78d7e154c0f2899310ee1bd4ac88a7493271afc1f8899315da28b24c9c1e510ee154a494c8772126275235fc3f12a4259ec256801b095e008c301859d15d1154e18781e507e2154c6958af88ccf0f5469643f183ca0fc418785c59b5a154e43a887716090fc60f2830f139600a401183f11a4e154c2e280ef2d162b2449493790036008cb45808d095a199c4ed8a31132615fc03b816101a6166482594c48ccf0fbc43986668b8b00a401181e3139e176c2ee897f0b89199e00d80232d16023425689e115e6284c6048a3503c6558483784b515bd154e20385ab0aa655840df86668aa70c3c2a9968b159a28122a9c30f1396154c4c983ef138e15dc35f49c7938e302451246bf8d7e134c525886d1471264e2698add13b628c42bb8a4a8aa717dc18789cb03c6264c4e7863d29c217742ba93c5019a154c56e89db14922bc22a9c4d315ca154c28f8a4495cb0fbc49f890510da279489d8a8c959b21b45064ac9940a21cc5044ac790da21cc5864a4590da2b8235fc86d13c90fc61878acd03ca21cc56841e5861e272c256801b0cba19540118abd148a2b1c4e08ae516222ab404786dd0afe1afc03c938721e243ac4978889159212b42cc967529c25a340f2814313f20fc40c04ac9861e2b22588cae515db180c4e74ae98116144a572ca1d061e2af45228ac71382272c0698ab50bf20fc45884ac7861e2af46938ac715752b8eb46957d247d2b2655d8ac7157924a62fd8928958f21c45604ab5ad1627e2525c1a702c25aa2510c2fb01e1284e504807715a127f690791d323e927ee06988270b0221424d7c1a7076d155e93b8557177a0de22abd27707020de2184c23506110c3eb45830f0aae5a1c50e4557861e272c4d7855693df15dc50949af9582069c4fc88250c5a269ca1f89c0934f0584b884557834e0c3c4e589a701a62ac454b89f9157605842c0951f116e250444f892d0aad269e558860513f627022abcaad09a601dc2ab87750215214645d89a7116e2504395846b10a2155a187c30f135e5a2c50449af8c0a5a1c4d7830f13965a2c4f78c9f0fd221a450649ef834e11444f749fb8b3618da4f7c9ff02be21d44348a03141a2a5c2b4971d13fa27ec4f7851f09a615dc06b8553295e0742509c62d0b4e12d42f79511126225142998a11907616d24f4c875141126de4378875161926be187968b13d10c3eb43830e932705d401480232c06171607893c48ad31674aac430f93962b244c988750b8a28e451687e902f6181464f971d1426284418783eb1b76057c9df8bef1a5615d44d78569144117164c989cb167a22dc44f88b5120a22cc0d3882510ea18bc30293bf17de15d44db851f010a17124dbc9b7156a292c56d8d2b158d292e54b892d159526de4e38a9713a9171659e88b3034e1144412862f095a147c31685cf12aa06d42e2968d136e050c1f08ba4932728d459e88b7113e22d448289cb0c0a) (q (ReplayFast.packedGroup 6 0x3ff420381fd1186241c45e8991289208642ef85e31f4a01ac3a88a1901fa03ec8018fd31fee0d3c3cb833f14cf0a0c1538bb3200d28665868bca8ea316ac2d7875087e73ff47e983c70d8e400401d88c311fe22f4a24823b09460fcc0e18fc914ce05fc7d28121177a3ee402b93291ba608748049005055a0ae47fb879506811b1e463895f118a224411d85a900921b1c8018bd7200a5724c1e8fa509c600cc02a8a1917951b1e02485a930b6151480296d909921a7c80584e310061b1a5ebc5a928d2401c024869f0ef61b1436184e31006540480543c797ae19bc34097e92015002e2d4800b069b1a0c33e900128d2401a005c00b119622fc2f083cb0bc608641e3834d17af609401b8bcb9f92070c7e9400b8bc20f2c2f18219078e0d347ff8399047616a40058991117a2f2c6e98223200a1904c12803b00664004ae48fa4979708ec2d4800100aa6094c138fa50d064014ae4900086a3015c167821c869b0dacbd68ff880170d347ff83990bc20f2c2f18219078e08ec3248bcb1ff20d44a3e800b043a113c7284bcb8bc20f2c2f18219078e5eb21a6cfff073217841e585e304320f1c11d85ad0b5e087c111800b069a0d8c7fc434d9ffe0e642f083cb0bc608641e3861d069a11a4227885d1d690d3e10c83cb0c3e18742d685af0bc2178c1568bcb08560f1c7ff836707323fe410f84090c920d3a5e5c0a705ce3ee4afd9008977b00f42d585af013e5da25d9c4a328a12dae2d18ba32005299e1e585e10bc607f40fc96991ff23fbc1cb8a6696670a5c145900696230bc46e24b0d847a00cc1c1817f2c8e6092584c6a12bf62c165f9873495f31a74019825709d62bceacc938095e32b9478c4aef87d63502576c64f0ca21d62570d3ef2a7117962d4862681db008c01480ec8acf17bc8604557823a3e7443a8fa0823b21a44378f9a814f0b940538b33023a149e2c983408a4b3c14a338e6487834f8c73940a7823a0b941a082e503ae047459980a70bca0f0429380ed0042155c29287ef0fe60f9c2b345e583ae04741728557014e14941f38b3310b61884414856b2ffe136c01383410acf1e846d7833a8a4b029c59982e5023a1d1c1a043c18bca21642b540a785ca04740eb83e70aae2ccc248849315c24f449df86370c0617742ed96990bb2175c0d882e52d5a1f645188aed014e189c1e085672b6a149426486b50cda529c15382a50d312bb620d83c5013e56d2574cab71eb12b96b2b8f7695c307ac9df840495bf16148744add95ba3a644348e9695bb21b44398e9a95b721a47b54acd90da3d3a563cf271e5221947954ab790e63d6a4cecbd510d22f5a2abc2e5023a075c5998ac70f2a1e7c31b85d90ad6149ca7585dd0bb65ab43cd8ab727a24eb426493d709264efc0f5899d16ae2b3422580cd0aae0574bfc8405078a2b7456d8e671d0221b473f4add985a3a3465e8e6b16464e7256dc40515b62b7425a8e7b1cee21b47324adda336465c8d084a30f952b6e2028adb15ba2b7c1f193e10b0a2de256fd34724da4d14698933095bb16cc25a852f1cee3994615934e95b710141588bb107c64d0c9a54ab78a42027cbff499d958e1e7c9df81d7023a0b94563879f27a2155cb5697f90386464c1c283a107f90e164ce8ab72bc245d41c2919e95ab3c2c25a8f288aaf2b543ec43798aae0de493b4ad5958e1e7c9df4ad190e63b9a564cac91d223a5c43a8e6e959b007c01280ec95932b2473888711cd92b2643b88731d252b1e172811d0681155e5d98556956f2674af0837d070245ea532c6a11399107e24597130921107620f841c8fe31fc4a6c4a6194c24c5c3bc931894c31d9c3b6931494bb5d6c06896ba94b7296c52e80f714c24f5c4348a6494bb2974530887514b526ce4d98abb14b60c5c4e049b39366297418989d493670c5419589b2956b13a425d4a21813e04542b2806314412586338869d1316258436245e98bd260d2552c2cd30512a866568c9c953b0b045b54a9b806a6012522c4d3148912fe01d84be937318b44dc467f815232a21bdc67f06f507962fb81e4952b04b4c004a938cfa536a51ac683146927fe14489fe95230a84a3c4a8d84a6346a544c2f929511c7e375871e950f043cb81496587122592542c67f272d1d7e179875e87cf12c41f340ab8c3602aa541c0412d8929fe152941c815f02bcb9b4a75815e5f422dec313061a16f2536c2ed1b7a1964aed4a5981ee480a475cd9911d508b61df822c8c1f1bdc3074a4d8bf25d4a49cc323127129262bd96a8948b17bca32422b845608ba521c6292aa50f9ebd480f687c70f8c1f34a3988be58e251ac03b097928c641794ec944f127ca404a258cee00dcacc8204943305fc04044bf8d0612fc1044a0d80ba6152504c04928d21524ad4951a940b0becaf249ff85660264b1949f592ee25eca0d93ff2c66000c10649f3840242044f6d271049648ca4f2c9e513da495c122928a93db08fc11c930c93cb4adc94f82512471276e4ed89e521ea096c12c909c93cb276c84a929b04ba4a9a4edc9db13ca090c12290cc93cb276c857824b25e1276e1208249048e42da4e5c9db13965fd4120824924b1276e4ed89ed049a095495049dba46648bc12d923a939708e411f8a6c938f433c3b390d083b7189c2f181da93771944bcc49b98af62a224c9d22b13261dac3b892249327) (ReplayFast.packedGroup 6 0xe3c10688c51246020c10383f720022a142729003025e3f4a1fbc08303d216ac2d787511fde07e402e969e840f00c41fb8082806307a41418037065a401433b838f041a231c4af88bd289212fc800820700623fba3a8c32d200a1a7c11f80830086231c4af88bd289216a47fb97f71f721d4426684e30a061f6c3c490028ea3195c5de4031865a401434f823f0ea23ee402b97f704423fdc156803106811d46041804300161d447fd42078106010c0058ffb00ba081c04547db8cee08fc34f86c4897f07a41418037065a401433b838f041a231449188c31146020c2d9881c865b020c0f4828300163fec2d495c9200200ec34184bf0fb63f24196900b0b660e3c10688c51246220c40eca8509c6024c0bd81508fb7020c2d4800b0fb63fea3a8c2072dc512fe3a8808287ef04b47e9426b89c6024a0f0c2e70681020e7d281e1010640141fb8fa503c2020c80286771fee2074019824f11fe231c4af88c511220fcc7dc87870d8a1a7c34e8fef14424022041cff7103a020c25f90091322167c2ce8033049e23fc45e9449097e40244c58fef0d52231444883f31f72018c0fc881d0b5616bc04f802f008a09ac7e449919fee00cc12788ff117a51244c58fef0d52264225fc24f006623fc462889107e63ee440e892303d20a0c3c98565140a3fbc02a807f01f23f4c0e18fc914322dac2958545097e400250cc00b1ff614048008a85065a402a135c033049e23fc462892300163fec50c850120022a14135900a9433093c01988ff118a22441f98fb9152a35bc3c0900681073fdc40e84e30106014c02a80711f723fbc50c8a27940a4022041c4e31fee2074019824f11fe231c44388c5112222f4a2481e90506299c07c80fb00ee3ee404190010d062a548038781144e4024351856514423fbc3c98b6b0a56574438582210dc60ab43ad4a278066093c47f88bf11c622f4a2481e90506002c7fd898b144e3fbc7ff82f72ca52a56019824f11fe22fc47188bd289207a4141800b1ff61e642a38ffd0b4612942b2900913161dd45138fef065e3ffc156965294cf3fdc40e8a1920121a8c4c8c99103d207fc1554a198066093c47f88bf11c622f4a2481e90506262c7f786a91322401c3b58331055a0b046de8fb893231a143cc86da93170aecbc2481d8bae18da0f0cfa503c200cc40e900504ae23fc463888712be2074802834d200e19f43b181e9050616a42eb86370f2e40244c5869d10761b0caf5900a903b175c3cf863683c33e9440e81e091ff07a4141800b1ff64e04340867720160cb480241e1868207a40f082a71ffa401c4208d8d1ace1d9c24c900905ce3ffa0f0c1e90c3e187430d85df0bc2178c12b823d200a3fbc5ab860105c60b7c7dc90090ae63ffc0f0884f0e721d9c1539006903b175c09843f78b520fda3edc5af0d8f06549954495952a3f4a1e3c3a928590e5e2748a9a83d33ff40b481e90bae2ccc1a686370a8e5b42098c63b026218da1a6c5d72aa10cb62d685a90d0e20443ed420783323f4a0f4cff71ffa0a440b4400b83fe002c7f781f91ffa0f1c7fb84a1052209340f486a9040e22fc471834d065a0ab45a48fb90582402424a85ad0b561a14a93434d9fee0d347dc80631ffa1284b1182ad05f60cbc3ba9008869b03e407d80ff1f4a400c01e805d2c81081e1e38ff7049a3ff4148834d040a081c1cb867d200d07a61e38ff71ffa0a440ff81e9092b0aac0b441e983d23f4a1cbc5a9007612520f4c5a928d207a47d290052002002c7f7805d078e3fdc126834d1ffa0a4433b8207118623fc01e812103863f2436384e3011a05ec1cb46c7878e3fdc126834d1ffa0a4433b8207118a248c0058fef03f216b42d59787150a402480586af2a5107a680283c71fee3ff414885a903d213a424ad46920010f1e7fe84a300163fbc1e39009141a3e9435781f9079616b42d585df0bc2175c24a86eb0cda1a14346868f200a402c40e90010a2e200c2748f08892b002c7f783c7201228347d28253200e3ff44208d66878f0f1c394849500163fbc1e5861d0bc2175c42d86c72c4a1aa4802881f04aa20146c946c79ffa128c394861d0bc2216c7d282531ad10f1e36384951ffa002c7f784a3078e264435496251f4a094c69987311abd26461e585e10bae401440f88052cc638c21e3c7290c36177c1e385728d8f213c7ff44959ffa002c7f782df1ffe125430f861d0856178c17081e11f72177c30d82e30ae640242f086010d8e26444278cea93235f0c2358fd30a9e034c801813117411b1e7688cd12f82034c19c8b84888700f42ef85d70122022c092851087ef138c27484eb20025d7c80141e980660d341268205118a22440058fef03d20fcc8048a051f710fce02980fb00fd0e5e40284a707ed0d3e80283cb0bc2175c805881d10063502041c5a9009260f4c2d84e320060404041400b80160d361be8ffc801716a41a6800b069e0e5c1e3c0a71fa50e5e1e383f3072e3fe42d683930b5e0d9c7fe84071186241c221434f869e1b1c3a8c1211fa51b1e1e383f3072e3fe42d683930b5e0d9c7fe84071186241c36384439fee128414884428d8f08ec1e386c7200200ec7dc93292012002c1f983971ff216b41c985af06ce3ff420388c3120e0b9c533833a869f08ec1e386c7200200ec7dc93292012015c1f983971ff216b41c985af06ce)))) (q (q (ReplayFast.packedGroup 6 0x4127b3d39928dd3d762c280049e771fa445896709e230f94aad4cf38c42188c21444f18b1217dc03b80d3149e1db42c484d32ae624fc4a1890b114213c43c3810a98cb4cdc14992688e831d04b444af7802a0a0257acaf715ea00ba56dc57301ed2b66290875529be35b24a3c9471e212b5e0f1863c839715fc0e54947928e33cc0f193c91e75251e56c8ad71ed63d9c7bb8f690c0a3d7456d8f6d0fd2349c9df81b516da251c6324f5d9eee24347b44f3b9eee3da2632cc6527ae3d746048f3b0b3a4efa7b5c8751ed53dde4398f6a9e9f0bdc6de4eb7847e4252757c0af083937061d883af1b8124a62fb807b12513a6674c8f8d0e5e393a74cc72d2c5d3a3e949936906e24cb2746c07707c24fd40864e81ad1a15149e84e4186c6464a71ac04128c5386602397f89c0707f40fb91929bff08fc9524df99bf22bba5facdff07c20f345fa4dff9a8a0f445fc4df987c60f841ef8c009bef0f8c72a4aef87c630c45778e6e861f0c3c6fc828b1bed37e66fc927a9bfb42c414590a29bf719cc3ff8bd68c8717642ed86b48c83190432187349bf30c3c14392569bef4b6414292f89beb37d46fb828b0522472a6fbd1a7050e46926fad1ad23a20a148f04df3895e12c42b580f69be305a45e6cbcd1be237cc1438295249937ce92d828f248137c65e69581052e4b22365c7450d961ea26f7c0a304fd37b62ec97ce9bd7574c3a58a750ad9159e31485669bd337a493492cf050a4bb26f4cde9257a0a449224de985160a1c927473f8e9603dc39f4de79bd2379c8c34de9a5d2379e6f3837f06da4baa6f3d18906d246126f2c2b9252d378e2c184b50a6d2946bc691d8919b29444664de18d4a1b72521c51f1485377e1368168992301dc6484d3d857a589268ed4c30b453226a70898dad160572025c36f00960e1ca25898c8097012c1b7cd1d06de47cc644837d070246a4a4691fe86df0dac1b7836906da486c8d6948d22c9347690091f11a3a0dcc1ba9163291a4832644d1f123e60dfc8b049fd884a53dc215435185865f5ca178350931b263490091ad070645924c6c98d23560e248b1498d86fa0dfc8ad4387931a0e1c1c5838123550e1e906837d2371012e02583871b62005cb62404b80965bcc3298214882727f42098d3d08164732239c473191137766ee825304b249626eed2f1049e49c2656c6052b6d247e48f870c95430c9c1928bce84f71da43bb91ea837709f453a827b0376189a230ccad15423774230846d19a13776bd28cc89bb705d424180de9ba748fc9e3972c89df17dc4858905297a13ba078c0a901e137266e480ff020240fa6e4d06501fa44226e3cbaf1e92034c67842cb80fa0b2cb0947bf8cee095c9c04113822656723afc1fb0ebe1efa6e1cdc310ee21c47194dc39c6221d47254917905220ac48b95a09b5b485c41d921a9b330e14b7983789adf438441d90dc9a7b104c8f94741905220ac3a095a0966752345994a6794ce425a68dcf1510e23c4a3e9c5ff197a1f4c40b434787a20d1a665d33f0eca4d0265ec6890d0e2332654c5f3036932761f495ac990f005c0474c2d90e63982615d75116ca0cac70746c38ce21b9436196490e652f5e02b869f057250aa5e5c7e90c0a50a4343881e952b5f1cb3b8a9494cf299c9574bb38bf656aa1c8c14b0be60e425b5c7d32e592d2643a86f49667503c34a97fc961b116c2278cd895370b1416692b2952b18740b683f90c1a373c59681e70d4a5292533c2572469289e2d78e1894431214a9a4a198c1a51121a3c3472639264633e94010e1523fe1789808903b0bb4c0447518332024a134c2bb04d11866344983a897f36344348d8e892b19646de444385820cc208ec86d02390fde7e7903d0b6640c2150c2a102d10d961779624825f091409742b7856e58321a9c5ad0b5654ca1a7c78f2b990cb6340820c85fb0bdcb1542698d42087a103c6e901061dc434e88df121e1cca0f4c61d2e5d068e17e835304d104b612d962081070ad4b02403180820852005cffd0c3e18742d685af006210ac216836307260ecc1d08fef01063fdc7fd84a10482002c7f181f72b3e401c14a812d2ff62ef48028fb90efa1a7c15c8618825b002c7f1804701063fdc7fd84a10b5216bc7d2812d02ba3f240bf837f185104b62f185d70342070c0d140318b5a16bc1b28ff91ffa04b42d685af06ca3fe40188fa500163f8c02380831fee5fe4802825d03d100c67fe800b1fc6567c02397fb025a00c47fd80831fee401412d800b1fc65b141a74031a00e3ff40058fe30b522a0c018940f20163f2480088451d1d07a6802806d00163f8c2ef85d7281e400428b84e91a7904b60058fe306e60dd47e4948d2015020e0058fe3054a002ca038fe2806301042d485af032a0572005c5a90b5e002c7fd808300621b1c7e440319fa600c47dc8037065a401433b808300163fec0cc81e9025a024c27182071fde08fc34f805711fe22f4463944912be088436282ad2995081e041800b1ff60664aa441e980163fec041819900623ee401b832d200a3fdc128803d024223fc45e9449025e59747f7412f8d3e5fda018c0311fa6002c7fd80830332016419684428063002c7fd80830062402c02c80370b52010ca8084e3092a0cb480286771fee094447f88c70ea2257c7f79601144d00c601881e9050600dc19690050cee) (ReplayFast.packedGroup 6 0x1b5c2e1551b81fa44c257bd6c515ee3ee29f0c1f727c1546632d86ab2a3954465ce8871173d543605f8168aa0f38bc4398e46aa0b2e844338b9ea747008c04545bda74616f418d8d328c1f1074307550185ea2402a7fc1c32fd25ff43da942ea9ab535440c54f782de4f12064c0c90f554e169c2942e9bcb502c54242af9bca44b415791269bcb0acc6f254ed8d461a2c36e513f97422e7c4328b9ca207448489f8377220550cea1990d901fe4122a52d4a5221d53aea7094e783865bbaa6fc4230f7a0d9aa6dcc5510d231f2a62c0412cb91cce35087329ffb3ff42ec95b6a8b703bca62945aa9b33c9462a8f2f2a9a39b2a11c1ed2b112f4e5cd8bd310d22f42064c68b0192508aa6ac8170fda0fea08ec4852da503d607a811d0aae21cc7cf544581525112027c04f0a024f42a66c40307563782a65c4a7168505ae04780930c1a05aaa62c06101dd1ece3d9885aa97f01dc6b95027a04e407c2d98fcca97b0cbc47288e1288252a6a0d8266a94f262c15d9436a94b03ec8355483a906436c12c9334a907097412d90c4a6871aa440a9342a9030a4c9b1539380ba00f40929392a8ff51fc841825d24f951fe128824f21b551f61759652981b30341278239212d51e627185a28cff4d5433f9216a8db0aecafb5467ad16024aa32c1c329c1515e0cc9216a8a34e343d1544f819205a2a26c3a329f5132e27184ca87e713a41f9544585da5d5aa1ac4e309ce61649ad5433820203ec8a54b058d422c14b09542f837e189aa15c1fb27724c82a0ed19d0386485aa08c20926b5502640786dc844360bc110540185ba1bdca0054078d0600ec11e805509ce600cafb54018536552a110c50d271a5be4049880d02d500064b6896f28922474110800109710d963518364a7c31a5439f411b80b2046a9e3c50d278d4f7e02e938ca78f1e4c9a3539f8106000c9c043f3806a19d41f995952c014e5e1d885eaa727613c04784fb0a1657a29c6c03d024a59029bcc2af0d3e1b144af982297e7262c5f985d4888703ec22153678eca57fa9a7c23f2697260445e82088237046c04753478d46520a9a2c68f29a94d0e4069830a683164c077532d966232c418b8ce4a6574ebc2b353278aca541a98ed3df018d4bc62d98b22a5d35124a1952c98506032a95bc03d2dc50d0e14183428df31be4bf952a7970e01ec5a04c91963631345f1c07917f12f6e6488be300f22f6a5b4cb6900f62cfa951cb1301ae2c82648c07519214a86950962701a2035c5cb52a19662338406a8cb0800f001c313529b8eaa098a6d4cda91ab94a2e66f870119d149de235845f1db149c637c8832a4db58ec66f520d80ee17dc48589052419497e3198955116624f4a73525baf1a485a633d25b18fa1c1c633525b8e061c14635524da4fe0dac992523ba476490638187051e2d48ee79787071e2548e673384b51cc948be16192be9b6b03446da492f8e5624ba915d22b168601ec5c9522b80ee01d46ad472da4561cb43958e2aa4573c743988e2ea41f5f047684273a77209ca906d47f14a9481606a90c0a4071c0478a51ff8e02313a8facccd08aa32d28ecc6e900aa1a84163873384422fcc39951d38c4a216a8d0c283050a54ac8d6519f847a3f92276d74309da0392401c80325a1466e22e8453195d465e43b8bd0a30f1a0c10541cd839a035c894d129116d09ce139842aa30b01dc03c8c04a2f701dc03c8bf693eb0a344fa49618eca25820acc04902b1175635085d4939b08f44e651558c4645522fecdf30bf92ad633a8ab4a2a31dbc8a845e98bc617a23dfc0330f7d19fe08b867ea2c70124c2d411f85d2047c480516189c66052428c82710a125ce01b8972a2ab186cb5a421b8bf2086a525c57b1495454616693929d3f15dc74f4a4f8afe293a169d2a3227e0b4c993513b81a65c52584c54f05a62c22894c94121814496244874e99675edc65980d519f943d686090f1a8aa55fa875c869190143a61f08180a183147c8604ec98e521e9a56dcc8107aa3b2248bc4af09622b6a3a7c9170e9d43863c994f49ca70eac7294ff7a8f60f8445c426d84da3fda860c577273d4276687909390d23432825c86919e106e621281b908553b2e22b8eca8ac7158c0b44e4386560c4c7214b5f8b522d7a822c87518fd40f69d68f84a01701d41f581888a471fac46b93b90a4540264348f90a00f16a4bb9943ca00b15b407b50038d921ea238cc71902d1305e2f78577182d40063a58ffc9fff18bca824ec78fd61f9c6d74d37864a0c4c69b4a6389a615dc76343c594c6296c01740c7818e0f1277cc8691df11f7e2c685212bae08cc26d86af0fbd3ff62c687de81bf0c9469f40c78bd60af4c2140b98172031c0b780de87871fb423b8dcf02da28641fc868707853fee2698577276a50226c5cd8b1df53fe643a8bce8e3721d45ea47138e361c4a7fbd7772d7d3fbe2698577289d362e43a8ef495430cac5508d8a9fc7459490885b324353f4e9089165150a486a7e7d1bb23d2092c8324fc98a7a189a155ce1905553ee6a2382aa9be30aac6f8475b8cb61d6a54aca9529e53e9668c94f29f434c74952839b265d328e6e797c72cee12146518a188eb719843ad4f9d80ee15fc0854f77a7ea0412497c5792b2524a6494807b115f22bc4974f6daa2e52bca7f4f6b8b4618da2b1c5630e0a3e427b4c8b7113e)) (q (ReplayFast.packedGroup 6 0x529e1229060a7f75664128824f20e50d8e1b183789b6348848e1824523cd0686a258db10342321e00f8c86a7831d1c67f539f9b72218a988c765262116e62ed87ef2b5506de2dc93fb036d13b62bb84ec8c2315e430853838af64f02396c7630e594d9e12194a68573091415c460f85e6183a9a2c04330991b0e34e86c286fb15dc9c1436b86fa0daa2dec2830b790fce12e83f29bf719c49b3404f809e50824fac2451bf51f9e33e89f481e30bb4078411385c2044a258c7e709614ade17b939e821f043c95b49298a924d12291c5e10a451d7e37b875e922f17dc49448eb922e23aa361c7650d8550e63f59438954303e45504dfb8f0e37ea103c2b5040d259e217896697af09145eb4a65847a2992418c8312a453bf64398efcabd71abc3d4446988a611a2aedd5db17594c6e8c5930b0b664c6aaf4c5b323c9293e52797cb01ed25562d3862b12a9531e24494c712fd17360b187e30b99579612d8241238953967688939a9ca3aaa308c32301a6147c084893911321844bf555c990ea28aaad8d5b11e15428623690a0891b1234a984d4788a2351aad8cb9f2b623162276c4b50bde134c2765383896a18a49c155af88fe56baa82cf752a0a3c5aaa9cbb72a7f21cc5dc550590ee3dc27fdcffb12610c5e18b8e2c92a339c44338e6c8a67147c269857712a224c42994b8397062c92457c3eb00f622baa60c5ef2aa54f06069940511325e82822d3b52dc9321689f8c5b208a3212607c0d3280a54fa5e9cbd32b925412457c5f7115e5de24d1c5f7181d086e317821a909321244d194c0a707134c9c14c0f8c52052c25a93c1181d27be28f89eea41b483444e95e380ee5ca2af0cf0d10ce3c2a246c48d2f91184e26985f50c6605943f18613290919162fa80d30c89086e269821aabb701ec5a755d79cf2072c74355d190e22e6aae6cb2910ea2c92ae4cbd310de21d45ec4b83971a2ddc5c18b34ab6b21d443b8bd4aa7f2264a9f8c02a7cb31844398c5e990743ac6418873190943ae43690ea949f12143a7486b8ec621ac9f288671e6921ae4358f36930730244c18a4e96ab058422b8b54999f034cad695b49473333c51c55b591323e72ad8cf331e42072c67455adad5e213ca02472f862e1cbc5ad55a990e23b52ad3cc5527df315c4388c5890d73ccc4358f2ea73b18ac9ce53b7935e4fbc267405b8bf64edc02d808cab4355ec63e52efa5de4cfc3be933c99eb1c0c3838cf4a337117c8cd405b80b6017c9e65527aa4e008cac65527ab1a549c009802100b253da267c581099d566e31681a7134d0f4662d8e7307a23ad2658c1a71d990fa61f48c548e6f5ac462a43e99e5a0fa4736446988d611a4658472d8e5a1cdaaccd06523d2095c8d35595991e58646a751ffa3fe3162ac0cb31036a2c6c5ba974d173d28e651c96111d6949de93b8f3690a333a42388eb283a3069c42881d0a4ef49dc6744a39947256029fdd5d327f55606b0a8cc8aaf721cc63d555b8cb2196c419555988b2117c66647c98bf21f22aaac1ab105a12042dc81db0156560aaa9c62930c9554683291e509d247a29cec62d128d413622d939ca08341048265043973a3c242c28f14a083410c11f9040aa97552c03a807918bd552e5d5807b164d2d365a68c00aa9346146ba554389c61b72720c017008a3902802d127200954ee05a93b10386569aa9bc64f2a6d4e5e0d8842a875f0ebc9cb55378cb21c92923d28122420b349234da180ba18346d05057a106415c1bb90be956b00d455a548b8182522aa96c10f3031183e42b860ea00b4d7486c84e926ad12c62ff87d1102d12be25784b12009549e00e9554aa37005c9f355098abe02baa52c41d060d42a605190a8a91702fc391415d803200ac0ae4c0daa1203ba36bc6d7181a4a729cfc11129150cbe15a832f11ca23849ff941b273d522e03181d72ded520ea4192fb25da097c858547fa8fe4944858825725f550ce0699130a7e750cc9f990b0a2a3143402096b69a6b34d48a8512da29e0a24896543780ee41aa9f9d51b25f14e86a5291e0a6cb0b0c0539354a6b34d540539216a5af016c9d042b9857250dc097433db05e613c35242af855e0cf2967c84f05a21cca406c80d102a613ca45816aa55f2e7c03c8f0a8daf303436b925090bb1fa4a7982e710b94aae9d986ab10a61d5a94bc2e305be098a930d3630ece4d928c7c76d0ef24da25e4d6790fb90a369679337051a49a24cbcbc9132e4a925e4d18f047a2f24934518fa10608ec86240f180c603c26b5d527255e4cd411d927c968b2d146b5807717f5451e327823297e313a49f94b6997e22da4589411380c6044a893d12726b213ac86b42c98592451a893c4e509ce436a167d52d26c50b261649127058644b2164c2cf05924a5a8bad08321ba0a34853436d86d649841b6917486d70dac1c1918ea28f451c95582c525ad4e963f6861d0116024c30493a4a55f4abca93551faa3e4d7aa99c3e31bf20f9462b552fa6ca4b6c166914ca55f092411f926894cf4abc533552da4fa0a3496d52afa55e08fc1259082aa57297465a5529a2420a3489652afa4fa436c11e92aeaa4f4abc91a825525495486aa0932110bd4ace9599297059a449aa8fd2d9051a49eaa8ec1bf27664e12a6dc8691ee144fea6d886710de31624ced13f133a21cc4368bd88daf08f485845c38832) (q (ReplayFast.packedGroup 6 0x197c010856109ea138200cc0cb137a009cb4589f7003204c43f493bf279215d41db822d00325a2c53583cd02b908b63028d2b0b2608b21e6cabf155e2ae438081c32dde5a349d684b3156614dca718930876f18142cb858d045b2aa44c18ab282635a2c535815d29c229ac334815d03862eca00cc02b00320edc50d40cb94d600ac00c81ed300e11846448e02804f04c4116968b14d600640138abf02ba219c2fd980729c24f4455c85990b3a2b84065436d86da5c1a0aec6690cae1f740ae8e02845b04c422983e7045a0f34b4589e6879b0f344378a2a879b0f344368a2e879b34ac50f8d2713562a5c9e48a2316ba539c514422d87ce04c411683cd10d25a2c50343cd87c221b44348d271a5627745818acf17023024573422d845a04c21e2c3e1085e351a116c86910de2bea098c22d095a00ac00c83c5076e2a2c5618a7b03fa04c4551848f12cd04c65458a3702ca29ec56183cd061607ec0fb802b03fa06c44fe978f0926188458582e5087a21cc58386050262278c254891127da073c22c8a0b03d623bc230956688b32d540698ad327522baa1e2cac314f608b4256830b00560064013802108a628dc22c8aa32efa11dc58583c5087a21cc58397c714160f840b0872109522bd448893ed2f4e5e6c57580d12e1e278a22ccac3061610bc0d38ff72d16282a229c02b00320eda116c1fb03fa112c212822d14f62b0c551896708a22a2cbc18a36845b006c0fd81fd08961094334866500560064013865708a62a3c232846b1502286c11681752f121fb49c7840488a707ec0fe844b084a117422f845908a6295c50b8b6114f912b60fd81f71be212b40e185691c0612bc53545698cd2199432b87dd2ffa152449493d10b3a1c72257ce0307cf0f9c53d44ad8cd2195c31d86070bf618143ee815d1c0629ac53c887314ed0db60fb81fd06d30da41b644618cd2195c3ee43e790d229e21dbc0f703c6322205ac0b502d1064e7498e6d01be21a474a40ed81a63da41db40df9592037ca1f8b7681bf1814b4593bf139e4f246178e6d0aea32fc06f8161089603b473a85f700ee04440688e0f08fe121472f86f5167a0f549cd411182c25e6ca0b88b5094e24aa076c605139e32fcb458c2f02c239b49df85750fd24eb44968e831cfa034c28f94b1105a397c2e78e9281bf07ac6178e930222037c37a83d501da397c21983fb265d03b67608ac881bf044474981ed16ee037c1018e5e81bf006c0768a73086621cc74895350796037c254411188b611447078e5f0d7e2b22076c0ed089639b40888e950326078c0f68cbf16ee116c22b84511c1e1bd472f912f08f606c4b7581691d261d544cf82752b8610fc18f94331d05064e73693c91d2621cc748411188ba116422f8e0f0dea2d8465f40ed81da2454482891127da03dc65f968b185e51ecbcd8161034a07140f68e6d16ee034c74193ad1cea17dc8058d3e81ef078cacb40ed9cda03b4b458c2e81db050c48a890512264ebc48893ed01da2ddc07b81e3197e0584bcd8a5501a6566207bcb7702f6050ca6194e11cea527c03b906b09460602076c1ed0dc25624c038e751cfa16dc745402d8c9e258a014d12f02d1006e00d8029005a1712014c029158100b607b93db01ee164c6f9874b15ae0f9a014c0f700524f5c00d8569157900a600d865d1579008e225819308c1006e00d80f70b2a12bc0889414803703dc5c0801b2d1627e44f48a02803719ac9e481e301ee008cb45802d0fd236ec0bc97cb01da26cc52d93bf0aea16aca2986052b6e1954256925b2e563cec00d89c1155a28745608ab100ee0344380904e8037006c0168029004626dc43a8a13161a5a4c4eac0d1282d26de43a89e08cd719543358ac510ce2b02335c9b70cab275425680f724b65cac565807715765a2c32a8a5b13664f240f193bf145a15d4068845b282d195607b86050cd6195457e8b010fd211bc5278c9e95fb21a457e53a389ca439a92dd68b00364e8a874c14b21d11f3e3e7925aa7834cbc935828b25a147462478a3923c546862a386369c435e3490b91d123424782657d3c1195e389c22f8e20a7834f0422d9628a783336c22e8cd0889f11442278cb696a720b40d89525085a11fc5a9537daabe0f6ca6441b783c612040db531786164df495d4e439c8606d23a3d3171c8e1d1ca955317a62e2ce468680d527814c5e0688a5d0e8e2f42034c069075d4c463b3876d26e54ae695c823d21f11dee3bd930d262a1da498b477ba6221dec3b79318a6234c4498752bba5761ddc3c1937ea6fb1dc43c4937ca2371dd43c0937e94a30a3c88d47cf8f9e0a1c52851b5a36a0a4414b91eaa36b469c14a91b498cb477c12e9068919b31949764213842623321bfd54916a10dae21b834686d35c1c1b5837f06d245c24fdc9fb2c9d57de85e83712101566674193ad1ce9505ebae979a95c3030c0e19416925f030cb8d487d95c254c20a4c0d3125d05160a4814510f90d763bd92fa84e74ee4a4a802f08520d7413955798b3a024a57bcaf72cf91fae3f586092f65546ea678306a7f709248dd53e78c5252b28b4c1610af65014b9c88a70b8e06221afc35f2af24f9a608d51b182143fe42090fea2bb56649fd905f04ba46ca26dd15d048a45a226bc4d709b6168aaf7c6030a3156ae42090748c27034c309552380ea6042a5fd4bf169d) (ReplayFast.packedGroup 6 0x1d2c16d85590b261e9c37886851ffa1c92575d06120ca08e482f45599bbe0b6c3a58b590ab12b9ea358570823304641a04ae3813e018c017435580aa0d544c54ae18cba10b2569cfa70c4d2b3e8098626925f1a8c4974acb82960202294c55d0a51076ea9981da958b133c44c93ed276a42ea561c27106012b061d991988123138c0484abf836a2e4c25a8b94957b093485b436d86da32ba55dcabb01bd2ace06f8c1b163524266ee890904ae493a54ac3a307420c021bec37d060928661d483fa87931fd41e4490984ba37723f2c11d07f50df61d4830286a750ec3478724818f0feca7a40b18fd2183400c8ca3152a05b41fc8dcf1432031c39d80b106a64c720f3c7e50d3e0e7a072c0e506fa24f441d932a8343050401740c78fea05b400c860d07f2079cb8e94f50e76286448483530342031a50fc0330409280637b827e86af0d5c017477b8d222aca0b7c16f03b119ae3bd93170efa4aea22ad81b143d0f7e0d8866a81bf31f462a80df17ce078c9e4957a81bf315406f8b2503da4f24ad040df8326037c61080d118aa116c9e7913f18fe31f421e84550dea080c62281a71c020f7c5ff40df98aa44fc63f8c7d140221cc63d86bf188a069c228843301be235437a97cb122a31bc1e580d317fe0c947004abb87ca358a141c2831bdd279e14189e695670a0ca4b4ab1850651ca234c28308d100861418020955f0a0c9be416985062d4a00dc01b02d12ab657b8168836f0a0c0db4aa395c205a2109c283042509ce1398168953f563c0b44a99850654da547c28329912a2e1418d9e936f26dc0b44a818506599253ec283215129ee1419520936b0a0c4da426d84da05a24b1c96302d11c4e3898168817302e40b4418b8506062a2b1c2830ac50aae155816894f33ee40b44a77850637aa53ac28315c506ee14181ba94e70a0c9e94a718506596240ec283103929b61418a6c94df0a0c6d3453b850614ea51dc2831475244e489816894d70a0c60e49498506252238fc2830e3d29a6141964a94b70a0cc0e4a578506510a52ac2832641293e14197ec94830a0c53a4a37850656f2519c2832d9128be14196ce945b0a0cb514a2b85065932514d61b02d1288e141966094430a0cae94a1f8506569250ec2832af9286e1419546942f0a0ca3a496b850625aa1cac283072924ee141893a926b0a0c6ce42a9855205a214fc29f02d10a961528168854f0a9c0b442a3854605a2061c0c302d10a6614c8168853b0a740b4429b853605a2138c27102d109be1378168842f0a0c10b433b85060cea13cc28304f10cfe141833e8e231c440b44337866e05a2391c2830e451c96141872484ff0a0c13f427d850609f238bc71702d1109e1418426816702cc0b440bd817a05a243dcbd3287e03d205fc4b5242215d40e28143017e04ac5218169052a47923e4c577096a18a42d394c10a6a24c449a9089101205f42db44a997de18f42ee84a88c631f2443d8630891b31f403b8f5288ab115424648b988a222e44644a1588ee5b7221ac43508823bda509c00b14260a1c1428fe89427403c1458fe494172c645fb80791881280e1668b6893f3552c5a649f193f227c498a49f9850e0a5497349f7a6e64b7c147935293e30a3c96349e9a89252a24f3c0a3084d278e9af927b05264be24f0c17f04a6591404049dda36a485c8d6829323c124be37b84ac8037006c4974273803609ca071c01b01c5038600d80e09383006cb8f49b7803654ea073c01b01cd26d600d942a9367006ca7b499f80363e924b3c01b2249258e00d8ec68e27006c38940b9803602e2291c01b0a45235e00d88d69257006c6ed475f80361d7a3a0c01b0e811d3e00d874e922b006c51047f180361fc2489c01b1b5d244600d8b2c8d5b006c35641e78036079a47fc01b1c3505be00d816e91df006c82c474d80362db2370c01b2f89163e00d858e8cdb006c690466b80365e5a0b9c01b02e5056e00d815a82ef006c0bb4669803659a232fc01b2a69197600d94948cab006c3a641578036055a2e2c01b1b6d16ae00d8d188ad3006c9d8453780364ee2257c01b277512b600d866c805f006c01744a9822a4f12234c6572ed9119614b8465219e08ec84f446584a608f4954446188c24a3c14592e688c30a5c147924a88bb117412a8dfe88bb48d4124926888b3116493e948125f5116622c8291052e4c5222cd28f052a4962229c28720f50f9e14792c287c74a0c94a829524b90f3e88f9145071645021e6cbf5079e0f7c1f28c36876f138c36d40618036178c030949527ba00ba1b6c4692ee233aa116c4410876359a0edc3e31bf23592003ca27000d05ae01e890902d5032e67a80ca82f319845e496e682bb558c77187031dcd04c67f58626819734343828cf8804f06c477a4021927623fc99081da8033009c015968b003200844f88a7908a628545348873086629dc9df943f136a032c1858d4707d62902065ca790cca07ec0fb86571be2151c537871d0b9e164c538402b905a5e3a010c0272d1600640fd81f703fa05742fd93d1139e008441680cb2326542cb77856930c237c4185802a81975a2ca32815c805700ac065887515320f1450040cb940e0f1454f402bab9228ca010d68b02ba17ec4e794e1038605749e88669005600845d9968d0fd243dca7980cb279a04c41d58178826307dc0fe836c8197)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec00897e3030e079c4398bac83cf21cc43681e321365f8c63097e31eb606a60f1863b0bba4f14066863d0aea17b407b81432fc606aca6398411c723aec189957527b204220c3c0bb03c618ec2ee80f7278a0334bf1909b2a4e55a400881430352079c2db8945276a4304439818718e5079e2d3887303c6426cab493c9019221b4572984118d63d8c2e68ebe835302ec06480112a7e02ec0f1863b0bba4f1406680f72ad200440a185b7128a4ed4860818390e62f0a05dc0c901ee01140f1863b0bba4f1454780cd2fc6426ca93863d0aea17b4ab494e10022050c9e4818303ce086c0d48bb7164e2f044eb89d9096a1f247f78a431d86544c3d780ba835306a46348077286e041425193f484370324bf181e327920044ab48f5703cf078ca70909b0c7617749e280cd0306549c31e85750bda176c07b8143273a079c79f8bab18be3d1428f821b1152226caba81091d720c4c5b08e36843724cc9d785392aee1bf43e088451b59079e0f38bb714c62f020f3c1a918d250dc21988691dca52dc57241a98b6e25149da90c118e2061e03b9160830706d463b8f4b128e43d47be401183c64f240088f3303065384793418383c64f2406480111e2a18b4bf18f09208603dc0a185b7096a252c49b85352ad23c7a008c18310ca03dc0a181830e2a17d487989450b4e5f8c06480111e323c049eb968b30823c3c627821b1d510046bf180c901ee011438a81830bea16c426487c503c64f2400881872cfe161425a81a91e46164c3ec937683535f8c06480f7008a1c540c185f50b6213240f193d72d161914a93884121ad061e78693d71e05004607b81430bea43cc9d78995129e22244a288f50f8a18ac2f885a72fc6078c064857b1d3e147ca898f0d15562a9c554956b096e5554b45984102e61bfc7668c4d1d4e112c41283dd02c61f8c1ce88071ffe061c0f3834b069206a400845f583c62194a7080f702865f8c0d581e301923cac4a38f0527ae531cb4598410bea3c6c7168c531d5a481403b83dd02c65b1c49f41838306078ca708f2883075f8c78581e32ad23c840f1863d0aea03dc0a180c91e2e17c425a81831fdd1c565cf81e327922e74bf18b930e2a53840da471581922e5474f8865172e4f5c5d0470f90ca3c22322cf0300ee31422cccdfd20f9163e005858f050e0a3c80a458fa01e0a24812453b847e4262232c0f908ca54aa238c43f088239ba232ca5d2cbd106e4398b26879f2f9460f8bdc8193347c30380c8877f01ac01740c981920b26107944e81932a5c20280c90b322a5ca2783bf0592347ca118603012617ec20d83cf05b60bc423243cf83b61f6456e843b079e4cec862933301fa301a232c6030bf6106c3ec849703860e1456e441b83b61f6404987cb1836434a1dfca971a3e17ec0648599289e2b5c2328405003206c416485d92002180ca1180930bba176c2eb80b7018a55840e18357077e106c01781db1bd20b7c172806a883706c44fe43bf82821f640ed8385051a2fdc3228929114a2f9c20d843f278232ec73984711ca10d5e23b83bf142a0d5c21244658192513c1648d1f0bb240043019423012617ec54b859917ea031429d858f22ea119460d458f850624ec32896668a7702dc54b94230192513c68f86030bb240045fa82c90126175c2cc852b0e1e24a42a1853b0b1e001484190d7214e07bc01d8683050a42c43cd87910c7a449c86d90df285e1a7437488330f5a256a2c7d4231a3e180c60d8a970592119623295ed2a92612c03b90ea88cb267403a8c828593347c2ec80c92002180ca1185fb0bb62a5c3a495412e3a13dc42d897f0806112c41487d91b32163c16484648b1f2dec5ba847390e62de2164c40301261f640ed8d990c8a0b242398e6b1852144c65d4473886621cc5d890c4859330b472d40c9a89e508c19d95611a3e180c2eb8a970b3203140df8b7718aa03246f882c90e2a1c3cbf388a503f21f7c3d485ab0ec10326acf80c88593166454b8d1f0bb2180ca11956103c6031419d8b7718aa06fc04985d71be21c5438789290a865f9c45287a912f20b24079969527ae163c4ce849108e616f492942c98ada1d8441688570b562fd41648a3e98ab0cec3278217080a076c6f44c458d5257aa61bc23f2ec130be6c88c21980632640e58d82983b433c14790a4983748ac648428d851a306c922829725a9306e145828f24e52ffe211927097ef2dd45bc886d16f919167438e71198639e474b86451cad2fd65fa95b1086233645c88efb18923bb40e58ede97eb10fc21c8ed11dae33445c28ecd039630fa5f3c0932662431499d92f123292f265e48fe51fda0a547f44bc997920a4414b901497934094149900e976724eca174b778146109c2eb8d1e96db35bc41e90fe96a737248f3911301f641c256fcf0b1e2e2b545cf8d67255e2b7a5a6d3ab190e17f2596d1e723d614bc8f24b25964a21b44398e4e964b392c4348e4c961b36444348d92961701e47ae45598b261d2c2ac8ae695fb2bf49874b07a08e03fc8574aef95ee35c42c28af110d235ea232cd411a8621cc69d445dab7e117457784650496097c9194aef88ca56fc840824920f1076e0ed8aee9603420414890ae95eb2c045838af520f92c1e149829521052c0685c908d0522437257ec29724ad156616d85592a9d2bde6ad85851ab92bd614b90b08ab3) (ReplayFast.packedGroup 6 0x25160728b2a909b016401740e590962f4c07283c3a7a2167406494ea81cb26749df81b503522e7c0648b95133a164c2ce8b9717262afc072884d0e622d9c29983c3030e2cc21e1c1b5173e27bc1e18b848a6717bc2d3862d211214cc4a28a10878705940b08b7f07862c6a4cec84b133926a64ef89a913a621d44df49a9948627644df84ab019224345c08d2b030e27144d489c9138626b40b088af1361290e4df887313bd28fe06492c894470b8c1a04a158b522b1c0d48f9910e63e5a48dc4ab00722ad4c29891a93eb1a54bf44317836a390c18b8f2493af5d8c5cf8e171e5d021ea0780868fbf3acc1ee8c58859302d401740878bbe175c0438a7f054a5a3c28b4087808e177c2eb980b0592177c2eb97fb0a2204943ef81f7177a011c2d785e10bc602d4017808700ba511c653840503b64074806901b1f7e27d47f947dfae7e1f7a4dbc38502760de61bc80108b330c3c3c2930288a71664148845293370e8cb1a4995a3260042229c45320f925fe12f899a870b0e14008447388e638824adc46514ba2ce24a7cc1d218904fe09f836690074b8c40192de926f0a3449b82dd052e4ce249bc28d05ba49d2497d33704924ac248bca550c4d0efe2f185df0b5e0efa436d33326920a5c9374461a24654a414b84609063547c418828f052e4922418d2e505164a32410d07b051e4232230ca51224505ce0b980f681ab36d468080d5196d02b6520841d01590b3e23082ce8fff110400847fd90421ff429944b1896259fc5fd8d770396324a258cbfd192a072c6bf427997324cd43ff933a815b290452780ad04f100960128017259111ce3e7847305220a1cacf91a488e7472c145959f234d02eea019767002e53a2058d22f25e9004605880c91cce004430280bb08e603e40c38b81277e243465d92a11a5639a42ba8c290c6639940b084d30bee260ca428a490fc23052008c473016239bc2588e69002232ecb458d2b1852072c7324011816211cc07c8010896302c49eb8e731cde219473840bb88e603e405880190192061cb458e67197634ac6148e6502c201dc2c285f7017639a40698a530396302426981e5182e12dc35b8e6f0796292452581431cd6112c25886051b7e069472d8b6b106212b205dcd2b2d16164c3a5800501762b9a239cd2716ea02c60588add1a4e061c05881a9198a2df4486860517024efc61a8e890b3a39ec604898307aa1fb472c40bb80b25632058c0b12d16349c9eb81871a5602ec2398873186111ce058968b1a4e4f5c0c38d2b017611cc4398cc088e702c4b458d2727ae061c69580bb019211cc4368e851cfe39dc2e78c091cc2080c6fb486d8162349cb4593d7030e34ac43980bb98662dec66195d71d2d02c600c87fb01625a2c69393d7017634ac0638c3316f63a1c6618e7907963022058c0b100320f2c063c7e90c0a4efc3a6881e81631fec06380b12e3a080c4368d27277e02ec6958575122e309c65c8b731cba058469780d12dfd245e06382032e3a21b43028019277e1d34a7a948911de0eac1d483a10ff6349c05d93c927ae03cc1c98433122e53cc4148b33125e0cec4c4952f248e0cbc0288c37256524be43687a3055e29c415149178e761e3c3cb8761155a288c15748ef8fd21d04131865111621a543cb8760818f5a2c6938019122e21b43a488ef0c0a031a48bc1870fd2245cbef83fb0c0a43849df4917855a006424583fb0cbd222621f84311cc516e63f78ca10b7121b6702888916ca245c4368e10922f21dc693819290db22245b281ed2faa21b247ac5b728be378a444ce052d16306443680c9035234ac7048e1529d6381c9eb8e0d00ee5304705486d832621d470947df9426567c2c747c9838a011451943579bbe0d5a3e2ca8129351ebea278aa28163080c05841798ca205e22dcc7e90b71184e2bf86128f5b011c72043f987f236823d4cc1f25451d86ae38df08e2b1ef45ff46ff80765d62368c1f915c519b60fd892e895307b4254435988ee5df429b842910620d64256462f83fa1edc25645338c5e14ca322d4232a0917d62c2920c8be315fc6674221824a0882235c24526f1074623581d0865f030c4db4285850a0cba2e1d6790b8517363a48a7a8afb15f448b45358af612d4a6080fb1ff614d229cc0d7096d131e348868b0f4112de894979a8353173425b853908be21b44348d2b1a4e03245ea8f571eea17dc03b8585098e04440d48f888b9b21a469385cd16f614e46958d270b9a21a45d680c9177212dc4d194eb036917369df8575170214e425b88691a5603242e68f411ec6333c2538c088b9b2e0429c88691a5603242e685f11d0e2d74a758f7e8be32e046958f468b9b4efc2ba84b70a72058422f84c722a650142e388a7201621a46958d728a7312dc22f88691a56349cb45884b0192320c5948c6b18c22e042c28c0f18e512de4348d27030e5a2c5f584b710d234ac6938187019253ac68344b7896e21a4693818701922ce467c8b5d198512de4348d2b1a4e061c67741a9819a03440d4434baf2a1454368866c869332cc5e08b3701ae2dba10dc65703ee19943928bcc8353164c5c093d715ce1d2c5924187802203dc0a181e329c218ec31e909b0bba15d49e280cd0176061c0da81a903ce21cc63c41e780ee0fbc7bb41a983c653840c381b501765f8c84d801118ba21cc0d48acc830f)) (q (ReplayFast.packedGroup 6 0x1a9e30287e9103e0f2c02787c11b0e350c6bd93e718051a967438b7b3026330a140c1d5135637c405186050c6e1fa443097df29e620ac52a828105e25a2ca2794710b9118ae530878722351726a798621287e006406387e90c0a2f2c40f8911133e1a9c93345b5a27221048984573a19e21048624317809e0c5c34397e8862f013c4fa861d21ee07a430f861b0c0a18dc0ea943f1be202e405182f305021204a8083171f762b3c80790150ef221043a3431783d207546f8861d21ee02e417980a30502080cadd86050c6e07a40ea8df1287e187487b80b905e6028c14084812a0209f43f4881f00320c5c06183be862f16a4a1f80c70c3a43dc0f481d51be20bcc18b89d70172028c140848104fa0f2c9e4806d0332513c2b9975513d630aa2b9c5a9287e031c18b862b0c3a43dc22586050c6e013c3e0932d156605842f998110312229c45493ed275e5e6c2da92a10b2248e20eac0c70c0a0752289c7e91ac62fe46ad8b431abe1cbc4c18d3312ce323a1cbd2f721624bec1cb929c84c710f4131446f883605840b18b2e84c710bc624417d81721d82027d43f009d02e637b86eb1be1013eb4580b9009e52243f4860502fa098c1018c38831b070c9e4417d8172013ca4480c70c0a1874312882d105618dc0be88570c0a20b40c680b9009e031c0ea809308de144c2e48b6d1dee58744554513812615ca0c6c0b9009e522420382632d160632131c0c721ee53cc43f8d25268e19446f882f30ec1063630280c7031a07568d08f3a831b031c00c9489009e02e4203861d0c4a20ac9e486050c6e05f442b9429031a51c43b0848b0d16394a0c6c48903aa1d84352868b133d05f61318d25268e37c43b08a2f0eaa513c2d140b9809e50a41e59489018e1fa4302818d0c9e22c4026817d09ee1894b4586ad0c6e024c1a08343183602e45b68ce91ace31645cf8f29289e144c2d1844b25351ab6027809302fa18143f4818d116220b42b9c46f24562db476c417da91250a40c6864f009a1a2430287e91162013c06384f706820d0c41693c90c6e1d44b45817d289e168c3aa846f0ae61726953917b2f7115ce5b68ef71de643bc3b390ec88df31245058b6c82fb013c30287e9031a22c4a1480c706820d0c27b8625017218dc2ba93c90ea20c2c0be944f0836037c2d1874d2f9611bc43a851b8dc23182237cb6d021a30f4bc088988173181431b8019018e122423782630b460ba49c880b882fb18140639429291218dc2ba804f27921d441a18341031a193c02687e911620c2c1e5944f0b465f2c28d817d0ae60a6459e88b5116e241444f85c92bb634b43af45c98312043465445738c0a1fa40c688b12852522402780c709ee4f243a883410c6e0d0c310944f0b465f2c28d817d0eaa2184a6b857309a215d41e586b70b9233bc59c8d2d0bee01dc9fb45c98fd250a406383410c0a18dc027818d11620d0c9e4944f0b461d54430875116da2f6c47e417d82c605840be8b6d1999146e0639429279218143f4818d11620d0431b804f0686513c2d1875503865f2c3a8851b02c605843568b2e8a37031ca14948909ee4f2430287e9031a22c41a08637009e0d0c310944f0b461d54430801929ae15cc2f384dd065e0d140e1844b2f961d44327804d06160f2c28d86ad0532069c59e8ba5116a17242fb88f9073a3aea356cbdb16da416c82e87671a19146ea1483cb11910636a149489009e006406387e90c0a1ab436d83410a361a9c6dc93c9031a51c2464c1b50be6061445393ed119223f459c475f97b601d414c8d728e77106c06f874d10ea318439d8c728e9b21d45f5473b958a21d4370c079180515f62be841b01be31045ef8c4314162b122bec6e1171a2e1c5a0857d17111b8639d86e119a632342be8cd48e773bb443a8ee88dc30794a0280d31aa222642a9404fa986031ca4480190dc250a436986ad09ee1b344cf8605125a3cec3f4873b1be2013c0238087101a5caca8e473b81461d7a27bc85d06810a662198d46818f4f243028bef277e273c06493d7003200443a69489018e20b435f8ec10362080cbda80f30e76561ca7d842d1d5e27d40e1829913620b4e80c8fe906ee3f3214ccfc11f7a0dc47db40c78032031cb4587e9053251c427b4299a77e00643a694890c0a031c69593c9139e0324477848b07260ea41d082d314e20a640e194e72db2262415181790ec126c64ad843d254126b604980f32542306c824429985420a64599866115590b4e16993bf00321d34a4486051a564f2406487e929ce26ac6f888b12f621e3c32d899e85a718145f78d2b2d16024c4e793d701e64efc00c874d291200449e480c90ec6212c3cb833b29e620a459981c329ce5b643ee866f05a626b44d8837122da45e48bb905122de092c8ec49b1a322414c8b88a6522f926b61b98389248649949189263223a2fc483f42d38126415c8818b691536491cadc82d29357511c70c948891fb122443a89ab166a51c4063474fae3a1fb44e8874f170623f24a2c0e517b11ea659c8873166d106e58d8b2908362c6c0728b2b0f522ca435f86051632273c5878b1511aa2c5cb8e89b091fb1f4c0da47a9928a07360e68187137d073658d8b0f162626fc06493d71a562c7c59087a9163a43040e68943034e22ec58c88fd135926feae68b1a936321d406f49ad84062c5a4cec0c901bd) (q (ReplayFast.packedGroup 6 0x1e7c3ce80c905b205ac19c833706121f0434a86ad05ae0f2453e845d00220cdc11680c902d6194c19c968b14360f343038fa11a890f261e48a7d2d1653ac22e8df7309657b461084b10ae61c1c5a243c987922c34a33845c8793359453e845c8613164c3cf87970f3a032416c816b06720cdc327830907925cfc34c4309950257cc18442d982d60cdc16c82e7090e197c35386ad09ee1afc107828c8d7f5a2c6fb46ad8d2a0a34b4583cd00211a9e0b583370f421b3c345828d00e637da352d2b125ba453cc2b93628cbf05ac3ce868d0d2219561c281c30c7905aeb45816a8c1f092c91643c98a8a0124b6d434d88760c5a0b5c33702d637dc20183c90f3a032439286ed0dde0d34289d42f0c790f2619b860f05ba0f2419c97670f4203242ce96db008a53ac3ec838487930ce419b879b0f2a1e7c30781fb05b20b6c16b87412ece21b41e486550a264d348a18499109e153c2ac8f228a27144c49b46558ec64cdc95293392282032437287c5132e2c22307d767051914ee29d9299047a42aa29dc257047e4242167c2cf256a08f487342cf84ae14ea0ffc29703fe0b5c95c8257047e427a0ffc297051607fc16782572159181e027833906164efc2ce81870352326c5a88d751a9a2d5460245f18b3a5eaa2e4cd5b1abe2fe42f88c8e8afb0b6416b82008a27210424c94a284030804942416b82d624341fd4201a46e092c842416b8a26537419b976700221fec156857d05ba0b6416b82010f3a1e7c1e4816b266e4ce499a8d6b109e1b0a0b5c33700225d9c10084f72fd21e7c2be82d700320ce421d8317045a09dc4f988d702d50806999926f040208b22bec28d0f3a4ccc937828b25a5144e008890d079913de3cf881889172bdc5a143c9a65e4cfc14b926a872361440248a3305190da60728ba084f3092412f9078824f48f4947824b2119032e09380cb0b360d0a093c63d024e0d0a065c2790c6e176c301860706d21c8c185804f15ae18f40f6833f2cd60b9c3aa8bf517464d7c9a8923b093a032a1b4c27927a218dc30195030c0e176c2ec8723009e2184bef885b1312188431e856b024e0cfc5d18a1715ae0ab416f883104222fd453f935f255a4d5c33d935c82bb028c16c885f274e2952065d23b02ba319c06584311a8d09e60958342846f21ccad441d58b421eaa0afc12b0c79031e13c89f710060a3c402933e809f075402780190c0a4efc9e4815f2b6e031c5e5865f2fd2029c2e4855d10ae50ba063c1d52d16031ca1f836902bf07540278019018e18140af848b2a320e4411b8bca87231f742d5885d0eb508de243848b02be08dc0278019018e2f2c48a875b0fb908de302848b139e07549df87290aea5a2c185943f0032031c3f483cb09ee0d041a18857252e513c00d8db9079213441a282370836037c1c8887518a2604c5f0439198e6604c5f5423789160754a1f82030c0a273c9df872902be08dc2ba968b0616013c3e085130afa21d43078f5f19f2341c31483908c1f0f147769813172115f6ac0857d191e33a4a918ce28afb604c0b08f1b0e423c82289c48b018e50fc0ea84f710ae0d04101815f0c0a273cb4586e10a2656047898f1d19ca292c76a45138406057c11b93bf0aea18144e7968b03aa0c2ca1f80c70e9e01d4086889d120a43a47bd8d031de2251c2e78f908917057cb45804f29e620a43ee8bcb0c1e1fa4a388860868f1de43b68e8e862f1104bcf415f846e4f249df85750c0a273cb4581d5061650fc0278019018e1fa42d487d30fa2122c43097df29e6267c18b844b014e244440f94390b92542c02d86a916660d040af95cf028604741e683470a26306cafb8996868f15f4217873b068e22e44cb8c8a89170754a1f804f0032031c47f8340846f0754a1f8019018e1fa411b87d3091616ac27b448b818e08dc9e4860503aa50fc18b87eb06861eba18bc0c7287e0754b45834107f61d4c08e4237809e26ec02782370c9e60fa11bc3172d16195411b83fb0c0a273c0ea80191796197c2d5885d091508de06382368cab031c0c98317277e15d430289cf2d160754185943f0032183c08e89150e520f2c35288752b0232ecc098e688c1f0754a1f80c706810c5e9e493bf0c0a5a2c0ea943f018e1fa4adb831710c2029c2e4836987f65f2c1a0431783aa50fc063875506810b4e1b4970685030b4c1408fcb07123f9a140c37306e23f1a0eac1d5287e013c00c80c70c0a18dc18b89ab1be2028c14086552a321a9c35685290c1e43dc32f8ec114aa5a2c408817d139e030c3aa82ef0d7e1b866c08d8d1ac635e46aa8c970b9e2d2a353c019009e07543028637062e26ac14086551be2028ca1f95190d5a14a430790f70cbe3b0452a968b102205f406186a705de1afe4bc93a507f5195605c8df10fd21f4c3e888ff0caa1d847608eaf0a7a1072353c6050fd2207c14081d5135637c405183170c6e50fc02780c72a321ab429496d90c1e43dc7608a5502fa030c35389cf0eaa168c37583cb07f61afc9d2851709a21b8437b81a710ea357cac08a491ab91bde69c87211aa51bae35f81610dc321d45fc46bf90ea323a353c31703aa26ac6f882810c0a18dc05195190d5a14a43078ec1018e4c9ca1f87e90d4e057c2e9974b302e360c64c8d7b169e300c5258d568d5b0a040ea89ab1be2028c30280c72b6e4f0c35f8a01289d) (ReplayFast.packedGroup 6 0x1e5c51140018d3e0004362400787ee15d431b85d9067637c40038a770f4d0fde0648d2b29d6540c5408187031a21ac06387152dee17344a383f71062164c20b43f7814628cc2138045204e21041fb486b8272164c0034715818e1c5441886370146175c2134715830e032454080c72dee164c3cb895b08c2028c5198427008a3ed47e08fc31f8a34c47db45cd819234aca7595031502061c0c687071152164caf98007018e1e5c20b80a31466109c02283f703d2285220bc46110d64a82003c0c9004a37c45e480a3146602bc2138045132a0e1420b85cd0e2a189c0d88006915304e44189033018e279a43fd2a110db256c435c8730691105e1d0841706ce198413f4861898e277242ed4bf1805213637d96ec84f309e4426465592121952428c0c72b152136adf884d1d6e4202426c25713d920ae01e809f10992086091833a866734d46e542b393fe0acc199417582ea4e2240cc53d0a511f563ea87d28fd3006c6dc47d5809e1eb23e9c01115911eb60c9886f10ea3a6a270c545009228ca22ac0a3037e50bc7e4973683ab110421d8f2e831b349c19d818d041e03243ea80a3008a0754329865b0b5a198455889b50506115427085f1070a28c424345f18f6e20440ae44e181921e8ca8e93c883ab06343ea8049007a17c405187d30b62083c008804f0fd22f2457a845509c21f7436781d52d160ce2270c7d5009200f42f880450026181499187ad132a0e1427087ed074911562c984548fd306343e985b10022032430286f12f621fa4392418d8fa616c410780c91be22ac4bd8818c8fa71f4c40c946930c224a240cc0c90fa62ac41078605031a5ec4ad994e0831b1fac0c68605132a5efc401c799277d1fae0648d2700491fa645887ed0f5b1eb43ea47d3841e37c43ea804500921f4a3eac0c91a4e28ca3e9c20f2d1a349c6f880c914fa2bd42f8968b16450f2605a815b07911f4634684008f8b3b2c68a47af80ee4eda36ec59d0db910063788400839b07341898c248cd31a1c3344317862e396c21c8e70886b10d40c947a18f421ebc87242118f4208443d7d36d09d24dc23d0c7a121c613ac9b747a189ce4e8a10dc1fb04351e6e49d8916883b107448b4761adda3f447ea82911fb503765e4842681b7036c00480dc8ebf4b84a5090130eca405a3adccf312751d567d982951f5d1d4e81b829520451d3e8188295203d1d36962828f25f11cee14a828f22fd1cbe14390ac8def460c143918a86bb1bdc3c1835c8def4d743be92f88dd74bf49b1877126d11b8603196f68d87451cbb346bfa27a44d42d991008d5b2d6421188a48d4f189430f842114e50a5e14b96f0800f001c14143e3871a0e3c93f429787c60a5c14993008d331944bb342cf944e0b3a13cd5bf04aa09e232fcccb2679195686695df2101181eb0b8c8c8bfb1e5408c4225818e0892070c0e11365172600e801f2fb209fa241c4831585064e00881928afb0e84afe4573a78e1a8c05c87568aaf0b4c0c944f783da29ba263c0a312762954a1744b189620a4c14a9280885306fc2148bb289634da4148929281770e8c05d43438ece1db494742ff80b2017417f8a01060d0cee19d80c70685122e3b193eb0aae21aa0afc1ed02bd11762198d38882b40a4816876520550ffe193832906d10dae0fb81fb1be10b3e38a862684030b3c100435f8a8e1c8a09cc9e315fa0a54148928c80c32e7c5bf8369137a013cb4583ff083604e407b81e3008a01845c2835f06d504e61b4968b0836058c0278b9d0bf21f8c5988415170a21c409c8b9b17264f5c0649541172e4a845ca8b6709a6428486043cd81c65b040174139809e2e7469595d080c3018409c8d2280c320b42408d2300c2560a1e4c1c52b4615a21bfc9511ce50d8eb1e808a8673306c0d4833786fe01ec5d7807518c5031e063820f066d0b6607185fc851b06ac49541ff808e2a3a0aec2d30021049ea1d88a52709031e0ae8339066e0324b458a812936061c69580c70f3a164caf9812708c205ac60d81a900f6371a0b5d17510420a5c14590ac80f70dfc8c2807b0835049e19b83390192031c3ce82d71502061c2c995f30f3e34aca75950302ba5a2ca4d830b02d60da460d828d14ce41040ff8391024e421c4208ad4851b17246b4416b818e164c3cf879d066e0ce40648d2b29d60574b458a81293606a40b58d7d1aea36246c2837f298105ae16b8a6703fe12642be40c782ba031cb4593bf0c6e176c2ee816b080a5a720b5c337019218f40e193bf1a5653acb45816b10620b643a5828d0f410b660ae833706720324b458187150257cc23082d903522b946e385850aee2f1216cc36306d10a363ea8405070905ae9df968b080a0cdc064863d037e18dc2eb943b05b21c920aec3372d161d24b8e804f02d6100c6fb815d051a1e7416c43919e1e034c66f43638aea024c245834b161615fc787434b9e0215ec78140c78672061c063430990a23cda116c9b706c60042063c16b0cae19443278339066e03241168309018e01cc54087c5046a4efc6fb82d9051a21b41c88559015e5b6c4c3804503620e141a5868708ba2bbcaf642d98d1a1952063c33730a229d40b5868b0d2a1a44184822d01920b6419c84c710320b7403986370f8a37dc301863d129e070c4fc8c1b17ce12640634309845a01cc31b8605080508b624385930b3a)))) (q (q (ReplayFast.packedGroup 6 0x15c93f81c7059a0a6c45e92dd13d24ac408988a90a4d071e454833f0192164c535414ba4fe0ab403e90dd00ae0b849589613119622fc01f82db059a234c48792dd0dd20b949aa844514b64d8a08cc545015b0124547407d80ae01f499b80db0326015c02c803f015a4e349b140ad8e52463a03ec03f00ae49fc454902512a60cec8ce803700fa1d8c1a082e105b64ac496e89e9044222f49fe936280fb49fc02b8953233a00dc454833b007e01f4271850d26c619dc34e8af280fb22a447f403f80ae01f486e803f28ae043a01fc05724fe4cdc01f824d04aa08ec021d2fd26c62d5c958403f80ae01f486e933701b6016493f88a9007e467401b80ad0232052c105868326b6141c021808e829701f486e8057174e4ac493f88bd289214fc33f411980ae01f486e933701b61ca408c40ada4fe00fc8ce803700ae01f486e933701b61ca40568119a2e6064a056cdf11152071c45e833b015900fe99b805700fa437402c927f115200fc0a59363040a22f408c8df1011e0cec2839410823301f486e805701b64d7c08c92fd0eee064a08cc2db00220462102c14b26c601f486e8057266e036c9af927f2892071c5d392b10a7e4d54178819300221ddc08c92fc838f506ca24805711524b746f88b5725620cec133414b80ae01f486e933701b64d7c0a2c76f0325036e93f924d070600648ce813b105502b699b927f04124ff4102935b26c65a0c1c1850711f901f602b927f00da00cc05692fd01b605145ab807d25624cdc4cb86a1029619bc341868126b64dac0e38205249a0e0c3db919d289632842dd9556838f49fc02b88bd289214fc9ac414b939a0e649ac4145a6be1ca49b191730cee2be203ec0db015a4bf49af805724fe2d5c958807d05364b7203ec23d006627a403e88bd02f65764340984926d501f6163961311a222443748055010201f42bf85891609036e056890925f902b69af927f0e5222a418581010eee093c05687a5169502b605680570616027c6f888a9204a036c958944505da20744b58a41126a50bc47440dba4fe093c9af810100660d5427184e726b61a2402493d1099902b61858df124fe093c9af87770202015c392935f02020bb405682bf26aa4adc90b40ad91522cfa02bd27f229e051497e8df10582015c86e8033049e052c9af854f0eee02b422188e511c24ffc4ae86412bb102b697e935f0eee453c07d80a30e52409406d8773266e02b49588355161213ac27386e326c64d6c13f827d286a1504a5240ada5fa4d7c8a7854f01f61ca44549025168e15c42b7979d09ba188431187c9015a10a452b83a326b658fc1f9936281b74d7c3bb854f01f6014c160872911520b2c03e92b11116224444a895d11ce036c3238335038e117c9aa82eb153a2904bff414ba29e051497e805721ba03ec93f824f0066014c6f880a3115240940a5817b059601f4958888d117e0b3427086dd26b64cdc34183f3151a082c9b1936b249a0e0c3548687233a22ac4da884c8297453c0a292fd00ae437407d927f049e00cc6f880a30e5222a4812841b07c613849ad86830ee64cdc36e92b12652052c02292c901ba070429e841d060d052e454919d02965a340da477382fe507236ec14525fa453c02b90dd115237c4270935b07e64d8c35480fb24fe093c3ba8b4b000e1a1c40886dc87c74bf412782cd117e238c3ba8442859b1efc104936322c64d6a02bc14525fa49fc02b82cd0ee6014402e92b1047251b446588bf104208249ad921722c61514281980d03864d8c9b5919d07c64a1a410c03d1be2028c4548a3e8ee70b3402b81450e52514227bd393266d0b360a287290f4e015e01e814525fa453c39488a900ae4d7c07f854f0eee2efc9d5857109ba01cc0464057828a4bf48a7927f11520b349588057047251b446588bf09ee08249ad850302b2024a27bc14525fa22a453742cd807a051497e927f11524f7cb5b936309c6140c33b82512c024d6c4b7803b242e22fc27b9380828b453c93f88a9204a051486e803d10420a6c96e8dcb11b24ffca2082cd26be1dcc48692b127be5adc9c993630a064cdc33b935b04aa00ec9c0490da04a57ec440c23b047e4cdc11093628ee722a42ce9466859b051486e88210ee6453c2a7829b25ba372c46f890f059a1ba439a86a12fb64ac2410c145104243720a2c06d028908969a183fc828f20441124145a29e49fc86e803300a607bc0a280fd26be485c0e1919d12120a6c96e80991b96236446e93ff28161efc9b1916326b612ac34182090dfe220403c814709752426454833a828b453c93f88a92d16106c48480c7028a032c5e94145915226a402981ef0536513c96e8099154a372c2a6854f11b24d7c9ff85a30f7e180ca6193630386458c8ce85bf028a06d2484d68b11520cec1a0829b1a56280c96e48ff8ea2485a47ed5f9233923be2d9891a9193611414f48b987c622c60e1919c91571a1c31742cb8486015415d82ca915307b490b486b81be0f840c9476184ba093c9b1984524fd1c9695882bb25d2262a2e6c0412c6a193c10b407b812601ec86e411780b2045cac640ad85d602b207ac48b01e907ee2d68a1303f61bc42564543943a173434686f10fa2559439285470a861d8432d874520061f5a3b0c1c3014628744da8760906350bc6fa4715825227722e6c1c31be9105e896913087ef) (ReplayFast.packedGroup 6 0xf4b45800126d222a481280db01ca02342d192d710a63f22072d68b00a2453c01f800925fa485c31a81bf00fa036c0f180fb21ba00049b490250a1a165c9b1951d0f0e215c9aa849f19ca034c78e40db80124bf407d90dd007a00fc0009369115240949de85730d361abc355936325624b5c09782450f0e023446984e30a06257c9ad86750d8901f600492fd00a2453c90b803f01f64374b4593ad2925015e0009369204a002497e8051229e485c0df93b3007e18d407d90dd007a5a2c45480570aba164c9d68627011a4b5c35588530eb1015e00492fd00a2453c90b81e3007e00049b488a9204a4a8418f849f289e02d49aa8529285e215c06a81a90eb9014602881e3242d014601f800126d2159400492fd06d622a481289012a020ab417d8df12562027caf988192bce014486e8243242e18d40df942f28b61aac42987b9277a1cfc9f087630f2619bc9b5983926c500fe00492fd26be03fc080914f21ba5a2c08740099152485c01f90dd00fa0cec00492b1266e091c02a800126d2500496e82a524fe015c9b180db229e029c9aa82c30732087446588bf143e0e0c45840dba69603f49ad916326bd01f601f90dd242e00049b4940125ba002495888a901d649fc03e823d0f2a1a8c19d834105d2051c8a7936b117253f203ec03f21ba22a4075927f242e00049b4940125ba002495893630676015e12587bf117a51244c081f126ca453a021d68b01bd00fe90b800900024da4454803f0ec61e5406480431a561d42021d70126c64cdc4029363125e4cdc958869f007a00049b4940125ba22a493f86770d4a029c547807d26a900fe90b8009256222a419d800126d2500496e88a9054a00fc0218d290ea1010e93f800126d24cdc0729355093a015c1cc914f0086036c1fa936281cb00049b488a903c101f699b927f0586015c1cc914f043e036cb034057a4fe4cdc11d839929fa0d44b418383249a101ca25919c80870ba42fe403f854a49fc000936928024b7445490250f2e00fc8a78043012605649ad88812695010e286850326c64d3c9ad403f80b20ba42b2959c80130024000936911520fda004c00126d2283486e86af26be03f46cd914e800322a40048001067600fa000c00911520cec000804325f900060008ec8808700049af877700fa22a45a5403fa5fa0024000935f007e1ca445480ff0202011c8a790dd242e027c0ff805900e6078c60694ba801300049af807d007e0a9414f92fd25ba1ddc004914f01fe57d2004c00900864372004c03f054a4bf414f92dd056a00049af877700fa0404aea833100060024472888f00fe13ac02b40018002437408992fd242e0394958898b1196247401f88b1008e5fe4a07944726c64d6c68b936a822f193c10a40e5807e083c01f80472d8a4dac072921700fa070ca2796b3233a503c6b085b326b5039600090dd02264bf407280fb229e485c95b849f26a9039608992fd00fa22a407294cb266d039690b811325fa01f401f8729115240945a1863503d61dd4072849f16962d449aa87a30b3a013c34594cc80030664958811700b2044c97e814b25ba0ad4374803f008201f439488a902364e34271850326c61bac9ad8675000211ac29581fe833300fc0fb81130296045c415805900824bf403e88a9204a5314b5b93930c16059c27d933727e234f42f582f707764d5421292cd0936353a08bc11302964b7401f804125fa01f4454914f0132045c95896b722a2138c281936326b619d4b00896d28365a3c0414117a29e4bf496e82b50dd201f439488a904321a8418181170c95052e01f829f022622a497e8a6f007e28acaae41178b7a2cfa089c113007d01f601f807d022722a4075407d807e4bf403e90dd04ba1d849b1829f055501f601f804725fa01f48a781f70e5222a408994c501264ac41229363119214341b1935f169a2a72089c03f2862044c99b819b115200fc023984f25fa01f4394902525ba045c9b182452562017469e837d27e1045e0899337032a46740cd88a9007e011cc2796c526d601f48a790250d16611419e880d1b96587c6f088d926b6138c6f24113807e011c97e807d0e5222a4812825b04b209049b190dd25622324a6296370d525adcb1283050c1605b427e83bd0bd501f601f804321ba22a403e92fd01d70cec152407d84ba015e70c9362808700fc45480412d165b8a01fd27f00ae00fc03e804321ba0164812938d26c608fc12a84f72561010e12b824f047a010a03ed0251152015c01f807d1be2027c90b80eb21ba0dac415811300b2052c1789355038e4ac435092fd24fe513c9a2935b0d06082445e88c72892257c15b93370332045c271850d2c024d8a089c03d038629f40df84c71292108c0d9969b2bce162c08b40eb8296071c958921700ae01f46f892fd007e49fc45490250066262c08988cb0232070c45f935b233a1a0c1058377264a081413f80eb03a6131a13fcdf111524094af9855f04cf50bc21184c6840b03a42e481d3884611520a5c1c7256201f46f88057204a052c54390dd13ce044a0a5c1c72562485c02b807d013e37c41b5803f204a074c213944f0226542486e80590295071e90b805700fa027c6f8836b007e22a481280f180c60bb437080f103a6157c0a5d42f126a1be4211832e822701f497e803f24fe262ca7782cc80fb052c03e90dd007e)) (q (ReplayFast.packedGroup 6 0x2e049c2426f803209f402687170fba17fc4b1826f1226207c494827e83cb357c64781e517f109fe2ff80192cf257041fd82290d6a137c0e183c884fb0064026896304de181440b426f900601360269447018e00640268a7904de09c436486cf095a203c2f881c30c7509be063804d14f209bc6ef8271277e09f43d1874b05ea0bbc02796e914f200649e480c3077e1152026c04d2d161814a6a404da77e006406386cf0d921e4c155827104de235c25685ad287e013430289cf1702516a026c5ad0d921b54063804f2d1618144e78b81009a206c1fd827f1b820c1c1d58a5900265274bfc899484ff15f4bbd427dad1650fcabc93be84ab0a8ca678302834315a40d0424b836212ba123cd4b1a8a2d246a281a91a9a013c4398d4882ff05fc8f081c32311087e2d891892d2e04dc65592ea80ff37c402390b100a6033403f93a103865b14b4b421daede0e54ba380bb26024afc9759189026e23ba10cd68b133a31aa104c1611a5908160b094ac83e307a442d943b0b8907ae31281c483c3150c1bc41d3aee610020e6c3db0832130c519414ba906052c4f8825f0331071e051869904f906d68c79260836737c45e488608307060c0009181051246220ccc1990e5e42e20ccc28f052a428a0c1c73b0ded056634c82828297052c147828725e5052e95e829525a9051eaca83ed0c0d04be2a38df082370ea41d9815c8227160489d410f92fa111a07ec187268103960928a7c80f71d143658c452a35018635386ac80135a2c20d8187019234ac00480fc807f116c29c400980f61bf4695968b0836061c06493d7009e01841e181b50be60024b8e954108de039401f8bb9175a03ac5ea403f836a013c6958187019221cc59b8bb7175627bc5c74009809e4f5c695818701920024439895b007d018602793d700f61bf4695968b0836061c06489bd172a2e745cb8b31172617e40b080eb036a17ecbb98741089612dc030887e80f734acb45841b030e032408793d7009e01ec5ca8b9716622e4c089887f16ce12dc233846d170a080c5bf4113821e01ec030d71d00c2004203dc10f00a2013c9eb8d2b2d16106c0c380c9023617ec0898bb9175a2f0c59c8499096e21fc4288749197a01ec6e94113809e4f5c0c380c90225046e087804f0192554c087804f030e1ea40878051009e4f5c695968b030e03240898bc32d16106c69580c9030e043c9eb804f00a2044c5d6976502c222bc5a74113887e10cc439800900522e3a087cd2b2d16106c0c380c901fb0da40d48baf17762cec1e181b513460042075c5770a3e134c2d38629096a1ff2072cbc103062e5a058c0b12539036e0ab969a80af0aec39940519a565a2c0c393d7009e0324028805701b62e7462b8ce71e3e3c240698077182e53ac79340dba7ae061cb458d2b00a2000402795b10192015c41d80db08362cc45cb8b9302c215dc26980e5116a24fc2a890c10e524a8408e95412f45039606489051012159c0da96ef0286327400840dba7ae061cb458d2b00a2013c064805701b62f846288c4d2a2e24fc485938717f1036e9eb81872d1634ac0288001009e56c441d80db19c226b4428971d2a821adc75583f129c9036e000818727ae5a2c695804f00a256c406480570e0e20ec41f88350af6036c66e8077135a17e4428971d0d6e3324a2e8999100d036e064804f27ae061cb458d2b00ae072c4d381a71d9a00a44d640579e1e2e5478a8cdf1e02072c62740519a565a2c0c393d70192015c4398051018e024c079895b007e412428d808d80ee01d46b9405180ae21cc0288d2b2d16061c9eb80c9011a03cc4ad8093226200fc8248313039a01dc71c408d8f465a2c027811d011a194c3458687080608b2046c11d0f460dac695968b009e0234a48885a811b013c2d5809308060f5c35490c525da4a94121885c80f7013c4c787b50f65015e028804f27ae061cb458d2b00ae04746fb811d1a565a2c027807b0126100c862407b9a565a2c02789f880af03cc1a4809313f24122004c34900110146695968b030e4f5c02780c90e521d2407980510692015c03d800988362eac5db8b37178200245b7407b8e5201ec6118c7118be0c4c2bf85b50f2e452a03dc07b19da38dc79f8f4502c2147c2bd8555295e5e9a03dc5f700ee01ec7b08e3d19fa161422d811080f743c4ab9405797aa392c7c48c811eae0c4c5ad4051a7ae1d2407980c90ec621cc3a3803f00a231cc63081cd1bb23082028c87307de17e40288cf91ec630247a040518e52014471c8cef1e8e0c4c22d857b2d5e51da028c58500ee452c3cb9131093e0c4c0888cb4807f106c5b88bb916722f0c5d6800988b612da000c8a900024da403d818700ae002402793d70e9203cc0284009801200fc03d4057801222a41b488a900f6061c000936927ae1d2402b407b811a036c43980db00f600244548ff881b701ec00488a917aa00244549196811b22a4004807b00fb54445cd407b9152013c0048bd280af03cc950914e80a321b48a7403f91520da40d4968b1a5601ec5d74009807e002497e800126d222a4812968b00a2453c07d90dd242e00f431a81c300ae01f406d87630f260324695874926c65474b778a172a0602349ad805d25ae19d495887b917ae0ae43fd8805093e1fe499b83ad26a9036e03e800925fa01448a79217037e00fc31a80fb21ba) (q (ReplayFast.packedGroup 6 0x523c8d3803306e2068a1b1c36301f641bc8339063194a417c01d868306e2375a1b1d03f221644141b8824f03260d561958d3a834702640d14351814611cc05a434d869a1e0c3b492fe869b4be43b5936086970d2c1a690b104a649421a6c259049a420a1a5d0c524d2093c976434998161c9cb92433d89d24bda19cd1ad04a2485219bd2f925f6139497b4335838a06be02381af036228b2198d2f707ce4c2a196c515200a014218bcfd51fb60a547f04313862e0d3444442e598b210e461f41bb87160cb2004c009009e0c4a03ec6052d161fb45af4009837601f41728331037621c40048b9a8663013c1b4431380122f4a172c2e512890c3e23e817285cb013c172430789aa014203ec7fb00f90b960048bd12b6a2e7a03ec00927d206ec43b807c859b180c028407d801201f2162d59103250ac6694805084fb12040b941bb801206ec38d8b9c821f0dd433c8845021e1c220f0cb9500ee313a08bc041022e58920ddc87b009e2f3a091c5b31cd5024e162963280e7164c0f0800900e6024c0dd81230ab228f4960950d0bb229042b54123824637c20f0c1e1042334ac02841e181f2138ca3381bb8b264f442c980c90376540c02484d52bdd06eeb958051012601cc9eb859301924efc693863d038600240f081bb16da265456f82b10352161457841e1ad164f5c19c41bb8b264efc3ec40938126164c03994190f5504860f6833a812734ac2c993bf29da164c0398a7f0f4d01ceb45859300e618f45c093d10fb2101470c81c3070901ce03980c72a9d01ce04986210b26349c0c380c900e6233c9e8973d00a24f5c09081bb2aca4e5a0ddc0c90b264f5c03988cf00a24f44b9e8d27030e4efc090849303761f6451841bb8126188431180c90b264f5c03988cf00a24f44b9e8d27030e04844ba86370bb21cf42eb81e10376244c14e8743188a190a0f0c49312ea10b41d9801104220144b9e9005122610ec0f042118e86190a0f0c0512e7a4014489844115bd0486802849103c21e82049c5930c6e176439e85d70c7a349c0c380c900e6233c9e8973d00a24f5cae5856b0ada1e443a596950126048434883df200a124410881e189320db2090c1e1038650bc13e891281272884493871707bd01ce04985930e2e4eb49ed80728127164c04981210c79024eb45859327a20324aa2809280e703240398a1685972b6c79940878b52021ca0f42c18582486c8d6838f22c90b0616091b9071a456a160c38b071245aa044c08900a107860f082bf8a2a014214ccc0b00a106e64968050831b20b4ba7847f1bbe06e2046d03f222213a488a4051831a0144042cd27030d01460428cef010a0b2c0284085831a349c14c804f011a01440428edd10e63b7a042c00905324f5c15f804f0192014404285cf10e63cfa042c05105324f5c15f80d32f9a22dc4a088b3034e114402780c90c663d047ab968b0a3e15ecac98c610e5229340a182c110460214b778f4c85830a640278f5705ca5c4c75d83d303250a6616682c1053239ea160c2cd05ca3d54678830f030e078cbea8f5885330b347ad80512d16318c1f0808d1dc20b947aa829910e63d64693804d1a6e2eba0dbc723087e0b020c6c2e5031a0142046c051011a0b940c6c2cd060d0236046818d059a06dc5748050861f0b3455b8050836f0324046805127ae013c6939541040606dc15f8009061e0b2c677430f80a20c3c4398f3f1c3a4e0a187c0511e82387c9c1408d85ca0b34028808d060f3d540278ba91ea10236183830f2a1a0b340468331009e4efc5c085750626013471d4313859a013c6e38cf1001205ec028845b06260cdca0b408daa1a0024183830f059a014419a8f5b19de4f5c0148a5d1c720234826433590e60142198d50d0012032418382cd00a23d646768f3f27ae00a410182bf196638dc70e857b06265014b91430f859a0144b458c63009e4f92183c2e5059a0c1c2408f552a1a061a183d77d02e5077622d81dc85cb014417282cd10ea3d6a172c05110ea014402788771ead0b361668051035221a47a942db8352010a166c86f00a3014430282cd17de2e4a166c051009e3c341668f0105ca0afcb458c4d05b633740b0834b015e38a402682e5059a03e402886051ed502be069953d0e625c32028cf0b05ca0afc16d8cdd060e2e4c06982cd06965a2c6268f011e12147c0b08aa90c5a21944388f0d1e0e0c3ca5887ef0fe602bcbf589a7126220dc663891300a102beb458c4d1e120b3478082db19ba2194786816105ca0afc28f83071726034c1a5862d061e52c43fa8ea707ba1f842f081a5034e189c7669155015e10b422583452b090c3e17282bf059a3c0416d8cdd2d163134411882d1962269a183d68b189a0b3478082db19ba3c240b098070a490b961838f0d1e161c3c1838b8105c90c1e02793d7176a3c22166c0c91e0e3c2c16680c905cb578478342dbad0e0b6a170c43900010b6e78484a9030e2ed2166c871009e3c22164c0c305910b2e4398ced009e412a160c70700010afe7818f47057e21cc7a242bf9e06013c7a481a910de3d0a15cc1630ccd0ade8c98ac8850747bcaf4915e84ff4be485884e725ed09f63de87b513290786187930309d6114c802413f836204fa08dc11b07660ea40f0426f8746534c11a404d831a34ac0268fb1009a1c5c13e97e90e221c6413787b52792) (ReplayFast.packedGroup 6 0x485202bc0a5103101560df93bc800f001c19d815f000d00d607c833a8067032c07a4007800e00cca3485a91252152402487230436015402b8a092cf600d202bc00700661674494405589b215a41a940538a2e0142019c0070066522c693803380660cb401ac007006a18f431b81bf0bae28ea01ac00927e6027c0648073030e2a0407740338012001c01281e1067a01442ce835f000d00962a387990e45001e0608057000e611402a8071067a014401980250b2e5cfa019c055000e6114038833d00a2015c060859703fd009602a8071000e611419e805100ae165c02a92bf082e02648588053018200249d081f300e24bdc0038033004a611497d8a810386060c056803502965d9c10e86c30c9e0df411a403580aa42c402992bf00e24bdc01a800700660094c22833d25f601fc040891b02fe04dc05d92ea815b42c497b803509564bec445888d10f2247410f8ab480e361440034055800e611402b80c10012078408c854509c2105c07d83c28067001c0608009201e021c0194025804a1f3c012800700aa01c4c2892fb253a00041cc800700ae030497b833d0cf6014415682af016207fc2c58dc480e36114003405580020e6400380570182002407d8417023200cec2281e0804b001c02b80c10012028c270973f0a56109c156984503c20e5a003c05701820024000836b17922bd46f88007061a0c8c18d829301f627748908a2109621b94012923500aa2fcc399854d1622213c93c4025814603c2003caf51792015c060800900e20094354800700660d2c03c85e900a255b41d88224800f03045e48df100e205348c480250d52015c27092f724a22bd400480010a12014403b80ad000e0a5cb4b85c30ac60e3c49040ad8d521a1ca04403381822f246f88071029a46240128af524a200cc02b84e1001216fc05688c3118a228c4918151020205d4975980f00ee014427c813482eb1aa4004941311561bec13393a1288a05d44b54151a3124bdc0008007052e5a5c2b18dcc829b028c00481c327420bb4213413580a20004928867d00664bdc6f88bc92312073405688c3118a228c49184b909765a5c080814d0a562a0409a414d8002494433e8033119a05fcc2389e0826b0ebcb1f40ad8002494433e820b3056040414b4025800237c4038839525fe1b9402b80c109c24bdc25592510cfa2bd401981ef01460cf422c947f0d3a37ec4b6896f0c9a22fc48e820b156a12e43e1852b052e0094964804523120ddc1c192eb289a2332038c057018237c4270807100a20cf457a929d00aa1b5c0518bc90012000405681c32742109c51082f1075502b6004805100ee49448c480ad06ee0e0c1c792eb119a52ac14b40ada312015492880331be20004b3688bd118651244518151301e0534b4b92eb026a1a1c3db866d25fe1a84b098223055a0b441c989a124f101c657a929d00aa1b5c00092510cfa015c0608df109c24bdc05184e300e24b24022955f231225cc05687050fb64bec1348a85052e064c080c68724a20ddc1c192eb02022332134c00124a219f40198923124a2314449982b0416020414b837702fe1a1c975810190223ce2056c0330972251c4918925118a224c565820a80e3165c02bc0c100124fcc04f807104d2070c02b8001037e2abc13f8bc915ea37c40d981011442109c8c49251069a4bfc15682ed0dca1b5c94e8b052c2615ec4659407117e4bdcc1580ad0982295c14b882f0fb909fec2283bc84d341ac08091e080e3015c27180c100124fcc04f800125f2408486c813906360a2496c8a21084e4d8417692ad1316234c4af8dfb308a4d7202bc0c100124fcc04f800100a20f2413f831b051209a481090d925b201c4510842726c20bb417886e5255a4d44427805684d30004060827f0512002418d83c927e6027c080857f1f5e2bd41e190a720d6288421390df05da0bc4372909721aa17544c2944104d20e6c85f984504ce1504196427f80120f249f9827f216202b403b80c900850f26191858925f10306060966e873342c414490a681830f242cf8051018204a41cc87148793611438a417f82fe4bb21ded85106590eae97f92f50dca1d9c96741e186460c3418f80f9065a0eac55c8e2f03c23ebc1e4854700022bd414490a7035e3cbc187968b077a339406f8f2502c20f4e9f18192835f028c0d7879a87931c8c1e1c00115ea0a24b9f90a6877b29d491f968d0a862bd21d5c31f01f20cb40f090d7019201cc2ce818715020144af993a12092539c1c8926d096a034c78d41e1864607841d583bd125a014403b8042877b03e45408a8f2d16011406f80f700ee57cc1d6d3ad00a10eae0f080fb06460c7c1968575274245248a6863509d2014449688cf0a2e3c4c78e84d12e8a147c49e8933198e3cba0f0c0fb063e03e419680c9150201cc2ce968b030e0144a7595f300ee07848a484b518a50e66a108369a0d648542749210867b42c419e92fa86c70a24338846a86ab5064513828086a3064c1948354841f0eac835415b80320d44022802f027604d40ad800906c6567c1078e19291a503c9d08369075603ec88b91072216445488c86e7081a0e621d5d06720c63294839907720ea1b9c1ccc77d021d0da6832910923ca47748f591cb291e47bc2558035108a0dd4c298903088d0d8e00493a1026a37c4a34847306c6419488491dd2396))))) (q (q (q (ReplayFast.packedGroup 6 0x7b431e9423300e540c9ed88731f063e3c7b780bf13de009a03ecce51a1a016c439804f1a15016e03e81852126061404a807d2d16037c02d85f308be5a2c06f887b01ea21a4656892d277e3e14246857501a604420c2c09500fa5a2c06f805b0be621ec07c8d0f01ea32b449693bf0e723e1c028857500ee302424e8110812b025425f807c823710fc003409580fa0254a6d8f72812b01f484e807d10f60c94b4580df00ea0fac02d85f302c2402c456889f012a3e7c22f91691f0a4eb4af18050812b01f443d968b01be016c2f98161201622b444f832501f2578c0288603275a18dc2ba88690e72154a03ed68b01be016c43d8ce51e5e05846b1807507a5016e43d805b19ca3cc4792819327a215d4b4580df1ac62aec03a807d125a4eb47898f1d2b5a2264a8a407dad16037ca7085fb00a2302478e95b729cd016e84e805b20123e4a02dc19300b65a2c06f816110f60f8403e8b3d078a22d4192890527a234b402893ad0b2e046a03ecef91ded016e2fd968b01be21ec02d807d03260f8449695b700a230240c2407d832653ac02d887b00fa025421e903d2d16037c21e94db07c25ef48b4409580b6536c43d807d275a06142bd94052706229c2fd81b1200e0004b4580df00b6536c1f0887b00fa061404a80f4830b21a47c24095aabe138c2fd85a902c203e4069916922a615ecbcd80750b8e22dc0c28941028621a4ac986152d1a4f444b080b527f24cd48a6880b012a03ba02dc87b00fa3e7c07a8193087a016c7b9862d29d607ec0ff81432d1a12cc9e893ad0aea14747c341ffad16037c43d8f111b1d07eeb45887b01f2037c45393ed2f364eb439c405b95fe06c4b45887b01f21314496852300b6001ca27407d81ea117c22d8e4908ae1bd47cf844b10f6064c21e81fb038621ec07c968b01be01f483580751b1d07ee3f681b10bf616a407c968d16d6568c1ac93d11d02458c26b9691103e0704212417182e25e4a0f9c0510b3e00220f8c59d00a107be2cb805083c30d7400041db90d60fa20e6d1dd23c20dd48f741c1874e0e920d0c9f100024bec14492da830f1bd406f83d507ba3cb20c1c3231299021e30d80870a9505fe3a7901082eb1d4c809407f8a2a01440ba817f00fe42d20bfc4e509d642ca0bac51500a24c3485b84e72611057e8d8829123cd056e2a2945882a310c4003414d8e9a5a1209fc59100a104d613880648263034ca8b8c09096e250c24d88a11f3904668d3905f01f6441208ad07711e647ba080d56508e503f6305805081e3219476d40e9aefa09ca032cdf10dda1bbc05c866501fa0194b1e80f102320b22032c0651be203f40e080c30dda1bbcb7685e50b5e2632032c0fd018619946f880e900ca1bb437780b90ca204040df80f7285e16bc09886d1022a0c02098c305022b07c424741018cc201940e281ad035604fc07e80c32a1a03a403280b92d1604043688301091e013c201800905a6076c1a891de82035a2c07e950d0012199432c86611be21c4c48980e900ca02e418293a1091e013c9bd8df7080646340658d3b08ba350a07ecdf10dda1bbc32c865101f903c601e963d0ad103a632c86650cc203a4328824b00ca32846d240e98cb219946f886ef0dda194412580652f5a50ba032c6590ca201940d8835880cb37c432c86510dda1bbc0748065289e07ec28940659be20404a4580b90cca1c8c05a80c3003603c433281011be21c8c06180b900ca58f45de8569287501960808df10e46522c074866507261bb437780b9022a01942d7942e80cb06fc9ea80c305920b64368806502622e8c8038518826306fc0028131037e4f54a1790071fea40d4a348a650d0640ba08ac1011be21c8c061948b01d2199437686ef0172045416482d90da2019409a800523aa479c7ee9223242646c48e196ed049e27a48b388bd0712287a09acba30c060d2208ac5af035a189a080cdf10dda1bbc32c86510e2203f60fd883081d337c405c80fd1be2151c37686ef0172522c08a942f02020c0c09a80e91a3904d6332835f0dda1bbc06185690c4d04063328df106be030c05a948b017204d408041158cca37c41af80c3016a1944a458009022a151c330865913820e4c37686ef017216bc2d482c9051a0f34a3482272c7a5a2c0a6811b044e0c04225832b0295053630f8ff11fca405c8088ad30d0629920a5cd4f17f2357c64789fb1ad1046e6c08d631b1a35e46aa85cf192d04566f885470aea198432c86510cca270405c86fd022a522c1af814b001202d406183ff064a36a408081351daa3cbc7988483104e18b467281a7023616bc2d280e308ea3c7208dc6651be204541af801b018602d437686ef01725bb408d8979139658f454a81a08237196432882d50db61fb4ab641159be202e407ec7110236045407e411b9be20c0c08d830481fb37c42a38a81013e03f20a5cdf101721994a45835f016a030c00d8101026a0c040a582552c7a526c5de882b09f6182c2b483b501b5052e32c865112f20b5436d87ed2ada3fc48cf8fa6826b199437686ef044e1b442b481198b5e189a080c01b018603c61818305044e0eccb4581a1065e022c0ad40cb8caa25fc6ee8abd2115030692a829524aa0a4494440bb84620ea41d9837881630db48cd844f195d02b62268463191d020664c8433191901fe98384e9261901c68f0906b04ba) (ReplayFast.packedGroup 6 0xf540d4804f010a01cc044821119b6302477740f1807e013c010815701e221bc77f4157807e013c76d812790ce3b6201fc127007e055c0b1887710e600840c5821100e6184c776403f82c600fc09388731d45055e0938163030e02140ab418799b2049c4398163824e058c66b80851b15058e0938d8b024e037c01f8ea107aa01cc77582111812062a078c875004100fe01f81631c4600fc078971d030d058e01f8163030f00840e58efa82c7058c01f8cd7024e116c06f81911dca01cc10885391dd500fe0788187004206440b1812700e60844b8e803f024e21cc66c403f81be2b444398eed007e38920c8c0c90042072c0c88efa839721d40934191819200840c3c877024d058ec2080f0824f03c476b81273082334476c82370316037c039821103963b42093ce9d024e3b5c11b8ed8824f3b5c3f180df02c63b641088085019201cc6688ecf1da2072c09382d527a23b4a078c0f11db2037c2458021010a032403981a919b62bc477782110262062a078c0f1091600840d48efc81e303c476b405b8a42016a0b4c21f0bd5009e166802681bf5a2c06f416590de00820abc8770041054e0a9819102ae0b24051803508e5037e06f8c3f05b6312c0278c4710e6312206fcc3f01be21bc62540df987e013c43b8c46811307b49e4407d89d2014a021c313000d00ae07e80890339009e0f986388043010c015807d004e06ac0f180f7139e2b5cb4394e10286177416685752fc2076403b80cd020a079c44d889d1f1e4ebc48285b727163dbc37a944f0a8e11e45b0802102661f3a054c30f08fa5df2015c02b1e26009c07b81432d16037c0f1819300fa059403b968729c23cb40ed8f250152174c3594165859a18ea04ac2cd139d00ae01380f7008a5a2c0f18ab9005601f4a2780b7086a26cc003805901f20a62043d2d7011501f616980268057009cb4380f50056009a02dc3070ad9009e03e8087065a1bd402d804f004e02547cd82c51ded009e03e8087004e0cb437a816500b6013cb45809501be061c0b48f7103aa22d44828d2d0371075619686f500fa021c22b802700b65e6c0ee80cd01a6391c56c8f8482d3016c0278087012a3e6cb4580df004e01f429581d31c8e03440ee904d116e01dc44f82cd0c6e15d4b99408780b6013c7968f2f010e3c4c0b481ed29c218ec31e83011e4a0b342ba870728c105a60b48e2f010e016c0278f2d065a1bd403e81d52d161cdc06f81d30c6e3b545c582cc83ab05a471780871e263cbc02d804f1e5a0cb437a807d2d161cdc06f81d31daa3b14b27833b116a3c744828209027d074e23f81b12cd656bc2f0974082d3021c789832d0dea016c0278f2d0fc63cbc03e816501a211b4b45873701be54c445988b5116e24cc48288f91282227c104946f073e0b3431b8575027e3c744dc959326ce0422043c32d0dea016c0278f2d0fc601f40b2821303a638bc236968b0e6e037c0ea95311daa22d441681b1120a23e4104839d03de0d14a2780b702d210b40999565010e0372109c2ff03da18f20e9c32d0dea01f419781d31daa3b1402181d5ac9e22d448282090371074e197805b08fe5a2cb75952500520cb437a805b009e064c20194d903aa17ec10981d305262334a008d6c865f016c0278f2d065a5a2c39b432d80b65a2c196804f03b50cb61968f2f00b6013c03e82031daa0cf4197968b2b4d0cf60f6863b0c7a538416682d905fe3c9478e89ef1e250cbe196805b04063b54797804f1e5a01f41978f1d03960b3419d8f1303de18da19dc8252b350cbe03e805b009e0cb479685f904063b540d397cb2a0e0344bb5807707590cb602d87f5009e01f401380951f362becb4580df02c2080c77b83d908a201dc16686370aea04fc0f78f851ee2034c28f8a4b270652c426887e881f303e4b55408f81f2023a186c0f928f1022e07c808a860b03e496440ef81f203ba135c0f904d50c0e07c8340826703e419f40f381f203ca004c1330011022604480088603543400442ff8b36002216cc595001104a60948008825704ac00442d58b420022092c125001107b60f68008816702cc00440bd817a0022169c4a90011062e6938008815f15ec05740eb8bde03aa06ec18b01b9049e25a8532817f06fc09340a98b0a02fa010c0a90041057e0af92128103020464742d18efa0d8a06dc1ad01b50adeafb90c48567265415b428985120aca030c06105450ae63e28f36855f007417f42979602001a149c7f50b7106660cc8006851b00441bf427d8c5214d2011c023016100ae015827c82b701240ad415982b20a7a13fc7b50cd105760ae8556811f138c047427389c61322138c4e30dbd0146288805084d3140402842678a06014212ac4fb00a1092e27a8050844f1b5402842238d9a014210fc4fd00a10876287805084371b4c028420b8a1201420ffc4f900a107ee2868050836f13fc02841858a160142088c60900a102fe2fb8630812b016c04a820310e61bd404a805b009e01f401380f9017e54c4bc58e452b5e3cf205fc0952d16037c02d804f00fa009c45a88b7120a227c15c80510c0624b431b8f6f0aea06dc01497331c89025602d807d2d16037c027802710e63bd40c98aa10789009e004807d00b62fbc9ed9807009e59ec0f694230bb6540c31e8051004e3e6c3228f851f2213b405f872923a5009e004967b00a2)) (q (ReplayFast.packedGroup 6 0xfc608840b0742478a007cfd50106003c00b802b0752061cb2d915d00ba583cab2939302b100ae007801723ba4784041942d045e58b48ae801323da00e4acf965b2d8a47ac4c9948f23de1b940874017a9a2020a007cfd50106005c01583a3001e503c1fd83fd07f21834aa880528057478404191dd006e00fc01584090752478a01bc04d22be47848ee8373002e020c01b8039153e2a241548993032500e600785cd30a25544029811101fa100a01bc40722be477409b91e106e60e4c1d481f5153e23c4c28976f110647941418039029d005e02681f923d24784041915d00ba005c1d183a923ba061c06f8409007e09d401e865d02e200ba00bd15f23c2469c1c4803700ba3f54b1a96430cb647b403d808906ce005c09e82bd2bba066c2014089a34e0ab47ea84070112377c210842313ba229454c408988e6472cb5394f92ca901eeb1a915f23c2469c1c4803723ba04dc015840700f60bac17b84732396068c884407b953e02244ee807b151500ae8ee91e1007e00ac20482eb23c50136041804d22ba06541fd8083009a45748d391e923c20e8c1d491dd030e037c204837105de00fc8f68a9f011205140af404da3c25d1c04b83a3075247748f18a9f0099025eb7d864f281e003cb1a83fb2aa2065c0294083afe2054c04191e923be097c83281172b3e025a041d7f12b3e020a0a9c1532bca481c12291be82a747a49fd91de822f5fc4b4781170552020a08bd7f10082054cb4791e123be472c08b82ad02ae478cb62840b23de0e040b3c2a923d625a4422942482af010402e808f022e0ab48e591e92d1e0bdc17c910923da026419991e704ce479433a82a923c247ac4c98dd482a75fc4b47829e812f020c8f491df04be419412491bb012e11cc1ca81ca812f5fc404191e923be097c8328041049246ec02e80971326020c8f491df04be419412491bb00ba5fc4020809701ff1e8c0104097a3c2583cb2182f905de061c8f181d52395020e07f819d04b609143be8c65237e017404181cb2c1e0bec17c82ef221a125c14491ce81075fc40ce825b18ca010412291bf00ba3f6407f877d0ce2055c14a808b011e03f40a9864f0cb61a6c35782bd241605b40b386e5285a08ac5148097239e020c10388d911be25c444386c110ca1c220a9c19d04b65fc46328245237e0174020808b011e03f411a816d033e0dac0a9419d82ae03fc14a97f1240e09641209073238a0174020819d046608d40ec83290116023c0b680fd033e5234914838103250766020829503960be4177921d030e475c0eac40b07760ee40598357007d072e0928158833b01043578159024a1abc0ac805d1fbe0dac045808f030a0af40b382c881ff482412d922481b3019c0c380d9007e11dc00782f903f203fc02e96350d6200f4570861d033a100c0c7819b1b7106761fc8a1883234e4cacf81598cd6056207fc47300e2457402396c52b3e264c107825d23f2489c91492250dd2043a033c18701b200fc23b82f72c6e58fc00980ff00ce3e8c9a1909b0805019e0c384772c7e019cb1b82f7025a093c03c832916a6046410580210d165bec0ce8227080904b6239830081ff11cc1b780ff04b2093cbfc91aa81ff40fc83590692ade093446d905f120e567cad5844681b3061c17b82f9055a11cc203948f00560ea4114836f025a1034900910f02ae486412c824d01321ba46e58ca5235a236446e88df11da225c48792192b3e4f7c0009213069a153c07f873501b219244d24157a402096c90a402b830e0bf40ab803f0056443c20691068057055c0c3950f08e600fca478191194a03ec12c825d049e02f400481cb23ae4694005802b239d072e206809924023f6c90a9219235a020c354934322c61a2cb7d96c511b2550ca058fd2832300fcb1b81912f2248520c8c03f04b609440c891cf081a48020c8d6372a1e11cc01f8191081a3f6c90c93930666484a0c8d1a50016476cacf93930ee205663d2802082af061c239803f291e47340ab81592215061e2098163884a00fa0accfd702b2419c02e96372c8647e48fe833304b647dc9c991f082b33f5c07d825904ba093c8f891f9235200ae35493430d165bec2f4802a825b442c8ee82eb08e604b41d4963520ce03ec180402b8806550c015412d85d64734885847305f247f46e5941b11c20ab48ee91f323e20dbc250812d23f234ec8f991dd094247348858259049a419c8d493df2b3e47dc8fd80ff0eee0a220abd1f300c628147a782f723fa1aa411782b523f20ea48f884a104b634ca078c0f105da1254bf940f183f203c402e8127807a05645ac80a3005e277406d808b060103c688591dd20ce03ec0ac8b5913ba0c0206fd21d235e09448f14089953e109416b89dd0a8e0392026c409007f00fc0268088804f07b4013404d807e037c0268075024e03c2026c0f1009a00fc093c04f02ca3562026c0f1064a00fc0279687277e15d40b28163009a008443a8efe81e300fc9df803f009e3b6c0788073024e0082078c575007e013c06f8d4f00ea3b4407881f10042483c1948d972d0e3342078ced1007e18140ab80f11d3a1fb406f830d010a260c66841578192055c0104165835205920b1ce2701be336c05889d481e303c4042803f009e058c66883931472058c078803f01be0324039808904223b3c76880d3096d058e078803f01be) (q (ReplayFast.packedGroup 6 0x3fe078812920d103f685780f10f26008407e8781219d03c685790cb01e2432c85790c50f1a433c42084a527a20324b6b90c90a5e3c5a07ec71f055103c63c5802081bf411c8528dcb21a103669cb804a817b30a42198c328167080c01f409780e60082048cddf007d023e01980c7042201cc0798461079e01dc0b58089807a03e400e830481071f7c165407b80f610fc2208e6880f73c8421d8e8680e3101c0214069807e098c21b8c5880cf18ac07f40658bba179c028404d894a0a12025c40b007d010633e88452c6206ea01bc775004100c621784371acd00963c185850afe008400f831f289e01cc6bb401f8192357200bc2cd0c71003e37382d08013003c00b847305560024acf80308013003c00b80091be25fec0204009808200dc010800f2b3e012c19481250012007c13888150c7d007e01b802100960ca40208125009a003a004c01f001200948df404bab3e007c020800f006e3f548ef822123ce012c026c21d0c7d012e01b8021002e11cc2c483008083419401b80210652005c096403988f600fa01bc63d002e11cc00787990555005e004800f002e23245758031806208f412191a680630024b8591ba802f00240078017003e18ec10e8031237e20540cd827104d6062a018c00f0c76087400b8025102a066c135800f031609c2012c01f281a46aa00fc009003e46ec12691a2803f090411d91a6802f23240074009801e386400786a903f2005c7ea91a70012477c12990652c6e0174b12801f08e637c40328685007a12b43f88025006202cc047821d02d100c6017835706b6523c01f4025807a05b40bb808b0165007e00b800f234e00248ef825320ca4f7c8f386a92c4a00941b291ed054600dc13d80208013005c7ea91e1001e1aa42f48039174e0094a3e91e303be007c0188ddf2ca258941199065001201a4105982d00f20b5200fc3a32b7608d4118826d003e1eec8e894df10c500e600b8fd5001e1aa46f886850072266c1d19775268600243cc86d88073003c00b8fd5030e0ea41124017801e005c01c8041001258dc02583a30752061a025c00f0d52005c6f8868503f200e402080092c4a0194256803d00ba58dc239804b00ce22ac1ad8387005e0d44059404ba39e09348d24041801e005c6f8868508e61aa40fc8f4f2eea36f40c38065074622ac256838706b60d4405e86d08073003c00b8df10d0a1aa43cc8021076e0ca40f94037804a0bbc151800f27be1e9a015c0c9004100265a98008804b003c4ee86f1306e1e6431e4017801e2e9c01c801713ba1c7c0808025005658da00bc039002e003c5d386a90602377cb1280368073005c0258b5913ba0d4418040378232093c1269068802f003c5d386a928fa560c00b8037074656ec11a8231003e53eca6f802505460c046ef8119064a1eec127886320da304c93b4025801e277418d8025001100de00b800f28fa2e9c35481f9006e509c29b86870d0a27741808ddf02320c941888e33049e304a01bc017001e51f45d38b5913ba0c0408c93a1049e00c4836402b9bbe06c4475868513b9005e051800f174e1aa40fc963700ba266cb128365007a15a401780db024e1014048821b11d5003e041800f002e457401b977f03f201740158df113ba00f4051802f0b5e0102015c00f002e00dcbbf915d010600ac239803904a23f44020c03d00ba07e418082c90ad2022c0ca969b0336063c1d193f08073005c239915d001e00dcbbf805d03f20ce40418fdf23ae4e4c9108039030e037c20582c9007e04ec6d2403987522a241e39635244e0bdc34d86e90eee44546e5854f11be243cbf78734806f091411c91b2805700ac1514031807e1024078402b802e4574007833901060c6418d831d052229b41ca9565024a00848d891051fa246dc175854f0056266c0308a9880571d6cb9d87ff1e41005eacf802b002e020c018803713262a2414f8186806f00c40158017001e020c01b829f030e2a241e380d90016064201bc031002e003c0388047053e5b14107825d244a48a48fc804123ad00c6ba3833508e500ae0078017006e00c454180390056013491291f9108a0dd40c983271ce1013612291bd238e0dd43be819280831034373810e806f38d40184017801e020c01b80311506010401c9463002d00e68e48245245100de1d180372fb9005e041940f001e011c10a864f002e00dc018c03104ba529a01bc6530c9e09ba018d1c5048641ca00bc7c1001e020c00b899b09b600ac1c68351032604946d887830f124892015d1c1048a485200bc13b032a1b1cb408404801f020c8f091e91faa003c7e791bb047e469c541804123de19cc01582ad006e5a3ca07803128c6194c8f58845053e472c00b86e7080e099446f88db110e241c3868709088e2cb435e838d04aa06148af81c1194100de04191e9001e3f3c8dd802b055a08fc8d38a8323de073401b80390d2229a41504039a3ba003c7e791e9237608fc8d38a8323de47848f5884500725d1cc28915f06f6479201cc083001e3f3c8f491bb047e469c54191ef00560ab40e6829f006f478423991cb291e059a015c23f234e0104a31823f234e596c8e58473150647bc33991e123d61b9c422802b23ba0734a4787b1021e111c35d87cc8057596c54191ef23c247ac42291cb002e121c1d088e923c65bac1618e4f196a117c7194017a3c2) (ReplayFast.packedGroup 6 0x1bb40f4807310bd02c60588491054e4c12016c041036e273c0f8802103e604fc134802d017b06d407980bd018e36cc8ac40c788ca21c44338cb3009e035205ec0f30ece1de4420846522ad02ee0e08dd10bd6202c201402d808209a40f781f1027e00b40db863b03e6503c3ae951d105a0c0c0be402d804216a405d802d02b502ee0f4806920761de481c40738d1e0274039943c815751a40df9006813f06c4ba0409d8d1e0d3a04dc53b20f6183c9254099a0263f9412b8fa6806300c469d84331a8501ce31281b10356107a00fc073007e020400f81a90866365200fc01f1ad23db46af4093a30a300c4348bf880d33a6443a872c80c70124a278272809b1eb414640418a8a012426582730d2617eca3285c0804b00fc03480bc801b00349684011a1861034855400f9bee4bba006c261084a00fc206840b263d000e012800f054a00940078003054e433a001c011214a003c012804d018e1d8c862800d21a642041c58681108a1b9c9ca804112ee25ec3f3800328364ffcc1994b50816431c031909504f20b1c3ca90d080c70de41d980bb0cb608b2008c02500210136012800f009a0a6c852404d80420134867806321a21da48658765219a003486990c5108a42041c58025001e0c2c0878fa91f5a458c86486ff117a230c07f941b120e14c42968dcb088e041c208840f113e2562031c00f021e018c86382e70605018e00690d3218a013486790810716003c0878303001a434c8628845004a003c16e82e9214a411c20594252c15013601282a7001d00960078035021d0036007810f006a0032009c0c70041003600690a500230a6c007400d804a433c86286e7051e0134840867d00221a4c00688d911be4ffc443896520aa16eca4c815b0a56432c3bf870a801b003401290cf218a0a3c13080631186004c06680990126037cc1981012129018e0318025219e0134840867d218a0a3c4b2820d20aa000ca2584073065004e82390c5001e026c2058013218d026e4838063004a433c862828f001e0c2c0878fa91f5a60cc04d809d088e20e4423810312b1018e0088693009a420486283892f7616ec82a400d804a433c026908104c24314147800f021e42f415b840d001a00fcc198425019e411c009c0a720d10046012804d2102433c862828f001e0c2c0878fa91f5a4324008852f0a6214b400990bd056e103437f88bd1186506c483800d3066111c04d80cf1072255cb934013804a433c86480110a5e432c00990cd004a433c02690810cfa431414786e704c2003c08787791082008438480c70f2e01cc4bb8085283603cc06f401383fa009486790c9002214bc865800f0f3e00844e3827f01fa0b9c0094011a192009402690cf218a0a3c031944f0021018e840803b0cfa431414786e7001e0c2c0878fad217a0adc20689910dfe2f1c45e88c3118a1624a0d890712460034c198447097a026c067809d1072255444d810680231edc8648025219e0134840867d218a0a3c37380110d0e1f742d88a351082247a008d0c9004a013484090cf001e0c2c08790c5024615d4031876300220e24420821903e23a3478b4063a19a4204862828f001e043c01083030eca434417182e9212a09e49a59046809b009486790c5051e0a940074025801e1a34b6f868d001e0094852829d0802031cab24025a102003c862828b054d004e13090c501b2431a007c10f218a42bc00780f121a2004c8658025219e1dac01081f1094a210401bc0730231009600990cb001e03c486890af0f3200da009c00f01e24344857810f218a15d4583877720d2027c01080250d0a12940648073003201340319095057602ac0eb80f301de0bc400990a5060a52f2055d0d1021e431c073884f1e3215ec7914063813e043c0318ad701dd013608790af20d2003c07890d10eee008401281c30636567c388838502ba04446d54025801e03c486890af0eee617c010400fa15e043c02690cb160e003c18d80cb13b60aa45028158801f013409190af021e432c8348b07219a1e248628fab022e433c0ac8295004a003c6f8944f0386249c0558ebd02b9003e86282950092027c14f8697214a003c84a86af00c64adc0748101007d048e86590cd2192139415f4117a15e433402690cb0f12008483490c5022e420414b87190e221c5c06181c320aa0e140ae83890c5e1a6c51284e50996432208bc11705510136091959f0099048e85790c5094a42bc86790cd0efa00840f890af219a433c3be802100e6043c862884102333c84b45808518b23024674404da19a42bc08790c521020a5c0658677009a433c3be8021094a21040f880732d160214224838903c901368408677052e42bc15190a5009a1e1c010404da18a1d8c3c7804d21a1044635488aa821f0c0408790a5218a04448578297052a571486741118222043c852818b0256500401090cb21a21da486786f1306d0446866810f214a045ca00811121a1045e86290af052e0a540238a37219d04460c5812b00421dbc865410fa18a0984180894f050e0a2c8579081031604ac53f877b0042432c866876f21a1040686284070816103486390bd05f22b0207fd0c50516231c44382a7219e211454940fd81e21e54181812a81e341a40788793004203f407f916321924204857832b00ae1a8c8628fab285e070c00c90550b8609fc1c4812321a5)))) (q (q (ReplayFast.packedGroup 6 0x4ec3f780fc801f513c10980350056055c0078213064600bc01d858903061de4987403b801e00bc01d805130a204e2028c213001e055c017815900a2288402d81e10b0201ea028c00f02ae00bc109832300a100ee0078157005e084c191803b00a306843c2814c807700bc00782130646055c03f815903c2288402d807b0b025a3c09c402f84260c8c0ab800f0a9201fc017805f00a2003c109832302ae152403f802f00ba01640af9565055a04bc07f858903060cdc9899257260e44dc4f2929f071600ecaf894ef230d00be00782130646055c2a4807f007a057c0518121005e16bc03280f900c2036a032c54902ae003c03285af02be032403e80610282070c14c415f801e055cacf859882bb0fac03a800282af06e4015800f277e055a04fc07b000d0146166805081331d8c6424025880e009201fc763013100b6016803e8043027c01f401f8042101c00f4037806e00820adc763061900ce3b1803282671d8c09941578ec609c20a9c2110041053e16a80208297101c1aa4147835200820a2c407035d02a6054803e827b1d8c68d413b807e063401041378fd6008209ac407059d04be3b187d0825b0e14010412986b200fa042c0850041049e3b187228247369401f4023880e008a090c76308d1047e3b196fc823b56bc01f41198cc600fa08bc40706c1044eba0803e82231d8c803410f9d5e00fa083c76315d9040e203841e82031d8ca1e40ff8ec62a4207ecd6d007d03d63b194f081e3101cb7a40e9ae3a0082073c0212a8200fa06fc7632d9903763b196d481b31d8cb684029805200fa06ac7632ce1033ea59803e8193101c5ac40c5905a00fa060c79f004102de3ce802081631e3c01040ad8e920082055c7630ead02763b187588137101c41940938f320082040c42b007d01f60d8803e80d711fc01f400f801e513a034c06910ea21dc6c840699ace21c46b2405580ee01e40494043a25639bc21b8f32801f01a4021968b03de031405b80810a8e0dac10980f900b2003c0f189b2801f01a4040800f2d16084c06281ef01f20abc2a380b70b1a0324010809b00d6123c0d98a2b00fa4b5c3fb806700aa18ea04dc3232d160dac053809b01f202740d982af1456216403340a7891205ca04ed68b01f206cc515807d25ae18d44c98a010f9d01f62c78a010ebd01ae30280f480d301a40f782132d1609aa034c1b10a7a151c2a280810426001c034812f15ea2f240608fc91d7a20b441781ef09d211640648021064627740e1804d1bce464c408898e80d3031404085470a7a1514007809d308a01ac13b82170c9e01a4064858d0eae019a034c1b1105a00b49ea85df02fe01a403e817480d7151c2a2808103320684035833109d207ba04ed8450a8a020410980c903de008419195508137001c01f8151087233a417287af1e41026609093c90065020601a821280371c0c170400f8426003c0648132801f006c09780a3001d006e0e3801a80d31d54569401b8a8e006c003858f00d601a4064843f02a2008401f81b101020a3c7e4882d0b1a1d7474c92ca810301ac06480210b1e3f24416858d0eba3a6498c406b84260c8c015406980360664109968b03de01dc5f1402d905a50ba00dc0b72d1e003e06e812e801b4b5c07c400b80d200b4b45804103e200840f9813f04d2092c13381b7281e002c006800f003600c416f82d700d501ce1849559057101ae0da806b00e61de487e8257252501ce9bf937521f6210424c807518b101ae3b68767262243e49738499109e102c03a803f0052316a018d08f0eda1d9c95c83428037003c17182e705ba09e453382010136102c01f8029084a101405d88170d5606c49de400f804218ac6f8850512f100360058069005a5a2c02081f1004204fc0f78269049606dca0789cf0c76003409a836b0c5637c49c281bf1bbe0bcc955803f1b72006c12380ad0062013c201800e8063556c9de400d808206dc4e78069005a5a2c0f8802103e604fc0f782690616003416f82e300d606d401f8081009e04743f282471bee02b432f400d808207c4010806904d200340da8073006200fa040c03f0102069c0a3814b022610cc6c14073805a01040f8802103de01ae0e9804b8096359c4338d688097059443a8d94801b00b41858041036e273c0f9813f0aea1ca417382dd001a283cc098a46801b010412581b70c7607bc09f800b2a3a07c40df92ab1b72070c4e7802d2d16006c123804b009e00a441484031bee00fc1b08fa1015a0032025d2ab1b721bcc9de864f11ee012c4fe96e8809704f421296e88017002c02081b70c7616bc2f18069005a07c4010813f04d2092c133940f139e012c1b5862b1be20b2417a850500d5012e30e85a90bc2178c034802d008207c401082690496099c0db804b009202d40ad829b0cae0efc053811f082a4e5c9cf8146809718742f0860105be0b5c1718415272e051a005c0690c3a010401681f1004207cc1348267281e0ca404c807305be0b5c1718415272e002c02581b480e701040db940f04ce07cc0f8802104d20ca404c89cf0b5217840f78049016a056cb6c8657102e0efc07a811f03d101a602081ef03e206dca3480ab29c100b602081ef005a0274016868f008204fc0f981b7139e03cc0f8802103de09a438e80c70dda1bc406780691f8a455c0398787272e02c2067c68f0e3a) (q (ReplayFast.packedGroup 6 0x54a011c695281e53fa00ec02303da011c07b968b02a6007404581ed015a049c00a804702a6028c0a6858f014a5a2c0cc8025005a010e003807500950096093801b02a233a462c8041023601dc09f8f20804703dc31d81c503d6175c03e81ad0046049c0a287ce804718ec16694e1279218f4023968b06020aa4135815703ee010c012802301c64e82021c0c70fb2010c01587c720ed031e858808d0001008e0ab802300ee009400093a1029e1594055810325e9009603b802481330424066816e800f0264003406980d2001a01fc03f000d006e00d8006806300c4003404b8096001a05ec0bd000d00860638006801f003c0104157800e003c0ad4153801e0c12019c033000d04ce0998006829f003c8ff8006829306d4003413d801e04f40034147948a001a072c00f01c905060078da282770d0c0034139868e001a09bc8f5000d04c69f78006824f003c0938006823f047c003412f8292001a096c87d000d048e9db8006824313c4003411b8c22001a08ac1d1000d044e26780068223003ca8e410f801e044a083c00f2516001a082c00f27090406003800f248103fe0079203000d03f6003800f022103e6007810e81eb3a6400340ef9b86001a076c107000d03a6007861881cf001c007810080df01bc00340df8b96001a06ec00f01ea001a06dd539000d036600780df000d035600780dd000d034600780d9000d032e460800681933a9400340c1800e003c06a40b789e6001a058c329000d02b6191800681570cac00340a18642001a04fc787000d02763ba8006812f1cac00340938e0a001a047c767000d02363c0800681131de400340858e06001a040c701000d01fe00794b9000d01ee0078f1880f3003c78a40658af2001a031c583000d01862c3800680bf02ac003405d813a001a02dc6b9000d0166433800680ab21c4003405190ea001a020c00f1e2d00ee18a8006806f003c7bc402f8916001a015c877000d007e0078f74802b001c2c485750561004e00786610f7a368a004c61d0c3e0202003c085012e002400a8013000e33fa009c00f002a002404b8f62800f005400381c302a6004cb4680092d16021404b803b0b0a31cc7bf8f2100ee12d40a38f8d009e3e241f783d909de039c05988b508ca387cbcd4015800e070c0a980132d1a0024b45803b0afe00ac0698015003e545c03b89431142042413e8c78802b003c015800902a600ec10c80151e2d00ae007800902a65a2c042802b19f200eca60807717d500ae00381c302a6004cb468009010a341a009c00f009209cc26586932e59002600780070386054c04280970076002403b85f7002600ac6708cdf298218b46719721290d00ae007801302a600ec0048077010a025c01583911e1e55fc2bf80ed09a6226430b90448057054c01d800900ee5a2c04b801f0056014404f402b8076054c0048077003e16140b08013012e00dc0158e2b01a2041444c93ed005e5ae40598eaa8057025c0278f1f005603a47558f67127100de0a9803b0026002403b80070386025c79188651e3e4efc020968d07a63c6a009c00f02a600ec0048077000e070c0428097028e21cc0098037002a01547b2401580ee005202ac03b012e04c47c593bf00825a347c08b5d032500de007809719f6340468994c1277e3424020968c8027003c01d968b02a6015443980090bee01dc00381c3010a025c027801319ee33f431694c1290e5c846824013801e013c01d8077012e004c7b080158afe03b426980150c2e5b92009c04f007601dc04b8585026200dc45a88b7120a227c00940378076077459e802b1c79005603b893f1286241445080138412129c0864009800e070c0a9968b010a025c01d8015028e002401b801300ab014408d4037801e31b45f68c75003f545ca2a9514802b003c6278be118a218b4a8b893d12665cd425984b52d1a314a004c03b0012054a009c00f10e6054cb458085012e00ec0278c7117d231a4a8b85cf01a6250c01580b3117630ec70e981e801301e4b45800917f2013c4398c0080135a2c02a400782a65a2c01d863d29c2001c03180130012030413583688013004c00380c3016a054ca70806327925a2c04280970076064c3ec8015293a3f8c1608009055236b46c3401581f203bc9d040138026054ca70800700c64f2431e968b010a025c01d826b006e024c15480b10546005402c805b0286007c06581e5094a554200fc0150c7a00dc05880070126054cb45801329c2018c3f2801e80b70acc0968a950805016600380370c7a02c4049815300265384031863b0bb64f24b6187b510b6007a00ac007012e00dc31e809302a65a2c01d826b0026538403193c9010a03cc00a883d0fb2045201bc01302a6021404b803b27925a2c0048c2f001209ac42095ab23d601dc2528bf8803f054cb45803b04d6021404b80092aa2007c252812302860792009c15329c2001c031863d010a025c01d80c1016e004cb45826b002a210490f95aa802b03cc232808c800f003c31d85d7279218f40a9968b010a00ec09b8051000e00dc05b801300b200540238427011d0166007968b29c20c14050891880a3003c044403782a653849e4863d0aea18ec2f68051006e11040c94037801e025c01d80371e2e3ca47998f21100255c2028c03b063e478421d8192807707b40a7863c805f11b4c0f402b815a) (ReplayFast.packedGroup 6 0xce0078e3e8063003c727402d801e3442015c00f19fd00960078cb48047003c68a401b808a070c4d94017801e000c0158f94802300ac001400f80a2000a004c01701ed000e00f8011001e000c9df93c9009e181479b808100463cac00d8e73001610dc00480008047000c007804f1e6e4f240f6968b18b64efc0118f23027e01dcb438ceb02c20f02011c01f001e013c001968b18b65a1c6758011279207b419d8f36802f007c0a181c3026e005a008c01b00224f24007401b801e000c0278e73005a3cda008c00f0006006cb4580b31ce63cdc62d811919d605849df800b00461c840088f2a8047000c0598e7307ca012a00dd68b001e013c00f807d001e000c7398f3718b60f4475a860503da0094aa6808100c23cac07e9349001600460e19678801f006c0078011075a016c011802f023a02ccb45805502623acc0188e3303da11b403b80de8047003c1d680232d16004400d805501063acc61e813100622d8c0f64031803e006c008800f00aa04c461e80830c7a538416c8f29096a02da011d68b00360044007802f00aa04c41d697cb004638ca00dc01b00063cd4008800f01665f2cb4583ad1c62315c011c0470025006e00f800f075a018cb458c5700223ac40018f35002601dc0968e31023a3ccc46a8e6e802707b40204011802217ec4e780328023007c00783ad0026339c79380f7028600447994013875a0154009802300ee006c7944023ad16316200dc01f0196050c07b8ce880270b4c6744011810204da007c03d003e004c018801b002200bcb458055026218ec0b081ed001e3ca42d38629004606940d38053021d008e00f851f00ca072492f87292e31003e00f86370c7607b408d800b02c216a42df800f0286008c4d793991939004e0088037005e5a2c6738f331e3e315c01f805703da004c31c8f27024a16a400780710601015e00f833b001e014e2f080ce807f007cb458c571e3e3ccc01b8ce7002200bc2eb85fb001e3c9c19d8012802300dcb4580110bf60b340188ce71e663c7c62b8f270242004a018c0370062007c00d82cd0bf65a2c02a81311e520584276808f01d5006e02a8f208023007c00d8011019a112c01b802f2d1604c401e863b02c207b40e780f3116a121403588f9007e5ce419d85d11d662214011401b805e5a2c2f0861d026218ec31b81ed0aea00f400d803f9e42015478f403d806e00ce673803180aa33a200dc01f0a3e0584b5e4013803e006c0138143028d0046017863b03da00fc00880c500d6041405f8037023e02f2008c037005e18ec01f81c3037e07b4b45863702ae00440098033006209a4343968d0fae23ec3da8140806718dc0ab803d04ce5a3447d814110aa021a009c0370c7607b402b80110c6e055cb458131005e00fc0e181bf2e5a014c019825503f6004c0334033ae5a18dc01880e90065015e00f8061011a0204083808f30263c8201fc857022100ce31b8157006207fc009931b013a43f407d9158802700cc15282b3076a004c08b403180ce02f401982a505be00c40344011ad1604c431d81c3037e07b401b802f01b250ec03f868f01a2567c00880fd017e0374159885700a600fc0108485022d014e00f8ce31e520cec78d403f8d7e027404f9156806f078c169863d02ae0252001c00310965a2c0034003806e01649df8003027e00fa001c00302f6015c13581ec807f007c001806d00ae07b403081e319d2359c79080b1012e365a001c84b000600ba004d679037a03f2001c05703da014c03b80590006049c08080ad007e42e2001c6050c6e002c01197af003e01dc89980031e52002491f4053803e01740b0805703da01840f1884b059a01640178637027e3c8428f8097025e034c057811b0392250c08a8e330016069445d8053039e088c10d812900e5014e0298ded001a4f2a02ec05703c6016467440579096010e9e4802e80830b6431e4017827e005a01bc84b005d007e00f80430081007e0b2802b008600dc027801e809307b41808127014218f416c812b062e1f3c07c91e280870144021401b83da0c040e28127003601f2021c04300b201ea023c1a708ce01ba021c04f027900b6093808508820002012c00d00aa0144b458025004600b40218001008e00bc201807918ae02cc3fa862d104a0304347923f0f9621247934047ad16014402c800d07964efcb43804f001648fc67580072e9a3caa021c05100b2015404080ff009e01ea016c05100460094b458059108620f421b802d005e02cc201402dad1600341e593bf2d0e013c005923f19d6001c1028f2a8047008c3e9402580a201540938085000211042388023809e0a32008c68d01aa16a4073400dafca00269e481c3009e01349e481ed277e5a2c40888130796008cb70803f054e0a6c005968d02f20034008951900be01741738561001202ec0b1401186165a2c003857502920044086889d120a06041c4813b252602249484011ad16010a006d3bf004600fc00581792d1a030c14d82a72dc2013c026968b000e4f240f6880b1022204c0a580f1020a50bc09f80570ab601dc0068149017604e400840239022204c9e481bf004603f406c97b080474f240df804f009a5a2c00381ed277e019c02b80231be202e405180252d1a53fca8c865301da017c09f8077005a024409a809b050250ba016cdf101ca2bd2012c00b0092))) (q (ReplayFast.packedGroup 4 0x2242e3803f0311006e008800500da009c032801d075a013c014812300ad003e002806d004e019400a968b003a0eb402880410066006c01080251b2e505c091872900fe00e4007401b81ee02d4a96801a800b001401382cd075a004401b89cf0042001c011800d011622dc4a0807100aa013c02b400d806e03bc0278030800b001c002804b009e01a2003d68b0022001c0278046800b009c04a8065002a00740468075001a0014005923f021a226444e93ed120a009c00e80370046058403d8085005217cc029402d804e019400e83ad114e22b49f6889f00f6044c0148054804700dc008802d009e008a007c079001d00761d68027006a049c02d800100c601848f590150386017c00e927901f237c2001c049000502360ae8002801f003c8fa8002803f5c5c00f408b83ba000a044c7d50005021e25b801e810b402c00140838bea007a040d5e3003d01fe00780f480fb000c5ae801e80f72cf400140798006003c70f40738b6e007a038c0c9003d01be25a801e80d7003c5034067801e2c0a032c0ab0005018e218800280c30284001405f8932000a02ec4a30005016e049801e80b3018c00f4057801e3e2202ac00f1f19014e0078f9880a3003c52f4047801e3202020c00f184900fe1f08002807b116c001403b8076000a01bc1650005) (q (ReplayFast.packedGroup 3 0x1f4026400ba77e002c9e481c32d19002600781e3001e03dc02282d303560ab4002863d02ae00242fd815501fa006407080a3016a04cc3e7400980124f2400b4009801e0b4c002863d02ae03dc02281432d1606ac01d8059001201bc039805b0106252c05a806b113e0262007d68b000a003c0098023002200f400a804f00ae011c06b8086802b07b4021400f800a01640038077001e036c011400f91324fb40458022800b0eb4013801500ca0014036801b001e02540108007021622649f693b5011601c4015401b812a008c00383ad0036007401b8054803b001c0b08027000a01b40328037022600b444c93b5003e) (ReplayFast.packedGroup 2 0x70016049c02d800100c601840048005001a017c02e80a90046000c10493d90101002eb458009000a0c040328011001a001c03b800b005e019c0538029004601ec09188b500ae2414be58e550411002e0028301000e00dc027800b00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35548 : (runProg 6 (evenMask 217) (s35548,get4 s35548 0) p35548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h90 h94 h96 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3065 64),Z6422,(R u1 Z3 1)⟩,⟨Z894,Z4106,(R (R Z7353 u16 16) u94 94),Z894⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z4949 u84 84),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R u107 Z2272 107),Z5507,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z165,Z3325,Z6783,Z165⟩,⟨Z1094,(R Z4474 u96 96),(R Z7458 u94 94),Z1094⟩,⟨Z1614,(R Z5054 u126 126),Z1614,Z1614⟩,⟨(R u49 Z2531 49),(R Z5631 u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3591,Z7041,Z372⟩,⟨Z1196,Z4720,(R Z7658 u94 94),Z1196⟩,⟨Z1875,Z5297,Z1875,Z1875⟩,⟨Z2748,(R Z5753 u96 96),Z2748,Z2748⟩⟩,⟨⟨(R Z586 u16 16),Z3818,(R Z7218 u94 94),(R Z586 u16 16)⟩,⟨Z1320,Z4843,Z1320,Z1320⟩,⟨Z2059,(R Z5399 u84 84),Z2059,Z2059⟩,⟨(R u64 Z2855 64),Z5842,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3104 u128 128),(R Z6578 u94 94),(R u65 Z26 65)⟩,⟨Z959,Z4220,(R Z7383 u16 16),Z959⟩,⟨Z1509,Z4975,Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z5532 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3399,Z6803,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1128,(R Z4548 u126 126),Z7507,Z1128⟩,⟨Z1636,(R Z5212 u96 96),Z1636,Z1636⟩,⟨(R u49 Z2588 49),Z5660,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3637,(R Z7073 u94 94),(R u70 Z390 70)⟩,⟨Z1216,Z4744,Z7695,Z1216⟩,⟨(R u109 Z1918 109),(R Z5319 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2783,(R (R Z5772 u96 96) u126 126),Z2783,Z2783⟩⟩,⟨⟨Z615,Z3875,Z7276,Z615⟩,⟨Z1387,(R Z4867 u96 96),Z1387,Z1387⟩,⟨(R u112 Z2095 112),Z5423,(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨(R Z2887 u128 128),(R Z5872 u126 126),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3173 64),Z6733,(R u65 Z64 65)⟩,⟨Z994,(R (R Z4262 u84 84) u90 90),Z7411,Z994⟩,⟨Z1537,Z5003,Z1537,Z1537⟩,⟨(R u49 Z2490 49),Z5571,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3491,Z6833,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1158,(R (R Z4584 u96 96) u126 126),Z7570,Z1158⟩,⟨Z1769,(R Z5244 u90 90),Z1769,Z1769⟩,⟨Z2649,Z5689,Z2649,Z2649⟩⟩,⟨⟨Z455,Z3684,(R Z7128 u94 94),Z455⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z4788 u84 84),Z7745,(R (R Z1252 u84 84) u96 96)⟩,⟨(R u70 Z1976 70),(R (R Z5349 u84 84) u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2818,(R Z5794 u126 126),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4012 u96 96),(R (R Z7311 u16 16) u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1408,Z4886,Z1408,Z1408⟩,⟨(R Z2204 u110 110),Z5456,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2946,(R Z6134 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3262 u111 111) u128 128),(R Z6765 u16 16),(R u65 Z125 65)⟩,⟨Z1042,(R Z4416 u126 126),(R Z7435 u94 94),Z1042⟩,⟨Z1583,(R Z5027 u126 126),Z1583,Z1583⟩,⟨(R u113 Z2515 113),(R Z5605 u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z341,Z3545,(R Z6854 u94 94),Z341⟩,⟨Z1180,Z4648,Z7608,Z1180⟩,⟨Z1833,(R Z5270 u96 96),Z1833,Z1833⟩,⟨(R Z2680 u84 84),Z5724,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3756,(R Z7177 u16 16),(R u43 Z519 43)⟩,⟨(R Z1302 u90 90),(R Z4811 u126 126),(R Z7784 u94 94),(R Z1302 u90 90)⟩,⟨Z2028,(R (R Z5376 u84 84) u96 96),Z2028,Z2028⟩,⟨Z2839,Z5820,Z2839,Z2839⟩⟩,⟨⟨(R Z776 u111 111),(R Z4044 u126 126),(R (R Z7334 u16 16) u94 94),(R Z776 u111 111)⟩,⟨Z1425,(R Z4927 u96 96),Z1425,Z1425⟩,⟨(R u107 Z2233 107),Z5480,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R Z6278 u16 16),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3080,Z6438,(R u1 Z8 1)⟩,⟨Z906,(R Z4116 u126 126),(R Z7358 u16 16),Z906⟩,⟨Z1467,Z4955,Z1467,Z1467⟩,⟨(R u107 Z2276 107),(R Z5513 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z185,Z3339,Z6787,Z185⟩,⟨Z1099,Z4500,Z7470,Z1099⟩,⟨Z1618,(R Z5194 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2551 113),(R Z5637 u90 90),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3606,(R Z7056 u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1200,Z4728,Z7668,Z1200⟩,⟨Z1880,Z5302,Z1880,Z1880⟩,⟨Z2756,(R Z5758 u96 96),Z2756,Z2756⟩⟩,⟨⟨(R Z590 u16 16),Z3825,(R Z7229 u94 94),(R Z590 u16 16)⟩,⟨Z1324,Z4852,Z1324,Z1324⟩,⟨Z2068,(R Z5407 u84 84),Z2068,Z2068⟩,⟨Z2859,(R Z5850 u126 126),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3143 109),Z6610,(R u65 Z30 65)⟩,⟨Z980,Z4230,(R Z7390 u16 16),Z980⟩,⟨(R Z1515 u94 94),(R (R Z4981 u90 90) u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2334 45),(R Z5542 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3433,Z6812,(R u65 Z232 65)⟩,⟨(R u70 Z1140 70),(R Z4554 u96 96),Z7527,(R u70 Z1140 70)⟩,⟨(R Z1646 u16 16),(R Z5220 u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2605 113),(R Z5664 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3653,Z7087,(R u70 Z394 70)⟩,⟨Z1220,(R Z4749 u126 126),(R Z7703 u94 94),Z1220⟩,⟨Z1939,(R Z5324 u84 84),Z1939,Z1939⟩,⟨Z2787,(R (R Z5777 u96 96) u126 126),Z2787,Z2787⟩⟩,⟨⟨(R u45 Z638 45),Z3975,(R Z7296 u16 16),(R u45 Z638 45)⟩,⟨Z1391,Z4872,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5428,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2891 u128 128),Z5989,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3183,(R Z6739 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,(R Z4288 u84 84),Z7417,Z998⟩,⟨(R Z1545 u14 14),(R Z5010 u126 126),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u49 Z2496 49),Z5583,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3498,Z6841,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1162,Z4596,Z7574,Z1162⟩,⟨Z1779,(R Z5248 u96 96),Z1779,Z1779⟩,⟨Z2659,(R Z5705 u126 126),Z2659,Z2659⟩⟩,⟨⟨Z474,Z3710,(R Z7138 u94 94),Z474⟩,⟨Z1266,(R Z4793 u84 84),Z7755,Z1266⟩,⟨(R u70 Z1988 70),(R Z5360 u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2822,Z5801,Z2822,Z2822⟩⟩,⟨⟨(R Z746 u16 16),Z4023,(R Z7318 u16 16),(R Z746 u16 16)⟩,⟨Z1412,Z4891,Z1412,Z1412⟩,⟨(R u43 Z2213 43),(R Z5462 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2962,Z6182,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3268 64),(R Z6769 u16 16),(R u65 Z130 65)⟩,⟨Z1067,(R Z4426 u90 90),(R Z7444 u94 94),Z1067⟩,⟨Z1587,Z5033,Z1587,Z1587⟩,⟨(R u113 Z2519 113),(R (R Z5610 u90 90) u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z345,Z3553,Z6863,Z345⟩,⟨Z1184,(R Z4668 u126 126),Z7633,Z1184⟩,⟨Z1853,(R (R Z5275 u96 96) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z5734,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3773,(R Z7183 u16 16),(R u107 Z545 107)⟩,⟨Z1308,Z4817,(R Z7791 u94 94),Z1308⟩,⟨Z2041,(R (R Z5381 u84 84) u96 96),Z2041,Z2041⟩,⟨Z2843,Z5825,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z814 78),Z4056,(R Z7338 u16 16),(R u78 Z814 78)⟩,⟨Z1429,Z4934,Z1429,Z1429⟩,⟨(R u107 Z2240 107),Z5487,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),(R Z6314 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3093,Z6466,(R u1 Z18 1)⟩,⟨(R (R Z931 u84 84) u90 90),(R Z4192 u84 84),(R (R Z7363 u16 16) u94 94),(R (R Z931 u84 84) u90 90)⟩,⟨Z1475,Z4962,Z1475,Z1475⟩,⟨(R u45 Z2301 45),(R Z5518 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3357,Z6793,(R Z191 u84 84)⟩,⟨Z1106,(R Z4516 u96 96),Z7480,Z1106⟩,⟨(R Z1622 u96 96),(R Z5199 u84 84),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2555 113),(R Z5647 u90 90),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3614,(R Z7061 u16 16),(R u70 Z381 70)⟩,⟨Z1207,Z4736,Z7675,Z1207⟩,⟨Z1884,(R Z5310 u126 126),Z1884,Z1884⟩,⟨Z2764,(R Z5762 u96 96),Z2764,Z2764⟩⟩,⟨⟨Z602,Z3848,Z7245,Z602⟩,⟨Z1330,(R Z4857 u126 126),Z1330,Z1330⟩,⟨(R u112 Z2080 112),(R (R Z5415 u84 84) u126 126),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2870,(R Z5858 u126 126),Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3151 109),Z6638,Z35⟩,⟨(R Z984 u84 84),Z4244,Z7400,(R Z984 u84 84)⟩,⟨Z1521,(R Z4988 u90 90),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5548 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3460,(R Z6820 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1150,(R Z4560 u96 96),(R Z7535 u94 94),Z1150⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5225 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R Z5669 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z399,Z3671,(R Z7109 u94 94),Z399⟩,⟨Z1224,(R Z4774 u96 96),(R Z7734 u94 94),Z1224⟩,⟨Z1960,(R Z5329 u84 84),Z1960,Z1960⟩,⟨Z2807,(R Z5785 u96 96),Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z3987 u84 84),(R Z7301 u16 16),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1395,Z4876,Z1395,Z1395⟩,⟨Z2155,(R (R Z5433 u90 90) u96 96),Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z6006,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z88,Z3237,Z6749,Z88⟩,⟨Z1002,Z4356,(R Z7425 u94 94),Z1002⟩,⟨Z1575,(R Z5014 u96 96),Z1575,Z1575⟩,⟨(R u113 Z2507 113),(R (R Z5588 u90 90) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3505,Z6845,Z308⟩,⟨Z1166,(R Z4616 u126 126),Z7589,Z1166⟩,⟨Z1784,(R Z5258 u96 96),Z1784,Z1784⟩,⟨Z2666,(R Z5710 u96 96),Z2666,Z2666⟩⟩,⟨⟨(R Z485 u14 14),Z3716,Z7149,(R Z485 u14 14)⟩,⟨Z1278,(R Z4798 u84 84),(R Z7770 u94 94),Z1278⟩,⟨Z2017,(R Z5364 u84 84),Z2017,Z2017⟩,⟨Z2830,Z5811,Z2830,Z2830⟩⟩,⟨⟨Z750,Z4034,(R (R Z7323 u16 16) u94 94),Z750⟩,⟨Z1416,(R Z4899 u126 126),Z1416,Z1416⟩,⟨(R u43 Z2222 43),(R Z5467 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2975,(R Z6234 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z148,(R u64 Z3275 64),(R Z6773 u16 16),Z148⟩,⟨Z1072,(R Z4442 u90 90),Z7448,Z1072⟩,⟨Z1591,Z5039,Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z349,Z3560,Z6869,Z349⟩,⟨Z1188,Z4684,Z7647,Z1188⟩,⟨Z1862,Z5284,Z1862,Z1862⟩,⟨(R u113 Z2714 113),Z5739,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3795,Z7191,(R u107 Z554 107)⟩,⟨Z1312,(R Z4824 u126 126),Z7803,Z1312⟩,⟨(R Z2047 u111 111),(R Z5387 u84 84),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2847,(R Z5833 u126 126),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4070 u90 90),(R Z7343 u16 16),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1433,(R Z4938 u84 84),Z1433,Z1433⟩,⟨(R u43 Z2245 43),Z5493,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),Z6354,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3100 u128 128),(R Z6498 u94 94),(R u65 Z22 65)⟩,⟨Z936,Z4212,(R (R Z7367 u16 16) u94 94),Z936⟩,⟨Z1504,(R Z4966 u90 90),Z1504,Z1504⟩,⟨(R u45 Z2312 45),(R Z5522 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3392,Z6798,(R u1 Z206 1)⟩,⟨Z1122,Z4538,Z7496,Z1122⟩,⟨(R u64 Z1629 64),(R (R Z5206 u84 84) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2574,(R Z5651 u90 90),Z2574,Z2574⟩⟩,⟨⟨Z385,Z3620,(R Z7066 u16 16),Z385⟩,⟨Z1212,Z4740,Z7682,Z1212⟩,⟨Z1888,(R (R Z5314 u84 84) u90 90),Z1888,Z1888⟩,⟨Z2776,(R Z5767 u96 96),Z2776,Z2776⟩⟩,⟨⟨Z608,Z3862,Z7255,Z608⟩,⟨Z1365,(R Z4862 u96 96),Z1365,Z1365⟩,⟨(R u112 Z2089 112),Z5419,(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2878,(R Z5862 u126 126),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3167,Z6678,(R u1 Z44 1)⟩,⟨Z990,Z4252,Z7405,Z990⟩,⟨Z1528,Z4998,Z1528,Z1528⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z5557 u126 126),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u70 Z283 70),Z3465,Z6825,(R u70 Z283 70)⟩,⟨Z1154,(R Z4574 u96 96),Z7557,Z1154⟩,⟨Z1754,(R Z5236 u90 90),Z1754,Z1754⟩,⟨Z2645,Z5677,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z434 65),Z3679,Z7114,(R u65 Z434 65)⟩,⟨Z1237,(R Z4782 u126 126),(R Z7738 u94 94),Z1237⟩,⟨(R Z1967 u6 6),(R (R Z5341 u84 84) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2812,Z5789,Z2812,Z2812⟩⟩,⟨⟨(R u109 Z663 109),Z4004,(R Z7305 u16 16),(R u109 Z663 109)⟩,⟨Z1400,(R Z4881 u126 126),Z1400,Z1400⟩,⟨Z2178,Z5451,Z2178,Z2178⟩,⟨(R u113 Z2930 113),Z6118,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3255,Z6758,(R u65 Z115 65)⟩,⟨Z1006,Z4380,Z7429,Z1006⟩,⟨Z1579,(R (R Z5019 u96 96) u126 126),Z1579,Z1579⟩,⟨(R u113 Z2511 113),(R Z5597 u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z3521,(R Z6850 u94 94),Z323⟩,⟨Z1176,Z4628,(R Z7599 u94 94),Z1176⟩,⟨(R u107 Z1819 107),(R Z5266 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2676 u84 84),(R (R Z5715 u96 96) u126 126),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u78 Z498 78),Z3733,Z7167,(R u78 Z498 78)⟩,⟨Z1293,Z4804,(R Z7777 u94 94),Z1293⟩,⟨Z2022,(R Z5372 u84 84),Z2022,Z2022⟩,⟨Z2835,Z5815,Z2835,Z2835⟩⟩,⟨⟨(R Z772 u111 111),Z4039,(R Z7328 u16 16),(R Z772 u111 111)⟩,⟨Z1421,(R Z4903 u126 126),Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R Z5472 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z6254 u16 16),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z160,Z3317,Z6779,Z160⟩,⟨Z1089,(R (R Z4462 u90 90) u126 126),(R Z7453 u94 94),Z1089⟩,⟨Z1610,(R Z5045 u126 126),Z1610,Z1610⟩,⟨(R u49 Z2527 49),(R (R Z5623 u90 90) u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z3575,Z6874,Z353⟩,⟨Z1192,Z4712,(R Z7654 u94 94),Z1192⟩,⟨Z1869,(R Z5290 u126 126),Z1869,Z1869⟩,⟨(R u113 Z2725 113),Z5749,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z3811,Z7199,Z559⟩,⟨Z1316,(R Z4835 u90 90),Z7833,Z1316⟩,⟨Z2052,(R Z5393 u84 84),Z2052,Z2052⟩,⟨(R u64 Z2851 64),(R Z5837 u126 126),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4084 u96 96),(R Z7348 u16 16),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1449,(R (R Z4942 u84 84) u96 96),Z1449,Z1449⟩,⟨(R u43 Z2252 43),Z5503,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3047,Z6406,Z3047,Z3047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3067,Z6426,(R u1 Z4 1)⟩,⟨Z898,Z4108,(R Z7354 u16 16),Z898⟩,⟨(R (R Z1464 u84 84) u96 96),(R (R Z4950 u84 84) u126 126),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z5508 u126 126),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z166,Z3326,(R Z6784 u94 94),Z166⟩,⟨Z1095,Z4480,(R Z7459 u94 94),Z1095⟩,⟨Z1615,Z5055,Z1615,Z1615⟩,⟨(R u49 Z2532 49),(R Z5634 u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3598,(R Z7044 u94 94),(R (R Z374 u6 6) u16 16)⟩,⟨Z1197,(R Z4722 u126 126),Z7663,Z1197⟩,⟨Z1876,Z5299,Z1876,Z1876⟩,⟨Z2749,(R Z5754 u96 96),Z2749,Z2749⟩⟩,⟨⟨(R Z587 u16 16),Z3820,Z7223,(R Z587 u16 16)⟩,⟨Z1321,Z4845,Z1321,Z1321⟩,⟨Z2061,(R (R Z5401 u84 84) u126 126),Z2061,Z2061⟩,⟨Z2856,Z5847,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3105,(R Z6582 u94 94),(R u65 Z27 65)⟩,⟨Z960,Z4222,(R Z7385 u16 16),Z960⟩,⟨Z1510,Z4976,Z1510,Z1510⟩,⟨(R u109 Z2326 109),Z5539,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3417,Z6806,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1131 70),Z4550,(R Z7513 u94 94),(R u70 Z1131 70)⟩,⟨(R u64 Z1638 64),Z5215,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2602 113),(R Z5661 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3639,Z7078,(R u70 Z391 70)⟩,⟨Z1217,Z4745,(R Z7697 u94 94),Z1217⟩,⟨(R u109 Z1924 109),(R Z5320 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2784 u126 126),(R Z5773 u96 96),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z616,Z3878,(R Z7293 u16 16),Z616⟩,⟨Z1388,Z4868,Z1388,Z1388⟩,⟨Z2098,Z5424,Z2098,Z2098⟩,⟨(R Z2888 u128 128),(R Z5966 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3174 64),Z6734,(R u65 Z65 65)⟩,⟨Z995,(R Z4272 u84 84),Z7412,Z995⟩,⟨(R Z1540 u14 14),Z5005,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u49 Z2491 49),Z5573,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3493,Z6834,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1159,(R Z4586 u96 96),Z7571,Z1159⟩,⟨Z1772,(R (R Z5245 u90 90) u126 126),Z1772,Z1772⟩,⟨Z2650,Z5702,Z2650,Z2650⟩⟩,⟨⟨Z459,Z3688,Z7133,Z459⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R Z4789 u84 84) u96 96),Z7748,(R (R Z1253 u84 84) u96 96)⟩,⟨(R u70 Z1979 70),(R (R (R Z5350 u84 84) u90 90) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2819,Z5798,Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4015,(R Z7314 u16 16),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1409,(R Z4887 u126 126),Z1409,Z1409⟩,⟨(R Z2206 u110 110),Z5457,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2956,Z6154,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3263 u111 111),(R Z6766 u16 16),(R u65 Z126 65)⟩,⟨Z1063,Z4418,Z7437,Z1063⟩,⟨Z1584,Z5028,Z1584,Z1584⟩,⟨(R u113 Z2516 113),(R (R Z5606 u90 90) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z342,Z3546,Z6856,Z342⟩,⟨Z1181,Z4660,Z7610,Z1181⟩,⟨Z1837,(R Z5271 u96 96),Z1837,Z1837⟩,⟨Z2681,Z5728,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z522 43),Z3763,(R Z7178 u16 16),(R u43 Z522 43)⟩,⟨(R Z1304 u90 90),Z4812,(R Z7787 u94 94),(R Z1304 u90 90)⟩,⟨Z2029,(R (R Z5378 u84 84) u96 96),Z2029,Z2029⟩,⟨Z2840,(R Z5821 u126 126),Z2840,Z2840⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z4046,(R Z7335 u16 16),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1426,Z4928,Z1426,Z1426⟩,⟨(R u107 Z2234 107),Z5484,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3009 43),Z6298,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3082,Z6442,(R u1 Z9 1)⟩,⟨Z907,Z4118,(R Z7359 u16 16),Z907⟩,⟨Z1468,(R Z4956 u96 96),Z1468,Z1468⟩,⟨(R u107 Z2277 107),(R Z5514 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3351,Z6788,(R Z188 u84 84)⟩,⟨Z1100,Z4510,Z7474,Z1100⟩,⟨(R Z1619 u96 96),(R Z5196 u84 84),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2552 113),(R Z5639 u90 90),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3608,(R Z7057 u16 16),(R Z378 u16 16)⟩,⟨Z1201,(R Z4730 u126 126),Z7669,Z1201⟩,⟨Z1881,Z5307,Z1881,Z1881⟩,⟨Z2757,(R (R Z5759 u96 96) u126 126),Z2757,Z2757⟩⟩,⟨⟨(R Z591 u16 16),Z3830,Z7234,(R Z591 u16 16)⟩,⟨Z1325,Z4853,Z1325,Z1325⟩,⟨Z2076,(R Z5412 u84 84),Z2076,Z2076⟩,⟨(R u64 Z2860 64),Z5851,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3145 109),Z6614,(R u65 Z31 65)⟩,⟨Z981,Z4238,(R Z7392 u16 16),Z981⟩,⟨(R Z1516 u94 94),(R Z4982 u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2335 45),(R Z5544 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,Z6813,(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),(R Z4555 u96 96),(R Z7531 u94 94),(R Z1143 u94 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5221,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),(R Z5665 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3654,Z7095,(R u70 Z395 70)⟩,⟨Z1221,Z4750,Z7708,Z1221⟩,⟨Z1943,(R (R Z5325 u84 84) u126 126),Z1943,Z1943⟩,⟨Z2795,(R Z5778 u96 96),Z2795,Z2795⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3982,(R Z7297 u16 16),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1392,Z4873,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5429 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2892 u128 128),Z5990,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3211,Z6742,(R u65 Z69 65)⟩,⟨Z999,(R (R Z4308 u84 84) u126 126),Z7418,Z999⟩,⟨Z1572,Z5011,Z1572,Z1572⟩,⟨(R u49 Z2499 49),(R Z5584 u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3500,Z6842,(R u70 Z296 70)⟩,⟨Z1163,Z4608,Z7575,Z1163⟩,⟨Z1780,Z5254,Z1780,Z1780⟩,⟨Z2660,(R Z5707 u126 126),Z2660,Z2660⟩⟩,⟨⟨Z475,Z3712,(R Z7139 u94 94),Z475⟩,⟨Z1267,(R Z4795 u84 84),Z7757,Z1267⟩,⟨(R Z1990 u110 110),(R (R Z5361 u84 84) u126 126),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2823,Z5804,Z2823,Z2823⟩⟩,⟨⟨(R Z747 u16 16),Z4024,(R Z7320 u16 16),(R Z747 u16 16)⟩,⟨Z1413,(R Z4892 u126 126),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R Z5464 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2965,Z6190,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3269 64),(R (R Z6770 u16 16) u94 94),Z139⟩,⟨Z1068,(R (R Z4430 u90 90) u96 96),Z7445,Z1068⟩,⟨Z1588,(R Z5034 u126 126),Z1588,Z1588⟩,⟨(R u113 Z2520 113),(R (R Z5611 u90 90) u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z346,Z3555,Z6864,Z346⟩,⟨Z1185,Z4670,(R Z7634 u94 94),Z1185⟩,⟨Z1856,(R Z5276 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z5735,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3774,(R Z7186 u16 16),(R u107 Z547 107)⟩,⟨Z1309,Z4819,(R Z7792 u94 94),Z1309⟩,⟨(R Z2043 u111 111),(R Z5382 u84 84),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2844,(R Z5826 u126 126),Z2844,Z2844⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),Z4062,(R Z7339 u16 16),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1430,(R Z4935 u126 126),Z1430,Z1430⟩,⟨(R (R u107 Z2241 107) u111 111),Z5490,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3033 107),Z6326,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3094,Z6474,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z4200,(R (R Z7364 u16 16) u94 94),(R Z932 u84 84)⟩,⟨Z1477,Z4963,Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R (R Z5519 u90 90) u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3359,Z6794,(R Z192 u84 84)⟩,⟨Z1108,Z4520,Z7483,Z1108⟩,⟨(R Z1623 u96 96),(R Z5200 u84 84),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2556 113),(R (R Z5648 u90 90) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3615,(R Z7062 u16 16),(R u70 Z382 70)⟩,⟨Z1209,Z4737,Z7676,Z1209⟩,⟨Z1885,Z5311,Z1885,Z1885⟩,⟨Z2770,(R Z5764 u96 96),Z2770,Z2770⟩⟩,⟨⟨Z603,Z3854,Z7246,Z603⟩,⟨Z1360,(R Z4859 u96 96),Z1360,Z1360⟩,⟨(R u112 Z2083 112),(R Z5416 u84 84),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2872,Z5859,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3153 u126 126),Z6658,(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R Z4246 u126 126),Z7401,(R Z985 u84 84)⟩,⟨Z1523,(R (R Z4989 u90 90) u126 126),Z1523,Z1523⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5549 u96 96) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u70 Z276 70),Z3462,Z6822,(R u70 Z276 70)⟩,⟨Z1151,(R Z4562 u96 96),(R Z7536 u94 94),Z1151⟩,⟨Z1731,Z5232,Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R (R Z5670 u96 96) u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z404,Z3672,Z7110,Z404⟩,⟨Z1225,Z4778,(R Z7735 u94 94),Z1225⟩,⟨Z1964,(R (R Z5330 u84 84) u96 96),Z1964,Z1964⟩,⟨Z2809,(R (R Z5786 u96 96) u126 126),Z2809,Z2809⟩⟩,⟨⟨(R u109 Z657 109),Z3996,(R Z7302 u16 16),(R u109 Z657 109)⟩,⟨Z1397,Z4877,Z1397,Z1397⟩,⟨Z2175,(R Z5439 u90 90),Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z6014,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3248,Z6753,(R u1 Z89 1)⟩,⟨Z1003,(R Z4362 u126 126),Z7426,Z1003⟩,⟨Z1576,(R Z5015 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R Z5594 u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3506,Z6846,Z309⟩,⟨Z1167,Z4618,Z7591,Z1167⟩,⟨(R u43 Z1789 43),Z5259,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2668,(R Z5711 u96 96),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z486 78),Z3719,Z7152,(R u78 Z486 78)⟩,⟨Z1279,Z4799,(R Z7771 u94 94),Z1279⟩,⟨Z2018,(R Z5367 u84 84),Z2018,Z2018⟩,⟨Z2831,(R Z5812 u126 126),Z2831,Z2831⟩⟩,⟨⟨Z755,Z4035,(R Z7324 u16 16),Z755⟩,⟨Z1417,Z4900,Z1417,Z1417⟩,⟨(R u43 Z2223 43),(R Z5469 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2986,(R Z6242 u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z152,(R u64 Z3277 64),(R Z6774 u16 16),Z152⟩,⟨Z1077,(R Z4454 u90 90),Z7449,Z1077⟩,⟨Z1592,(R Z5040 u126 126),Z1592,Z1592⟩,⟨(R u49 Z2524 49),(R (R Z5616 u90 90) u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z350,Z3569,Z6870,Z350⟩,⟨Z1189,(R Z4688 u126 126),Z7648,Z1189⟩,⟨Z1863,Z5286,Z1863,Z1863⟩,⟨(R u113 Z2718 113),(R Z5741 u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3799,Z7192,(R u107 Z556 107)⟩,⟨Z1313,(R Z4827 u90 90),Z7808,Z1313⟩,⟨(R Z2048 u111 111),(R (R Z5388 u84 84) u126 126),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z2848 64),Z5834,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4076,(R (R Z7344 u16 16) u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1434,(R (R Z4939 u84 84) u90 90),Z1434,Z1434⟩,⟨(R u43 Z2246 43),Z5495,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),Z6362,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3101 u128 128),Z6550,(R u65 Z23 65)⟩,⟨Z941,(R Z4214 u96 96),(R (R Z7368 u16 16) u94 94),Z941⟩,⟨Z1505,(R Z4969 u96 96),Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z5528,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3393,Z6800,(R u1 Z211 1)⟩,⟨(R u70 Z1124 70),Z4540,Z7502,(R u70 Z1124 70)⟩,⟨Z1630,(R Z5207 u84 84),Z1630,Z1630⟩,⟨Z2575,(R (R Z5652 u90 90) u126 126),Z2575,Z2575⟩⟩,⟨⟨Z386,Z3632,Z7069,Z386⟩,⟨Z1213,(R Z4741 u96 96),Z7683,Z1213⟩,⟨Z1889,(R Z5316 u84 84),Z1889,Z1889⟩,⟨Z2779,(R Z5768 u96 96),Z2779,Z2779⟩⟩,⟨⟨Z611,Z3864,(R Z7258 u94 94),Z611⟩,⟨Z1371,(R Z4864 u96 96),Z1371,Z1371⟩,⟨(R u112 Z2090 112),Z5420,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2879,(R Z5869 u126 126),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3169 64),Z6690,(R u1 Z45 1)⟩,⟨Z991,(R Z4254 u84 84),Z7406,Z991⟩,⟨Z1530,Z4999,Z1530,Z1530⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z5558,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3467,Z6826,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1155,(R Z4576 u96 96),Z7558,Z1155⟩,⟨Z1755,(R (R Z5237 u90 90) u96 96),Z1755,Z1755⟩,⟨Z2646,(R Z5678 u126 126),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z440 65),Z3680,Z7115,(R u65 Z440 65)⟩,⟨(R (R Z1248 u84 84) u96 96),Z4783,(R Z7739 u94 94),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z1969 u6 6),(R (R (R Z5342 u84 84) u90 90) u96 96),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2815,Z5790,Z2815,Z2815⟩⟩,⟨⟨(R u109 Z664 109),Z4008,(R Z7308 u16 16),(R u109 Z664 109)⟩,⟨Z1401,Z4882,Z1401,Z1401⟩,⟨Z2201,(R Z5452 u126 126),Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z6122,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3258 u111 111) u128 128),Z6760,(R u65 Z116 65)⟩,⟨Z1007,(R Z4384 u96 96),Z7430,Z1007⟩,⟨Z1580,(R Z5020 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2512 113),(R (R Z5598 u90 90) u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z324,Z3522,(R Z6851 u94 94),Z324⟩,⟨Z1177,Z4636,(R Z7600 u94 94),Z1177⟩,⟨(R u107 Z1827 107),Z5267,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2677 u84 84),(R Z5716 u96 96),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u78 Z503 78),Z3735,(R Z7173 u16 16),(R u78 Z503 78)⟩,⟨Z1296,Z4806,(R Z7778 u94 94),Z1296⟩,⟨Z2023,(R (R Z5373 u84 84) u96 96),Z2023,Z2023⟩,⟨Z2836,(R Z5816 u126 126),Z2836,Z2836⟩⟩,⟨⟨(R Z773 u111 111),Z4040,(R Z7329 u16 16),(R Z773 u111 111)⟩,⟨Z1422,(R Z4921 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2229 107),Z5477,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2996 u90 90),(R (R Z6258 u16 16) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z161,Z3318,Z6780,Z161⟩,⟨Z1090,(R Z4466 u90 90),(R Z7455 u94 94),Z1090⟩,⟨Z1611,Z5051,Z1611,Z1611⟩,⟨(R u49 Z2528 49),(R Z5624 u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z359,Z3578,Z6875,Z359⟩,⟨Z1193,(R Z4714 u126 126),(R Z7655 u94 94),Z1193⟩,⟨Z1870,Z5291,Z1870,Z1870⟩,⟨(R u113 Z2726 113),(R Z5750 u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3813,Z7200,Z565⟩,⟨Z1317,(R (R Z4836 u90 90) u126 126),Z7834,Z1317⟩,⟨Z2053,(R (R Z5395 u84 84) u126 126),Z2053,Z2053⟩,⟨Z2852,Z5839,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4088,(R Z7349 u16 16),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R Z4944 u84 84),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5504 u126 126),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3052,Z6410,Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3070 64),Z6430,(R u1 Z5 1)⟩,⟨Z904,Z4112,(R Z7355 u16 16),Z904⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R Z4951 u84 84),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R Z5511 u90 90) u96 96),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z167,Z3327,Z6785,Z167⟩,⟨Z1096,Z4484,Z7463,Z1096⟩,⟨Z1616,(R Z5056 u126 126),Z1616,Z1616⟩,⟨(R u113 Z2549 113),(R Z5635 u90 90),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3601,(R Z7053 u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1198,(R Z4724 u126 126),Z7664,Z1198⟩,⟨Z1877,Z5300,Z1877,Z1877⟩,⟨Z2750,(R Z5755 u96 96),Z2750,Z2750⟩⟩,⟨⟨(R Z588 u16 16),Z3821,Z7227,(R Z588 u16 16)⟩,⟨Z1322,(R Z4849 u96 96),Z1322,Z1322⟩,⟨Z2062,(R Z5402 u84 84),Z2062,Z2062⟩,⟨(R u64 Z2857 64),(R Z5848 u126 126),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3115 45),(R Z6586 u94 94),(R u65 Z28 65)⟩,⟨Z962,Z4224,(R Z7388 u16 16),Z962⟩,⟨(R Z1513 u94 94),(R Z4977 u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),(R Z5540 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3418,Z6808,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1133 70),Z4552,(R Z7522 u94 94),(R u70 Z1133 70)⟩,⟨(R u64 Z1640 64),Z5218,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2603 113),Z5662,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3641,Z7083,(R u70 Z392 70)⟩,⟨Z1218,Z4747,(R Z7701 u94 94),Z1218⟩,⟨(R u109 Z1930 109),(R Z5321 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2785 u126 126),(R Z5775 u96 96),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z618,Z3881,(R Z7294 u16 16),Z618⟩,⟨Z1389,Z4869,Z1389,Z1389⟩,⟨Z2102,Z5425,Z2102,Z2102⟩,⟨Z2889,Z5978,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3176,Z6736,(R u70 (R u65 Z66 65) 70)⟩,⟨Z996,(R (R Z4276 u84 84) u96 96),Z7413,Z996⟩,⟨Z1541,Z5008,Z1541,Z1541⟩,⟨(R u49 Z2492 49),Z5581,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3495,(R Z6839 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1160,(R Z4588 u96 96),Z7572,Z1160⟩,⟨Z1774,(R Z5246 u90 90),Z1774,Z1774⟩,⟨Z2651,(R Z5703 u126 126),Z2651,Z2651⟩⟩,⟨⟨Z463,Z3707,Z7135,Z463⟩,⟨Z1254,(R Z4791 u84 84),Z7750,Z1254⟩,⟨(R u70 Z1982 70),(R (R Z5353 u84 84) u96 96),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2820,Z5799,Z2820,Z2820⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4019,(R Z7315 u16 16),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1410,Z4888,Z1410,Z1410⟩,⟨(R u43 Z2210 43),Z5460,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2958,Z6158,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3265 64),(R Z6767 u16 16),(R u65 Z127 65)⟩,⟨Z1064,Z4420,Z7439,Z1064⟩,⟨Z1585,Z5030,Z1585,Z1585⟩,⟨(R u113 Z2517 113),(R (R Z5608 u90 90) u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3547,Z6857,Z343⟩,⟨Z1182,Z4664,Z7619,Z1182⟩,⟨Z1849,(R Z5273 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2682 49),Z5729,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3765,(R (R Z7179 u16 16) u94 94),(R u43 Z531 43)⟩,⟨(R Z1305 u90 90),(R Z4813 u90 90),(R Z7788 u94 94),(R Z1305 u90 90)⟩,⟨Z2032,(R (R Z5379 u84 84) u96 96),Z2032,Z2032⟩,⟨Z2841,Z5822,Z2841,Z2841⟩⟩,⟨⟨(R u112 Z810 112),Z4048,(R Z7336 u16 16),(R u112 Z810 112)⟩,⟨Z1427,Z4930,Z1427,Z1427⟩,⟨(R u107 Z2238 107),Z5485,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3019 43),Z6302,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3087,Z6454,(R u1 Z12 1)⟩,⟨Z908,Z4120,(R Z7360 u16 16),Z908⟩,⟨Z1471,Z4957,Z1471,Z1471⟩,⟨(R u107 Z2278 107),(R Z5515 u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z189,Z3352,Z6789,Z189⟩,⟨Z1102,Z4512,Z7475,Z1102⟩,⟨(R Z1620 u96 96),(R Z5197 u84 84),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2553 113),(R Z5640 u90 90),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3612,(R Z7058 u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1204,(R Z4732 u126 126),Z7673,Z1204⟩,⟨Z1882,(R Z5308 u126 126),Z1882,Z1882⟩,⟨Z2759,(R Z5760 u96 96),Z2759,Z2759⟩⟩,⟨⟨Z597,Z3845,Z7238,Z597⟩,⟨Z1326,Z4855,Z1326,Z1326⟩,⟨(R u112 Z2077 112),(R (R Z5413 u84 84) u126 126),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2867,(R Z5852 u126 126),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3147 109),Z6618,(R u65 Z32 65)⟩,⟨Z982,Z4240,Z7398,Z982⟩,⟨(R Z1517 u94 94),(R Z4985 u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2337 45),(R Z5545 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3436,Z6814,(R u65 Z237 65)⟩,⟨Z1148,(R Z4556 u96 96),(R Z7533 u94 94),Z1148⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5223,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),(R Z5666 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z396,Z3656,(R Z7098 u94 94),Z396⟩,⟨Z1222,Z4769,Z7727,Z1222⟩,⟨Z1949,(R Z5326 u84 84),Z1949,Z1949⟩,⟨Z2796,(R Z5783 u96 96),Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3983,(R (R Z7298 u16 16) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1393,(R Z4874 u126 126),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,Z5991,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3216 64),Z6743,(R u65 Z70 65)⟩,⟨Z1000,(R Z4312 u84 84),Z7419,Z1000⟩,⟨Z1573,(R Z5012 u96 96),Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z5585,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3501,Z6843,Z300⟩,⟨Z1164,Z4612,Z7584,Z1164⟩,⟨Z1781,(R Z5256 u126 126),Z1781,Z1781⟩,⟨Z2662,(R Z5708 u96 96),Z2662,Z2662⟩⟩,⟨⟨(R Z480 u14 14),Z3713,(R Z7140 u94 94),(R Z480 u14 14)⟩,⟨Z1275,(R Z4796 u84 84),Z7763,Z1275⟩,⟨Z1996,(R Z5362 u84 84),Z1996,Z1996⟩,⟨Z2827,(R Z5805 u126 126),Z2827,Z2827⟩⟩,⟨⟨(R Z748 u16 16),Z4026,(R Z7321 u16 16),(R Z748 u16 16)⟩,⟨Z1414,Z4893,Z1414,Z1414⟩,⟨(R u43 Z2216 43),(R Z5465 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2968,(R Z6198 u94 94),Z2968,Z2968⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3271 64),(R Z6771 u16 16),Z141⟩,⟨Z1070,(R (R Z4432 u90 90) u96 96),Z7446,Z1070⟩,⟨Z1589,Z5035,Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R (R Z5613 u90 90) u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3557,Z6865,Z347⟩,⟨Z1186,Z4672,(R Z7643 u94 94),Z1186⟩,⟨Z1858,Z5282,Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R Z5736 u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3793,Z7188,(R u107 Z548 107)⟩,⟨Z1310,Z4820,Z7797,Z1310⟩,⟨(R Z2044 u111 111),(R Z5384 u84 84),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 Z2845 64),Z5827,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u112 (R u78 Z818 78) 112),Z4064,(R Z7340 u16 16),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1431,Z4936,Z1431,Z1431⟩,⟨Z2242,Z5491,Z2242,Z2242⟩,⟨(R u107 Z3035 107),Z6334,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3098,Z6478,(R u65 Z20 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4202 u90 90),(R (R Z7365 u16 16) u94 94),(R (R Z933 u84 84) u90 90)⟩,⟨Z1489,(R Z4964 u126 126),Z1489,Z1489⟩,⟨(R u45 Z2308 45),(R Z5520 u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3382,Z6796,(R Z193 u84 84)⟩,⟨Z1110,Z4524,Z7484,Z1110⟩,⟨Z1626,(R Z5202 u84 84),Z1626,Z1626⟩,⟨(R u113 Z2557 113),(R Z5649 u90 90),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3616,(R Z7063 u16 16),(R u70 Z383 70)⟩,⟨Z1210,(R Z4738 u90 90),Z7678,Z1210⟩,⟨Z1886,(R Z5312 u126 126),Z1886,Z1886⟩,⟨Z2772,(R Z5765 u96 96),Z2772,Z2772⟩⟩,⟨⟨Z605,Z3859,(R Z7248 u94 94),Z605⟩,⟨Z1361,(R Z4860 u96 96),Z1361,Z1361⟩,⟨(R u112 Z2084 112),(R (R Z5417 u84 84) u126 126),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2873,(R Z5860 u126 126),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3160 64),Z6662,(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R Z4248 u126 126),(R Z7402 u94 94),(R Z986 u84 84)⟩,⟨Z1524,(R Z4990 u90 90),Z1524,Z1524⟩,⟨(R u112 Z2479 112),(R Z5550 u96 96),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3463,Z6823,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1152,(R Z4564 u96 96),Z7541,Z1152⟩,⟨Z1742,(R Z5233 u126 126),Z1742,Z1742⟩,⟨Z2626,(R Z5671 u96 96),Z2626,Z2626⟩⟩,⟨⟨Z406,Z3674,Z7111,Z406⟩,⟨Z1226,Z4780,(R Z7736 u94 94),Z1226⟩,⟨(R Z1965 u6 6),(R Z5331 u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2810,(R Z5787 u96 96),Z2810,Z2810⟩⟩,⟨⟨(R u109 Z659 109),(R Z3998 u90 90),(R Z7303 u16 16),(R u109 Z659 109)⟩,⟨Z1398,Z4879,Z1398,Z1398⟩,⟨Z2176,(R (R Z5441 u90 90) u126 126),Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z6102,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3250,Z6754,(R u1 Z91 1)⟩,⟨Z1004,(R Z4364 u126 126),Z7427,Z1004⟩,⟨Z1577,(R Z5017 u96 96),Z1577,Z1577⟩,⟨(R u113 Z2509 113),(R Z5595 u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3517,(R Z6848 u94 94),Z310⟩,⟨Z1168,Z4620,Z7593,Z1168⟩,⟨(R u107 Z1815 107),Z5264,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2671,(R Z5713 u96 96),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z492 78),Z3721,Z7163,(R u78 Z492 78)⟩,⟨Z1280,Z4802,(R Z7772 u94 94),Z1280⟩,⟨Z2020,(R Z5369 u84 84),Z2020,Z2020⟩,⟨Z2833,Z5813,Z2833,Z2833⟩⟩,⟨⟨Z756,Z4036,(R Z7326 u16 16),Z756⟩,⟨Z1419,(R Z4901 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R Z5470 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),(R Z6246 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨Z158,(R u64 Z3279 64),(R Z6775 u16 16),Z158⟩,⟨Z1082,(R Z4456 u90 90),Z7450,Z1082⟩,⟨Z1594,Z5041,Z1594,Z1594⟩,⟨(R u49 Z2525 49),(R Z5621 u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z351,Z3572,Z6871,Z351⟩,⟨Z1190,Z4690,(R Z7652 u94 94),Z1190⟩,⟨Z1864,Z5288,Z1864,Z1864⟩,⟨(R u113 Z2719 113),Z5747,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3800,(R Z7193 u94 94),(R u107 Z557 107)⟩,⟨Z1314,(R (R Z4828 u90 90) u96 96),Z7809,Z1314⟩,⟨Z2049,(R Z5389 u84 84),Z2049,Z2049⟩,⟨(R u64 Z2849 64),(R Z5835 u126 126),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4080,(R Z7345 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1435,(R Z4940 u84 84),Z1435,Z1435⟩,⟨(R u43 Z2250 43),Z5496,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3044 107),Z6378,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3102,Z6562,(R u65 Z24 65)⟩,⟨Z957,(R Z4216 u96 96),(R Z7372 u16 16),Z957⟩,⟨Z1506,Z4970,Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z5529,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3394,Z6801,(R u1 Z213 1)⟩,⟨Z1125,Z4544,(R Z7503 u94 94),Z1125⟩,⟨(R u64 Z1632 64),Z5208,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2576 49),(R Z5653 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z387,Z3633,Z7071,Z387⟩,⟨Z1214,Z4742,(R Z7688 u94 94),Z1214⟩,⟨Z1890,(R (R Z5317 u84 84) u96 96),Z1890,Z1890⟩,⟨(R Z2781 u126 126),(R Z5770 u96 96),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z613,Z3866,(R Z7261 u94 94),Z613⟩,⟨Z1383,(R Z4865 u96 96),Z1383,Z1383⟩,⟨(R u112 Z2092 112),(R Z5421 u96 96),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2882,Z5870,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3171 64),Z6694,(R u70 (R u65 Z62 65) 70)⟩,⟨Z992,(R Z4256 u84 84),Z7407,Z992⟩,⟨Z1532,(R Z5000 u126 126),Z1532,Z1532⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z5569,(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u70 Z285 70),Z3488,Z6829,(R u70 Z285 70)⟩,⟨Z1156,(R Z4580 u96 96),Z7568,Z1156⟩,⟨Z1756,(R Z5241 u90 90),Z1756,Z1756⟩,⟨Z2647,Z5683,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3682,Z7116,(R u65 Z446 65)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z4784 u84 84),Z7743,(R (R Z1249 u84 84) u96 96)⟩,⟨(R u70 Z1973 70),(R (R Z5343 u84 84) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2816,Z5792,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z698 78),(R Z4010 u96 96),(R Z7309 u16 16),(R u78 Z698 78)⟩,⟨Z1404,Z4883,Z1404,Z1404⟩,⟨(R Z2202 u110 110),(R Z5454 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2937 113),Z6126,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3260 u111 111) u128 128),Z6761,(R u65 Z117 65)⟩,⟨Z1008,Z4408,Z7432,Z1008⟩,⟨Z1581,Z5023,Z1581,Z1581⟩,⟨(R u113 Z2513 113),(R Z5599 u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z325,Z3524,(R Z6852 u94 94),Z325⟩,⟨Z1178,Z4640,(R Z7601 u94 94),Z1178⟩,⟨(R u107 Z1828 107),(R Z5268 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2678 u84 84),Z5722,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z509 u90 90),Z3738,(R Z7174 u16 16),(R Z509 u90 90)⟩,⟨Z1299,Z4809,(R Z7782 u94 94),Z1299⟩,⟨Z2025,(R (R Z5374 u84 84) u96 96),Z2025,Z2025⟩,⟨Z2837,Z5817,Z2837,Z2837⟩⟩,⟨⟨(R Z774 u111 111),(R Z4042 u126 126),(R Z7332 u16 16),(R Z774 u111 111)⟩,⟨Z1423,Z4923,Z1423,Z1423⟩,⟨(R u107 Z2230 107),Z5478,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6270 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z162,Z3321,Z6781,Z162⟩,⟨Z1091,Z4470,(R Z7456 u94 94),Z1091⟩,⟨Z1612,(R Z5052 u126 126),Z1612,Z1612⟩,⟨(R u49 Z2529 49),(R Z5628 u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z3582,Z6878,Z360⟩,⟨Z1194,(R Z4716 u126 126),(R Z7656 u94 94),Z1194⟩,⟨Z1873,Z5295,Z1873,Z1873⟩,⟨Z2734,Z5751,Z2734,Z2734⟩⟩,⟨⟨Z567,Z3814,Z7204,Z567⟩,⟨Z1318,(R Z4837 u90 90),Z7837,Z1318⟩,⟨Z2055,(R Z5396 u84 84),Z2055,Z2055⟩,⟨Z2853,Z5840,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4092,(R Z7350 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R Z4946 u84 84),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2270 107),Z5505,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3057 64),(R Z6414 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3076,Z6434,(R u1 Z7 1)⟩,⟨Z905,(R Z4114 u126 126),(R Z7357 u16 16),Z905⟩,⟨Z1466,Z4952,Z1466,Z1466⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5512 u90 90),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z176,Z3328,Z6786,Z176⟩,⟨Z1097,Z4498,Z7464,Z1097⟩,⟨Z1617,(R Z5193 u84 84),Z1617,Z1617⟩,⟨(R u113 Z2550 113),(R (R Z5636 u90 90) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3602,(R Z7055 u16 16),(R Z376 u6 6)⟩,⟨Z1199,Z4726,Z7667,Z1199⟩,⟨Z1879,(R Z5301 u126 126),Z1879,Z1879⟩,⟨Z2754,(R Z5757 u96 96),Z2754,Z2754⟩⟩,⟨⟨Z589,Z3823,Z7228,Z589⟩,⟨Z1323,Z4850,Z1323,Z1323⟩,⟨Z2065,(R (R Z5406 u84 84) u126 126),Z2065,Z2065⟩,⟨(R u64 Z2858 64),Z5849,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3121 45),(R Z6594 u94 94),(R u65 Z29 65)⟩,⟨Z979,Z4228,(R Z7389 u16 16),Z979⟩,⟨(R Z1514 u94 94),(R Z4980 u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5541,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z231 65),Z3432,(R Z6809 u94 94),(R u65 Z231 65)⟩,⟨(R u70 Z1137 70),(R Z4553 u96 96),Z7526,(R u70 Z1137 70)⟩,⟨(R u64 Z1643 64),Z5219,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2604 113),(R Z5663 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3652,(R Z7086 u94 94),(R u70 Z393 70)⟩,⟨Z1219,Z4748,(R Z7702 u94 94),Z1219⟩,⟨(R u109 Z1931 109),(R Z5323 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2786 u126 126),(R Z5776 u96 96),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z3886,(R Z7295 u16 16),(R u45 Z634 45)⟩,⟨Z1390,Z4870,Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5427,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u128 128),Z5982,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,Z6738,(R u70 (R u65 Z67 65) 70)⟩,⟨Z997,(R Z4286 u84 84),(R Z7414 u94 94),Z997⟩,⟨(R Z1544 u14 14),Z5009,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u49 Z2495 49),(R Z5582 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3496,Z6840,(R u70 Z292 70)⟩,⟨Z1161,Z4592,Z7573,Z1161⟩,⟨Z1778,Z5247,Z1778,Z1778⟩,⟨Z2652,Z5704,Z2652,Z2652⟩⟩,⟨⟨Z469,Z3708,(R Z7137 u94 94),Z469⟩,⟨Z1255,(R Z4792 u84 84),Z7751,Z1255⟩,⟨(R u70 Z1985 70),(R Z5359 u84 84),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2821,(R Z5800 u126 126),Z2821,Z2821⟩⟩,⟨⟨Z724,Z4020,(R Z7316 u16 16),Z724⟩,⟨Z1411,Z4890,Z1411,Z1411⟩,⟨(R u43 Z2212 43),Z5461,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2959,Z6174,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3266 64),(R Z6768 u16 16),(R u65 Z128 65)⟩,⟨Z1065,(R Z4422 u90 90),Z7442,Z1065⟩,⟨Z1586,Z5032,Z1586,Z1586⟩,⟨(R u113 Z2518 113),(R (R Z5609 u90 90) u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z344,Z3550,Z6858,Z344⟩,⟨Z1183,(R Z4666 u126 126),Z7623,Z1183⟩,⟨Z1850,(R Z5274 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z5730 u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3769,(R Z7182 u16 16),(R u107 Z542 107)⟩,⟨Z1306,(R Z4816 u96 96),(R Z7789 u94 94),Z1306⟩,⟨Z2038,(R (R (R Z5380 u84 84) u96 96) u126 126),Z2038,Z2038⟩,⟨(R u64 Z2842 64),Z5824,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u112 Z812 112),Z4054,(R Z7337 u16 16),(R u112 Z812 112)⟩,⟨Z1428,Z4933,Z1428,Z1428⟩,⟨(R u107 Z2239 107),(R Z5486 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),Z6306,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3092,(R Z6458 u94 94),(R u1 Z16 1)⟩,⟨(R (R Z930 u84 84) u90 90),(R Z4190 u84 84),(R (R Z7362 u16 16) u94 94),(R (R Z930 u84 84) u90 90)⟩,⟨Z1474,Z4959,Z1474,Z1474⟩,⟨(R u45 Z2299 45),(R Z5517 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3353,Z6790,(R Z190 u84 84)⟩,⟨Z1104,(R Z4514 u96 96),Z7479,Z1104⟩,⟨(R Z1621 u96 96),(R (R Z5198 u84 84) u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2554 113),(R (R Z5641 u90 90) u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3613,(R (R Z7059 u16 16) u94 94),(R u70 Z380 70)⟩,⟨Z1206,Z4734,Z7674,Z1206⟩,⟨Z1883,Z5309,Z1883,Z1883⟩,⟨Z2763,(R Z5761 u96 96),Z2763,Z2763⟩⟩,⟨⟨Z599,Z3847,(R Z7239 u94 94),Z599⟩,⟨Z1327,Z4856,Z1327,Z1327⟩,⟨Z2078,(R Z5414 u84 84),Z2078,Z2078⟩,⟨Z2869,Z5857,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3150 109),Z6630,(R u65 Z34 65)⟩,⟨(R Z983 u84 84),Z4242,Z7399,(R Z983 u84 84)⟩,⟨Z1520,(R Z4987 u90 90),Z1520,Z1520⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5547 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3439,Z6819,(R u65 Z239 65)⟩,⟨Z1149,(R Z4558 u96 96),(R Z7534 u94 94),Z1149⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5224,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R Z5668 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z397,Z3660,Z7103,Z397⟩,⟨Z1223,Z4772,(R Z7733 u94 94),Z1223⟩,⟨Z1955,(R (R Z5327 u84 84) u90 90),Z1955,Z1955⟩,⟨Z2797,(R (R Z5784 u96 96) u126 126),Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3984,(R Z7299 u16 16),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,Z4875,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5432 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2895 49),(R Z5994 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3220 64),Z6744,(R u65 Z71 65)⟩,⟨Z1001,Z4354,Z7424,Z1001⟩,⟨Z1574,(R Z5013 u96 96),Z1574,Z1574⟩,⟨(R u113 Z2506 113),(R Z5586 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z303,Z3503,Z6844,Z303⟩,⟨Z1165,(R Z4614 u126 126),(R Z7588 u94 94),Z1165⟩,⟨Z1782,Z5257,Z1782,Z1782⟩,⟨Z2665,(R Z5709 u96 96),Z2665,Z2665⟩⟩,⟨⟨(R Z484 u14 14),Z3715,(R Z7141 u94 94),(R Z484 u14 14)⟩,⟨Z1276,(R (R Z4797 u84 84) u126 126),Z7764,Z1276⟩,⟨Z2006,(R (R Z5363 u84 84) u96 96),Z2006,Z2006⟩,⟨Z2828,Z5806,Z2828,Z2828⟩⟩,⟨⟨(R Z749 u16 16),Z4028,(R Z7322 u16 16),(R Z749 u16 16)⟩,⟨Z1415,Z4898,Z1415,Z1415⟩,⟨(R u43 Z2218 43),(R Z5466 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2971,Z6218,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z146,(R u64 Z3273 64),(R Z6772 u16 16),Z146⟩,⟨Z1071,(R Z4438 u90 90),Z7447,Z1071⟩,⟨Z1590,Z5038,Z1590,Z1590⟩,⟨Z2522,(R (R Z5614 u90 90) u96 96),Z2522,Z2522⟩⟩,⟨⟨Z348,Z3559,Z6866,Z348⟩,⟨Z1187,Z4680,Z7644,Z1187⟩,⟨Z1859,(R Z5283 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z5737,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3794,Z7189,(R u107 Z551 107)⟩,⟨Z1311,Z4823,Z7798,Z1311⟩,⟨(R Z2046 u111 111),(R Z5386 u84 84),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2846,Z5832,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4068,(R Z7341 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1432,(R Z4937 u84 84),Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z5492 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),Z6350,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3099 u128 128),Z6482,(R u65 Z21 65)⟩,⟨(R Z934 u90 90),Z4210,(R (R Z7366 u16 16) u94 94),(R Z934 u90 90)⟩,⟨Z1503,Z4965,Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z5521,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z194,Z3388,(R Z6797 u94 94),Z194⟩,⟨Z1113,Z4528,(R Z7492 u94 94),Z1113⟩,⟨Z1627,(R Z5204 u84 84),Z1627,Z1627⟩,⟨(R u113 Z2558 113),(R (R Z5650 u90 90) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z384,Z3618,(R Z7064 u16 16),Z384⟩,⟨Z1211,Z4739,Z7679,Z1211⟩,⟨Z1887,(R Z5313 u84 84),Z1887,Z1887⟩,⟨Z2773,(R (R Z5766 u96 96) u126 126),Z2773,Z2773⟩⟩,⟨⟨Z607,Z3861,Z7250,Z607⟩,⟨Z1362,(R Z4861 u96 96),Z1362,Z1362⟩,⟨(R u112 Z2086 112),(R Z5418 u90 90),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2876,Z5861,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3162 64),Z6674,(R u1 Z43 1)⟩,⟨Z988,Z4250,Z7403,Z988⟩,⟨Z1526,(R Z4992 u96 96),Z1526,Z1526⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z5556,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3464,Z6824,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1153,(R Z4568 u96 96),Z7552,Z1153⟩,⟨Z1748,Z5234,Z1748,Z1748⟩,⟨Z2628,Z5676,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3675,Z7112,(R u1 Z414 1)⟩,⟨Z1231,Z4781,(R Z7737 u94 94),Z1231⟩,⟨(R Z1966 u6 6),(R Z5339 u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2811,(R (R Z5788 u96 96) u126 126),Z2811,Z2811⟩⟩,⟨⟨(R u109 Z660 109),(R Z4000 u90 90),(R Z7304 u16 16),(R u109 Z660 109)⟩,⟨Z1399,Z4880,Z1399,Z1399⟩,⟨Z2177,Z5443,Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z6110,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3252,(R Z6755 u94 94),(R u1 Z100 1)⟩,⟨Z1005,Z4378,Z7428,Z1005⟩,⟨Z1578,(R Z5018 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2510 113),(R (R Z5596 u90 90) u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z320,Z3519,(R Z6849 u94 94),Z320⟩,⟨Z1175,Z4626,(R Z7597 u94 94),Z1175⟩,⟨(R u107 Z1818 107),Z5265,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2675,(R Z5714 u96 96),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z496 78),Z3724,Z7164,(R u78 Z496 78)⟩,⟨Z1292,(R Z4803 u96 96),(R Z7776 u94 94),Z1292⟩,⟨Z2021,(R (R Z5371 u84 84) u126 126),Z2021,Z2021⟩,⟨Z2834,(R Z5814 u126 126),Z2834,Z2834⟩⟩,⟨⟨Z758,Z4037,(R Z7327 u16 16),Z758⟩,⟨Z1420,Z4902,Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R (R Z5471 u96 96) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z6250 u16 16),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z159,(R u64 Z3282 64),(R Z6777 u16 16),Z159⟩,⟨Z1083,(R Z4458 u90 90),Z7451,Z1083⟩,⟨Z1609,Z5044,Z1609,Z1609⟩,⟨(R u49 Z2526 49),(R Z5622 u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z352,Z3574,Z6872,Z352⟩,⟨Z1191,Z4692,(R Z7653 u94 94),Z1191⟩,⟨Z1866,Z5289,Z1866,Z1866⟩,⟨(R u113 Z2720 113),(R Z5748 u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3810,Z7197,(R u107 Z558 107)⟩,⟨Z1315,(R Z4834 u90 90),Z7821,Z1315⟩,⟨Z2050,(R Z5390 u84 84),Z2050,Z2050⟩,⟨Z2850,Z5836,Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4082 u96 96),(R Z7347 u16 16),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1439,(R Z4941 u84 84),Z1439,Z1439⟩,⟨(R u43 Z2251 43),(R Z5497 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),Z6402,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3103 u128 128),(R Z6574 u94 94),(R u65 Z25 65)⟩,⟨Z958,Z4218,(R Z7379 u16 16),Z958⟩,⟨Z1507,Z4972,Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R Z5530 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3395,Z6802,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1127 70),(R Z4546 u126 126),Z7506,(R u70 Z1127 70)⟩,⟨(R u64 Z1634 64),Z5211,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2579 49),Z5659,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z389,Z3635,Z7072,Z389⟩,⟨Z1215,Z4743,Z7689,Z1215⟩,⟨(R u45 Z1892 45),(R Z5318 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2782 u126 126),(R Z5771 u96 96),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z614,Z3868,(R Z7263 u94 94),Z614⟩,⟨Z1385,(R (R Z4866 u96 96) u126 126),Z1385,Z1385⟩,⟨(R u112 Z2093 112),Z5422,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2885,(R Z5871 u126 126),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3172 64),(R Z6732 u16 16),(R u65 Z63 65)⟩,⟨Z993,(R Z4258 u84 84),Z7408,Z993⟩,⟨Z1534,(R Z5002 u96 96),Z1534,Z1534⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z5570 u126 126),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3489,(R Z6830 u94 94),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1157,(R (R Z4582 u96 96) u126 126),(R Z7569 u94 94),Z1157⟩,⟨Z1768,(R Z5243 u90 90),Z1768,Z1768⟩,⟨Z2648,(R Z5685 u126 126),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z449 65),Z3683,(R Z7119 u94 94),(R u65 Z449 65)⟩,⟨(R Z1251 u96 96),(R Z4785 u84 84),Z7744,(R Z1251 u96 96)⟩,⟨Z1975,(R (R Z5348 u84 84) u90 90),Z1975,Z1975⟩,⟨Z2817,Z5793,Z2817,Z2817⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4011 u96 96),(R Z7310 u16 16),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1407,Z4885,Z1407,Z1407⟩,⟨(R Z2203 u110 110),Z5455,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2942,Z6130,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3261 u111 111) u128 128),(R Z6764 u16 16),(R u65 Z118 65)⟩,⟨Z1009,(R Z4414 u126 126),Z7434,Z1009⟩,⟨Z1582,Z5026,Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R Z5604 u90 90),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3525,(R Z6853 u94 94),Z340⟩,⟨Z1179,(R Z4644 u126 126),Z7607,Z1179⟩,⟨(R u107 Z1830 107),(R Z5269 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2679 u84 84),(R Z5723 u126 126),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z512,Z3741,(R Z7176 u16 16),Z512⟩,⟨(R Z1301 u90 90),Z4810,(R Z7783 u94 94),(R Z1301 u90 90)⟩,⟨Z2026,(R (R Z5375 u84 84) u96 96),Z2026,Z2026⟩,⟨Z2838,Z5819,Z2838,Z2838⟩⟩,⟨⟨(R Z775 u111 111),(R Z4043 u126 126),(R Z7333 u16 16),(R Z775 u111 111)⟩,⟨Z1424,Z4926,Z1424,Z1424⟩,⟨(R u107 Z2232 107),(R Z5479 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z6274 u16 16),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z164,Z3322,Z6782,Z164⟩,⟨Z1093,Z4472,(R Z7457 u94 94),Z1093⟩,⟨Z1613,Z5053,Z1613,Z1613⟩,⟨(R u49 Z2530 49),(R Z5629 u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z363,Z3585,Z6879,Z363⟩,⟨Z1195,Z4718,(R Z7657 u94 94),Z1195⟩,⟨Z1874,(R Z5296 u126 126),Z1874,Z1874⟩,⟨Z2742,(R Z5752 u126 126),Z2742,Z2742⟩⟩,⟨⟨Z579,Z3817,Z7215,Z579⟩,⟨Z1319,(R Z4839 u96 96),Z7843,Z1319⟩,⟨Z2056,(R Z5397 u84 84),Z2056,Z2056⟩,⟨(R u64 Z2854 64),(R Z5841 u126 126),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z883,Z4096,(R Z7351 u16 16),Z883⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z4948 u84 84),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2271 107),(R Z5506 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3063 64),Z6418,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35548 ok35548)
