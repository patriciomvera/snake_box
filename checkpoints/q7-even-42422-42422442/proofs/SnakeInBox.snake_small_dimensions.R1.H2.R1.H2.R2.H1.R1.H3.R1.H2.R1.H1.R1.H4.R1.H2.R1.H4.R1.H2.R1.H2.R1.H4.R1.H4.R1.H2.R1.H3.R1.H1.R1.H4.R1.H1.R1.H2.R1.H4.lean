import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s21447 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 954875284275494988) (lf 155655) (lf 155655)) (node (lf 16174686377) (lf 13422362682) (lf 16174686377) (lf 16174686377)) (node (lf 5973286937) (lf 130857453863016) (lf 5973286937) (lf 5973286937)) (lf 3326211)) (node (node (lf 7379454317793767399556) (lf 9371846788543219826704) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 175926223028272) (lf 8053588026) (lf 175926223028272) (lf 175926223028272)) (lf 7852630117) (lf 3227973)) (node (node (lf 10671562903) (lf 8855392002071987912728) (lf 10671562903) (lf 10671562903)) (node (lf 5302231115) (lf 14161526846) (lf 5302231115) (lf 5302231115)) (lf 13429734148749317144652) (lf 3375481)) (node (node (lf 57728185999397) (lf 1008898681950650408) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178595529) (lf 101166076067876) (lf 132505178595529) (lf 132505178595529)) (lf 16443662549) (lf 1144021519011135528))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091751) (lf 112163608428616) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 8707691958588081111082) (lf 614427) (lf 614427)) (lf 3490065)) (node (node (lf 17043571204103) (lf 92369177608216) (lf 17043571204103) (lf 17043571204103)) (node (lf 117111747322053) (lf 1144037459110920250) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3440975)) (node (node (lf 118757524684936) (lf 100066161770526) (lf 118757524684936) (lf 118757524684936)) (node (lf 14027432139) (lf 1062965523690389572) (lf 14027432139) (lf 14027432139)) (lf 140203907735759) (lf 3539327)) (node (node (lf 128105521160357) (lf 13422362668) (lf 128105521160357) (lf 128105521160357)) (node (lf 8265082710607389065360) (lf 130853024677926) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 66528440295481) (lf 1597504))) (node (node (node (lf 9597689991) (lf 9664036880) (lf 9597689991) (lf 9597689991)) (node (lf 35737953443865) (lf 13825409102) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826975) (lf 1153049061915164752) (lf 1826975) (lf 1826975)) (lf 3490079)) (node (node (lf 7600770206283894702214) (lf 109961363914776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15503843527) (lf 1080980466318344256) (lf 15503843527) (lf 15503843527)) (lf 66528037642281) (lf 3408225)) (node (node (lf 122058542669966) (lf 918821190502924318) (lf 122058542669966) (lf 122058542669966)) (node (lf 131405532717199) (lf 134149546344456) (lf 131405532717199) (lf 131405532717199)) (lf 13577312605488510992464) (lf 1144021517400522768)) (node (node (lf 59926672416811) (lf 113254932627500) (lf 59926672416811) (lf 59926672416811)) (node (lf 134154714497220) (lf 107763951239216) (lf 134154714497220) (lf 134154714497220)) (lf 2056429) (lf 17046986878))) (node (node (node (lf 79791760533807327459983364) (lf 123154966773776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 69823350956091) (lf 1080963973643714614) (lf 69823350956091) (lf 69823350956091)) (lf 1990885) (lf 3195187)) (node (node (lf 3422724115) (lf 1080947480969297944) (lf 3422724115) (lf 3422724115)) (node (lf 128106595147913) (lf 1144027563506466894) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3309933)) (node (node (lf 125355399856260) (lf 92367030157352) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434513) (lf 11006148628) (lf 62127843434513) (lf 62127843434513)) (lf 141303419117745) (lf 10940039198)) (node (node (lf 855780697633505422) (lf 1144027563506122796) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023635) (lf 17181376568) (lf 2023635) (lf 2023635)) (lf 9445881521099733975230) (lf 139651063988282)))) (node (node (node (node (lf 1204357) (lf 1144026468625399884) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 15033172026) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 134156257230956) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 1663115) (lf 9371900831738748370960) (lf 1663115) (lf 1663115)) (node (lf 565315) (lf 1080973869248479290) (lf 565315) (lf 565315)) (lf 7852564517) (lf 3211591)) (node (node (lf 12282159251) (lf 9372026936926361485336) (lf 12282159251) (lf 12282159251)) (node (lf 13893197963) (lf 14966980688) (lf 13893197963) (lf 13893197963)) (lf 16175177963) (lf 3473785)) (node (node (lf 97318121824421) (lf 1080956277062369320) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595473) (lf 127554355527716) (lf 132505178595473) (lf 132505178595473)) (lf 8523817079) (lf 8053424163))) (node (node (node (lf 1122437) (lf 711647908914774032) (lf 1122437) (lf 1122437)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 8707718983484380266544) (lf 2056395) (lf 2056395)) (lf 3277077)) (node (node (lf 9961376916589078724614) (lf 10200907800) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8412670172896167502018) (lf 954873077803057216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3244369)) (node (node (lf 118759605084296) (lf 112160789856286) (lf 118759605084296) (lf 118759605084296)) (node (lf 15906480325) (lf 140753327874156) (lf 15906480325) (lf 15906480325)) (lf 17114718439) (lf 878294295977984016)) (node (node (lf 128104984289417) (lf 15033172012) (lf 128104984289417) (lf 128104984289417)) (node (lf 696403) (lf 97867943788586) (lf 696403) (lf 696403)) (lf 13872496543863466033208) (lf 13691543628))) (node (node (node (lf 10134610055) (lf 918813493921415184) (lf 10134610055) (lf 10134610055)) (node (lf 101717107875993) (lf 14228062292) (lf 101717107875993) (lf 101717107875993)) (lf 1585320401457348688) (lf 3260709)) (node (node (lf 44533509398537) (lf 123155503644696) (lf 44533509398537) (lf 44533509398537)) (node (lf 57729796874309) (lf 1144046255204073536) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 352291) (lf 900806791725056030) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 1153029265873731592) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363561) (lf 13087473688)) (node (node (lf 12819243179) (lf 139646432919596) (lf 12819243179) (lf 12819243179)) (node (lf 680007) (lf 134152230699056) (lf 680007) (lf 680007)) (lf 2007277) (lf 1008913531129298998))) (node (node (node (lf 84122371432581) (lf 8264961079325340647440) (lf 84122371432581) (lf 84122371432581)) (node (lf 34638576148511) (lf 8265069186607118663734) (lf 34638576148511) (lf 34638576148511)) (lf 1892547) (lf 3424567)) (node (node (lf 46730922074117) (lf 927825091357048856) (lf 46730922074117) (lf 46730922074117)) (node (lf 128106595131529) (lf 9372026976508780085344) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235) (lf 3285391)) (node (node (lf 10847144904496058220550) (lf 109962437656616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62128917192781) (lf 11945787412) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464107209818288) (lf 107212987383838)) (node (node (lf 1071961176328683662) (lf 1144046255204073516) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1630359) (lf 134153170223166) (lf 1630359) (lf 1630359)) (lf 17249067249) (lf 13087211584)))) (node (node (node (node (lf 1335431) (lf 1144030866671910996) (lf 1335431) (lf 1335431)) (node (lf 1089971177395601554) (lf 13422362688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761939) (lf 6789167521225479897124) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 1679499) (lf 86871619387416) (lf 1679499) (lf 1679499)) (node (lf 1663171) (lf 954876376337989690) (lf 1663171) (lf 1663171)) (lf 15638241477) (lf 3457353)) (node (node (lf 1253401) (lf 10603560990) (lf 1253401) (lf 1253401)) (node (lf 59928820162629) (lf 16376389748) (lf 59928820162629) (lf 59928820162629)) (lf 1957999) (lf 3219847)) (node (node (lf 97318121824393) (lf 8265096200508301541416) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353741) (lf 17181212708) (lf 132506252353741) (lf 132506252353741)) (lf 8523800679) (lf 139651063988268))) (node (node (node (lf 1613957) (lf 7379409277394614468624) (lf 1613957) (lf 1613957)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 1153049060304551992) (lf 6241820749) (lf 6241820749)) (lf 3375385)) (node (node (lf 10671497359) (lf 918817891967926296) (lf 10671497359) (lf 10671497359)) (node (lf 8412670172895966150788) (lf 954875276826345536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 3359063)) (node (node (lf 1302559) (lf 131951999451166) (lf 1302559) (lf 1302559)) (node (lf 61028197556295) (lf 93467615510536) (lf 61028197556295) (lf 61028197556295)) (lf 62129856946281) (lf 13087408144)) (node (node (lf 1400875) (lf 100059450884140) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 127554758180906) (lf 1728659) (lf 1728659)) (lf 8523833403) (lf 15033720928))) (node (node (node (lf 1122313) (lf 1143993478645383184) (lf 1122313) (lf 1122313)) (node (lf 101717040758936) (lf 139653010145376) (lf 101717040758936) (lf 101717040758936)) (lf 140752589668568) (lf 3211559)) (node (node (lf 9731956873) (lf 819738699360550936) (lf 9731956873) (lf 9731956873)) (node (lf 99135754527527676485877828) (lf 954873080219074632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789404841) (lf 3309923)) (node (node (lf 1400995) (lf 1080950779504230430) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 93468018163726) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809) (lf 107212584779800)) (node (node (lf 11879637135) (lf 109959216431148) (lf 11879637135) (lf 11879637135)) (node (lf 581655) (lf 130853829984306) (lf 581655) (lf 581655)) (lf 14093884496544902398014) (lf 112161125400634))) (node (node (node (lf 92919001391241) (lf 1080943082922786832) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819292319) (lf 1008906380142968886) (lf 12819292319) (lf 12819292319)) (lf 1990851) (lf 3408193)) (node (node (lf 1243039678253408260) (lf 1143997876692058136) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 128107668906121) (lf 1826836) (lf 128107668906121) (lf 128107668906121)) (lf 16040943819) (lf 3457393)) (node (node (lf 8486322021408760414342) (lf 123156577386536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750363153) (lf 15570108436) (lf 53331750363153) (lf 53331750363153)) (lf 16846315699) (lf 954870333990141982)) (node (node (lf 62125695672361) (lf 109963377180726) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288981) (lf 129755526299716) (lf 6510288981) (lf 6510288981)) (lf 141304291786976) (lf 1008916274136809507)))) (node (node (node (node (lf 1597587) (lf 131954482544752) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 15033172032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 8707691955289546227748) (lf 680011) (lf 680011)) (lf 3293455)) (node (node (lf 112159850840196) (lf 7600770210677578252312) (lf 112159850840196) (lf 112159850840196)) (node (lf 46734412128261) (lf 1008922871206674490) (lf 46734412128261) (lf 46734412128261)) (lf 15906676901) (lf 3490125)) (node (node (lf 10330573028832560988168) (lf 927828389891768350) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12249124497688531386436) (lf 2097375) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13503521126143666995278) (lf 3408255)) (node (node (lf 101716705222821) (lf 9372026945722454507560) (lf 101716705222821) (lf 101716705222821)) (node (lf 123709085524113) (lf 101166210285606) (lf 123709085524113) (lf 123709085524113)) (lf 17114783975) (lf 1597498))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023607) (lf 139651667968076) (lf 66524816023607) (lf 66524816023607)) (node (lf 778271) (lf 1153035866970128452) (lf 778271) (lf 778271)) (lf 3522841)) (node (node (lf 113810124955787) (lf 1143997876691894296) (lf 113810124955787) (lf 113810124955787)) (node (lf 5302181895) (lf 1144026463994478656) (lf 5302181895) (lf 5302181895)) (lf 66528037642341) (lf 3391835)) (node (node (lf 10551960982613777367054) (lf 819741997895434270) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100949364644900102929432590) (lf 107761266884616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856716849) (lf 918841536031588368)) (node (node (lf 10994736873683535806474) (lf 100063611633708) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102762974726248130400632852) (lf 17181261866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249034485) (lf 16107044931))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (node (lf 11585104751532957843482) (lf 100059853570102) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 942187) (lf 3244331)) (node (node (lf 14026940553) (lf 918817891968040984) (lf 14026940553) (lf 14026940553)) (node (lf 128106595147973) (lf 954876378753957966) (lf 128106595147973) (lf 128106595147973)) (lf 1080992019110461608) (lf 3342697)) (node (node (lf 10773348923200854310916) (lf 8855364983772758523934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843434569) (lf 129751902421006) (lf 62127843434569) (lf 62127843434569)) (lf 132507057660081) (lf 107212585238552)) (node (node (lf 16040468623) (lf 112158239719468) (lf 16040468623) (lf 16040468623)) (node (lf 1827033) (lf 114361557975096) (lf 1827033) (lf 1827033)) (lf 141304358985975) (lf 123158389325882))) (node (node (node (lf 6198790635083801870468) (lf 927820693310537744) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 139650796011678) (lf 112155286831162) (lf 139650796011678) (lf 139650796011678)) (lf 7315726437) (lf 3522881)) (node (node (lf 2080563219) (lf 8855355973274968883224) (lf 2080563219) (lf 2080563219)) (node (lf 8560262138234951729288) (lf 14966669354) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722712141) (lf 3277173)) (node (node (lf 31338833174537) (lf 819747495050919976) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858317001) (lf 91270471270436) (lf 114912858317001) (lf 114912858317001)) (lf 1675405039932162148) (lf 1144021518340046878)) (node (node (lf 35737416572945) (lf 131953610063926) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288969) (lf 129756331606096) (lf 6510288969) (lf 6510288969)) (lf 3260675) (lf 1080973874818842696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008918479804039244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686353) (lf 13690830906) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 134155988795496) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 2885804043) (lf 8855355968876922372112) (lf 2885804043) (lf 2885804043)) (node (lf 1441187619047669808) (lf 139646432968762) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3260741)) (node (node (lf 10268893319) (lf 9371900836136794882072) (lf 10268893319) (lf 10268893319)) (node (lf 7181295691) (lf 14966833214) (lf 7181295691) (lf 7181295691)) (lf 13429734148749317144620) (lf 3408249)) (node (node (lf 57727112224777) (lf 1144006672785031208) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858284177) (lf 104464611000356) (lf 114912858284177) (lf 114912858284177)) (lf 16443547861) (lf 10939220012))) (node (node (node (lf 2483200005) (lf 684626312492679184) (lf 2483200005) (lf 2483200005)) (node (lf 135802505339063) (lf 113263120072776) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007643) (lf 8707718980185845383210) (lf 1007643) (lf 1007643)) (lf 3522833)) (node (node (lf 43431850270727) (lf 756688304577249304) (lf 43431850270727) (lf 43431850270727)) (node (lf 125908377215173) (lf 1144046255204073530) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535) (lf 3457359)) (node (node (lf 118759605084310) (lf 10603675678) (lf 118759605084310) (lf 118759605084310)) (node (lf 13758980293) (lf 140751447679056) (lf 13758980293) (lf 13758980293)) (lf 17114734831) (lf 139651063988259)) (node (node (lf 128104447385737) (lf 13690830892) (lf 128104447385737) (lf 128104447385737)) (node (lf 8855378520966094717072) (lf 134151559610406) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 66528306077753) (lf 13422362659))) (node (node (node (lf 10134560903) (lf 819734300642869264) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023593) (lf 139651802185806) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 1153052360450097232) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 1187857) (lf 112160387203096) (lf 1187857) (lf 1187857)) (node (lf 8486430125394151096454) (lf 116556286296128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129453998121) (lf 3440993)) (node (node (lf 999903581552427150) (lf 927828389891883038) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8781650092566125297862) (lf 17180983304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488510795824) (lf 878288798956634136)) (node (node (lf 59926403964965) (lf 123151745237036) (lf 59926403964965) (lf 59926403964965)) (node (lf 729159) (lf 114361021104176) (lf 729159) (lf 729159)) (lf 17248985325) (lf 17047249022))) (node (node (node (lf 79791760605864921497911300) (lf 131951059927056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35738356211743) (lf 1144014369366425654) (lf 35738356211743) (lf 35738356211743)) (lf 1876163) (lf 3227955)) (node (node (lf 3422740499) (lf 1143997876692008984) (lf 3422740499) (lf 3422740499)) (node (lf 128107132035269) (lf 1080980466855444564) (lf 128107132035269) (lf 128107132035269)) (lf 7315742763) (lf 3342701)) (node (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 11140382740) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014928) (lf 13087522846)) (node (node (lf 1071961176731369638) (lf 116556286296108) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728663) (lf 114361960628286) (lf 1728663) (lf 1728663)) (lf 9445881521099197104318) (lf 112163272884288)))) (node (node (node (node (lf 1597573) (lf 1008919579315667022) (lf 1597573) (lf 1597573)) (node (lf 11289668611578869858322) (lf 16107044922) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101272265) (lf 17181802604) (lf 15101272265) (lf 15101272265)) (lf 3211529)) (node (node (lf 13624270987) (lf 1080943083460100112) (lf 13624270987) (lf 13624270987)) (node (lf 581699) (lf 1144024264971190330) (lf 581699) (lf 581699)) (lf 6778560549) (lf 3375433)) (node (node (lf 10671546503) (lf 1143997876692516888) (lf 10671546503) (lf 10671546503)) (node (lf 8634004080183119200394) (lf 15839420524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175177957) (lf 3506553)) (node (node (lf 101716168335525) (lf 7822338313941447966760) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085556937) (lf 129753378816036) (lf 123709085556937) (lf 123709085556937)) (lf 8121147495) (lf 8053612588))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 13422755912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 137453853360330) (lf 1153035865627951152) (lf 137453853360330) (lf 137453853360330)) (lf 3293461)) (node (node (lf 9961593089371192508422) (lf 819738698689380376) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7822338331541218279556) (lf 1080973869248479296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3375445)) (node (node (lf 3959676955) (lf 113260301500446) (lf 3959676955) (lf 3959676955)) (node (lf 1062963875027697860) (lf 9126969352) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17114718415) (lf 79167790276624)) (node (node (lf 128105521160329) (lf 16107044908) (lf 128105521160329) (lf 128105521160329)) (node (lf 1745107) (lf 101166478721066) (lf 1745107) (lf 1745107)) (lf 13872496543862660726840) (lf 13691805772))) (node (node (node (lf 11208417415) (lf 927820693310373904) (lf 11208417415) (lf 11208417415)) (node (lf 12416630952) (lf 139652204838996) (lf 12416630952) (lf 12416630952)) (lf 1585320401457315920) (lf 3309861)) (node (node (lf 1225023082331250702) (lf 131951596797976) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 44535120437257) (lf 139646433427520) (lf 44535120437257) (lf 44535120437257)) (lf 108807751456828358694338600) (lf 3539297)) (node (node (lf 417827) (lf 918821190502973470) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 9529622542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449) (lf 878301993096364056)) (node (node (lf 11879669903) (lf 918844280247222316) (lf 11879669903) (lf 11879669903)) (node (lf 679959) (lf 17181311024) (lf 679959) (lf 679959)) (lf 140754267570412) (lf 107214598504502))) (node (node (node (lf 92918464454789) (lf 9371765723749927010320) (lf 92918464454789) (lf 92918464454789)) (node (lf 69823216705591) (lf 9371873831031705026614) (lf 69823216705591) (lf 69823216705591)) (lf 1892515) (lf 3359035)) (node (node (lf 1243006692703223812) (lf 954846689523925016) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 128107668971721) (lf 1144046255204139120) (lf 128107668971721) (lf 128107668971721)) (lf 16846266603) (lf 3342703)) (node (node (lf 10847144912192639614982) (lf 112161460944936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395921) (lf 12751192084) (lf 53331750395921) (lf 53331750395921)) (lf 1990771) (lf 107212987432990)) (node (node (lf 1450033) (lf 139646433427500) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 17181425726) (lf 2023575) (lf 2023575)) (lf 17249067233) (lf 139651063988288)))) (node (node (node (node (lf 1597575) (lf 1080987068958376032) (lf 1597575) (lf 1597575)) (node (lf 133052920774802) (lf 13690830912) (lf 133052920774802) (lf 133052920774802)) (node (lf 761931) (lf 7010528450110397169700) (lf 761931) (lf 761931)) (lf 3162383)) (node (node (lf 1187973) (lf 711652307900809240) (lf 1187973) (lf 1187973)) (node (lf 1613893) (lf 1008919572671742010) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3375437)) (node (node (lf 31337759285257) (lf 819741997224263710) (lf 31337759285257) (lf 31337759285257)) (node (lf 59929625468997) (lf 2097235) (lf 59929625468997) (lf 59929625468997)) (lf 69826572574827) (lf 3416479)) (node (node (lf 128104984289447) (lf 9371900844932887904296) (lf 128104984289447) (lf 128104984289447)) (node (lf 123709085556881) (lf 93469628776486) (lf 123709085556881) (lf 123709085556881)) (lf 8523800631) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 7600770206279531741200) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1153052358839484472) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 113810124972175) (lf 927825091356885016) (lf 113810124972175) (lf 113810124972175)) (node (lf 1630279) (lf 1008918473160097856) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3424599)) (node (node (lf 10551960965571011592206) (lf 10604183582) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100949364644900102929465414) (lf 96766150443016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946257) (lf 878301992559493136)) (node (node (lf 32438613270539) (lf 918834384642424876) (lf 32438613270539) (lf 32438613270539)) (node (lf 1744981) (lf 129753781469226) (lf 1744981) (lf 1744981)) (lf 2089211) (lf 15033983072))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416516248) (lf 16107110512) (lf 12416516248) (lf 12416516248)) (lf 140752589668560) (lf 3309863)) (node (node (lf 11879456911) (lf 8264961083723387158552) (lf 11879456911) (lf 11879456911)) (node (lf 99135164195684672269221896) (lf 8855446071655795523656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388457) (lf 3178857)) (node (node (lf 1466531) (lf 86869472182302) (lf 1466531) (lf 1466531)) (node (lf 62127843434573) (lf 97866064740366) (lf 62127843434573) (lf 62127843434573)) (lf 141303419347177) (lf 900827138058944536)) (node (node (lf 16040468647) (lf 1144024264971190316) (lf 16040468647) (lf 16040468647)) (node (lf 974871) (lf 17181327410) (lf 974871) (lf 974871)) (lf 14093884496544365527102) (lf 112163272884282))) (node (node (node (lf 110511187435657) (lf 79172890738704) (lf 110511187435657) (lf 110511187435657)) (node (lf 17114325175) (lf 9371954895824997842998) (lf 17114325175) (lf 17114325175)) (lf 1990819) (lf 3440961)) (node (node (lf 1237015) (lf 7600959361861928157208) (lf 1237015) (lf 1237015)) (node (lf 8560262142083443769540) (lf 14161313828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787) (lf 3482023)) (node (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 15838576660) (lf 62127843385361) (lf 62127843385361)) (lf 2007157) (lf 1008913529518686238)) (node (node (lf 35737416605713) (lf 113261912113206) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385289) (lf 134153572876356) (lf 5973385289) (lf 5973385289)) (lf 3162371) (lf 1008916278633300040)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144046259834699888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104703966975552176150) (lf 16107044928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007699) (lf 8707718976887310499876) (lf 1007699) (lf 1007699)) (lf 3326223)) (node (node (lf 1171471) (lf 8855148807692109463576) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 116556286296122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3539277)) (node (node (lf 101715094462601) (lf 1080950779504066590) (lf 101715094462601) (lf 101715094462601)) (node (lf 12249124504285802504266) (lf 140752454975524) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 13503584177088541573198) (lf 3441023)) (node (node (lf 97318121808009) (lf 12214255660) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178546321) (lf 107763280150566) (lf 132505178546321) (lf 132505178546321)) (lf 17114783927) (lf 524323))) (node (node (node (lf 4764803079) (lf 756683906530738192) (lf 4764803079) (lf 4764803079)) (node (lf 31339772715033) (lf 116562057658446) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 1153049061109858372) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 13892706443) (lf 100065759117336) (lf 13892706443) (lf 13892706443)) (node (lf 98531217785703672605851654) (lf 1080977167783411776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454227529) (lf 3490139)) (node (node (lf 86441664369572064459407374) (lf 819742001653530654) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100949364644899552838074382) (lf 114358336749576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129722695761) (lf 1008913528579162128)) (node (node (lf 10994736881380117200906) (lf 1144014369366392876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098997070630109380) (lf 97868346441776) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17249034477) (lf 16107724912))) (node (node (node (lf 40134926016521) (lf 112159850332176) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564735) (lf 918834384642457654) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3309867)) (node (node (lf 14027202705) (lf 927825091356999704) (lf 14027202705) (lf 14027202705)) (node (lf 110514274869385) (lf 8855446074954330406990) (lf 110514274869385) (lf 110514274869385)) (lf 1049465172316979368) (lf 3457387)) (node (node (lf 92370051022980) (lf 9372026940224896368670) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535523123217) (lf 134149948997646) (lf 44535523123217) (lf 44535523123217)) (lf 141303419314385) (lf 1144021517937393688)) (node (node (lf 12819193999) (lf 1144026463994478636) (lf 12819193999) (lf 12819193999)) (node (lf 1777863) (lf 127555697705016) (lf 1777863) (lf 1777863)) (lf 141304358887615) (lf 131954482479162))) (node (node (node (lf 7379382255801213173892) (lf 1080943082922835984) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1441187619047669808) (lf 113254932676666) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852597349) (lf 3547567)) (node (node (lf 3691241495) (lf 9371864807339775852568) (lf 3691241495) (lf 3691241495)) (node (lf 8560262142083443769480) (lf 14161412144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722662989) (lf 3309941)) (node (node (lf 57728185999399) (lf 819747495453573160) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085573325) (lf 93469494558756) (lf 123709085573325) (lf 123709085573325)) (lf 13724918087124272316500) (lf 900827139132686376)) (node (node (lf 62126769446953) (lf 12214796342) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 134154378182736) (lf 8120967257) (lf 8120967257)) (lf 3285391) (lf 109964249989192))))) (node (node (node (node (node (lf 1106053) (lf 1080976073842098252) (lf 1106053) (lf 1106053)) (node (lf 132503030800529) (lf 13825065018) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272277) (lf 17181769832) (lf 15101272277) (lf 15101272277)) (lf 3514795)) (node (node (lf 1171595) (lf 7822347307946563190800) (lf 1171595) (lf 1171595)) (node (lf 175926222979120) (lf 927851479636181050) (lf 175926222979120) (lf 175926222979120)) (lf 7315693605) (lf 3293509)) (node (node (lf 12282175639) (lf 1008889887468552216) (lf 12282175639) (lf 12282175639)) (node (lf 13893214411) (lf 14161576004) (lf 13893214411) (lf 13893214411)) (lf 110016382146554406048989228) (lf 3424633)) (node (node (lf 57727649128457) (lf 900812289283194920) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353743) (lf 107763145932836) (lf 132506252353743) (lf 132506252353743)) (lf 134706416615636) (lf 13086703660))) (node (node (node (lf 4630683653) (lf 7379382255796850196496) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 8707691961886615994416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178773)) (node (node (lf 43432789811215) (lf 7527028270378879615000) (lf 43432789811215) (lf 43432789811215)) (node (lf 117111478853765) (lf 139646433427514) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719) (lf 3490127)) (node (node (lf 972878684850667656) (lf 10603724830) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 130306155323589) (lf 1062977069569114216) (lf 130306155323589) (lf 130306155323589)) (lf 16175194319) (lf 878285499884830736)) (node (node (lf 101716705222793) (lf 13825065004) (lf 101716705222793) (lf 101716705222793)) (node (lf 8855446076609906966672) (lf 17181229094) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13872496543863466164312) (lf 13422362691))) (node (node (node (lf 11208302727) (lf 79168729874448) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023577) (lf 123159530176596) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600517712) (lf 1153051262549065832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 26939175854089) (lf 113259898847256) (lf 26939175854089) (lf 26939175854089)) (node (lf 1646665) (lf 1144037459110920256) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3473761)) (node (node (lf 303139) (lf 1080950779504181278) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 1153018270757289992) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312605488242360368) (lf 878294296514854936)) (node (node (lf 59926672416805) (lf 131948912001068) (lf 59926672416805) (lf 59926672416805)) (node (lf 974937) (lf 127555160834096) (lf 974937) (lf 974937)) (lf 2105589) (lf 900827140072210486))) (node (node (node (lf 79791760605869319544422404) (lf 9664659472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 69823350956087) (lf 1144014369366474806) (lf 69823350956087) (lf 69823350956087)) (lf 1876131) (lf 3326259)) (node (node (lf 115460667523219) (lf 900803493190172696) (lf 115460667523219) (lf 115460667523219)) (node (lf 114912455598217) (lf 9372026969911710318676) (lf 114912455598217) (lf 114912455598217)) (lf 7449960491) (lf 3162479)) (node (node (lf 10846928731713944436742) (lf 11274764328) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62127843418185) (lf 11408850964) (lf 62127843418185) (lf 62127843418185)) (lf 9445818464107210014896) (lf 819744752982736926)) (node (node (lf 1071953479747289230) (lf 1144037459110920236) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1826967) (lf 127556100358206) (lf 1826967) (lf 1826967)) (lf 9445881518900173848766) (lf 116561319460928)))) (node (node (node (node (lf 1138823) (lf 1080980471888609364) (lf 1138823) (lf 1138823)) (node (lf 11289920813158002606098) (lf 983098) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272217) (lf 17181818990) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 13624500363) (lf 9372026932528314974224) (lf 13624500363) (lf 13624500363)) (node (lf 1614019) (lf 1080976068271767610) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 3408201)) (node (node (lf 12282224791) (lf 92369580261406) (lf 12282224791) (lf 12282224791)) (node (lf 1679437) (lf 15839518828) (lf 1679437) (lf 1679437)) (lf 16175177933) (lf 3539321)) (node (node (lf 92919941079177) (lf 8265060171711282511912) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178579145) (lf 130852890460196) (lf 132505178579145) (lf 132505178579145)) (lf 8121147447) (lf 13087211564))) (node (node (node (lf 13221568645) (lf 6715326490739862650896) (lf 13221568645) (lf 13221568645)) (node (lf 9076626847213796245654) (lf 139651399532616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 8707908134668730171440) (lf 6510321749) (lf 6510321749)) (lf 3326229)) (node (node (lf 87420906365063) (lf 83566776385560) (lf 87420906365063) (lf 87420906365063)) (node (lf 8412634141899923931268) (lf 109959216431168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 3391829)) (node (node (lf 3959644179) (lf 116558836432926) (lf 3959644179) (lf 3959644179)) (node (lf 1695823) (lf 90169080578056) (lf 1695823) (lf 1695823)) (lf 9372026984762366017742) (lf 79169333854224)) (node (node (lf 8560081976655523119240) (lf 983084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 107763548586026) (lf 1728707) (lf 1728707)) (lf 13872496542763149099064) (lf 13826023502))) (node (node (node (lf 13356032135) (lf 1080943082922672144) (lf 13356032135) (lf 13356032135)) (node (lf 12416630936) (lf 131956428636256) (lf 12416630936) (lf 12416630936)) (lf 1153045214564909264) (lf 3326245)) (node (node (lf 10035389090457605750792) (lf 10201530392) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 57729259970569) (lf 9371873840927309676616) (lf 57729259970569) (lf 57729259970569)) (lf 108807751488355205487591464) (lf 3162467)) (node (node (lf 1351843) (lf 927828389891932190) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 90169483231246) (lf 1712209) (lf 1712209)) (lf 132507192074417) (lf 107212584730648)) (node (node (lf 16040468651) (lf 927851479636181036) (lf 16040468651) (lf 16040468651)) (node (lf 778263) (lf 127555295051826) (lf 778263) (lf 778263)) (lf 2089087) (lf 1144021519950659638))) (node (node (node (lf 92919001325701) (lf 79169132642320) (lf 92919001325701) (lf 92919001325701)) (node (lf 69823216705567) (lf 8265096208204882935862) (lf 69823216705567) (lf 69823216705567)) (lf 1925315) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 1080947480969347096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 119311039013001) (lf 14161084424) (lf 119311039013001) (lf 119311039013001)) (lf 15906726091) (lf 3375473)) (node (node (lf 12282306727) (lf 113260972589096) (lf 12282306727) (lf 12282306727)) (node (lf 62127843418129) (lf 13153894420) (lf 62127843418129) (lf 62127843418129)) (lf 7852679219) (lf 900827138461597726)) (node (node (lf 35737416605737) (lf 12214288438) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002143725928598) (lf 114362363281476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358904033) (lf 918844288233209928)))) (node (node (node (node (lf 1204363) (lf 123158389522528) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 13825065024) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 6789194542823244169252) (lf 1007709) (lf 1007709)) (lf 3211535)) (node (node (lf 1679505) (lf 711652308303462424) (lf 1679505) (lf 1679505)) (node (lf 46734412161093) (lf 1080977167783411770) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3391821)) (node (node (lf 10330573011789929414664) (lf 86865311268894) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100344827939109294114947140) (lf 2097363) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826572574799) (lf 3359103)) (node (node (lf 128105521160359) (lf 8855446054063609479208) (lf 128105521160359) (lf 128105521160359)) (node (lf 132505178579089) (lf 96768163708966) (lf 132505178579089) (lf 132505178579089)) (lf 17114783987) (lf 13087719478))) (node (node (node (lf 1105927) (lf 8855148803294062952464) (lf 1105927) (lf 1105927)) (node (lf 35737953558569) (lf 131955086458956) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 1153035866567475262) (lf 778319) (lf 778319)) (lf 3473689)) (node (node (lf 13892722831) (lf 1080947480969183256) (lf 13892722831) (lf 13892722831)) (node (lf 5302198343) (lf 1080976068271767616) (lf 5302198343) (lf 5302198343)) (lf 66528037642343) (lf 3490135)) (node (node (lf 10551960982613777399830) (lf 139648580960286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100948774286038799349235726) (lf 101164197019656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856913489) (lf 107212047859728)) (node (node (lf 58827831877675) (lf 927841584031383596) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135043605) (lf 130853293113386) (lf 64327135043605) (lf 64327135043605)) (lf 2056435) (lf 16107044899))) (node (node (node (lf 40133852209157) (lf 9664151568) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638576115755) (lf 139654083887216) (lf 34638576115755) (lf 34638576115755)) (lf 843877) (lf 3326247)) (node (node (lf 114908697059465) (lf 83567179153432) (lf 114908697059465) (lf 114908697059465)) (node (lf 99135754527527676485877768) (lf 1144024264971583560) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789159081) (lf 3211625)) (node (node (lf 1351717) (lf 1144001175226941470) (lf 1351717) (lf 1351717)) (node (lf 44535523155985) (lf 104463134605326) (lf 44535523155985) (lf 44535523155985)) (lf 132507057856721) (lf 918841536568459288)) (node (node (lf 12819243151) (lf 927853678659469356) (lf 12819243151) (lf 12819243151)) (node (lf 103367511432038938879508502) (lf 104465953177656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884494345342271550) (lf 116561319460922))) (node (node (node (lf 110512261177481) (lf 900799095143661584) (lf 110512261177481) (lf 110512261177481)) (node (lf 140200551833759) (lf 1144014369366933558) (lf 140200551833759) (lf 140200551833759)) (lf 8929278100447367282850) (lf 3473729)) (node (node (lf 2080579607) (lf 7822320290746845429784) (lf 2080579607) (lf 2080579607)) (node (lf 7969930299079227113608) (lf 14966620196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187) (lf 3506545)) (node (node (lf 22542605918217) (lf 11275272232) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 15972810772) (lf 62128917192721) (lf 62128917192721)) (lf 66528306159701) (lf 1080971123556745246)) (node (node (lf 62126769446957) (lf 116560447045686) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901717) (lf 17181474884) (lf 8120901717) (lf 8120901717)) (lf 3187075) (lf 1008916274136809539)))) (node (node (node (node (lf 1409359877) (lf 139651063988344) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407757334) (lf 983104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679963) (lf 6789194546121779052586) (lf 679963) (lf 679963)) (lf 3375377)) (node (node (lf 17043571204107) (lf 711652312061558808) (lf 17043571204107) (lf 17043571204107)) (node (lf 97926681115941660810297348) (lf 1144030862041055290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3359055)) (node (node (lf 119309428007049) (lf 86869472018462) (lf 119309428007049) (lf 119309428007049)) (node (lf 12249124504285802504260) (lf 140752455024682) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 140203907735787) (lf 3473791)) (node (node (lf 128104984289445) (lf 475180) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353681) (lf 114360350015526) (lf 132506252353681) (lf 132506252353681)) (lf 16577781943) (lf 1335360))) (node (node (node (lf 2617368583) (lf 7822176171160722800656) (lf 2617368583) (lf 2617368583)) (node (lf 66524279136297) (lf 123159127523406) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 8707908152260916215888) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 10671480967) (lf 10201022488) (lf 10671480967) (lf 10671480967)) (node (lf 13893181639) (lf 113257751363648) (lf 13893181639) (lf 13893181639)) (lf 66527500738633) (lf 3318163)) (node (node (lf 122056462221454) (lf 9371765731446508404766) (lf 122056462221454) (lf 122056462221454)) (node (lf 131405666967755) (lf 127552476479496) (lf 131405666967755) (lf 131405666967755)) (lf 62129722695729) (lf 1080971122617221136)) (node (node (lf 128654337392778) (lf 109955995090988) (lf 128654337392778) (lf 128654337392778)) (node (lf 118761551708356) (lf 101166881374256) (lf 118761551708356) (lf 118761551708356)) (lf 2105595) (lf 1335416))) (node (node (node (lf 40134926082057) (lf 113259361976336) (lf 40134926082057) (lf 40134926082057)) (node (lf 35738356244535) (lf 954863182198292534) (lf 35738356244535) (lf 35738356244535)) (lf 1892581) (lf 3326251)) (node (node (lf 936845489248256136) (lf 954846689523875864) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 128107132035271) (lf 9371954909019137376334) (lf 128107132035271) (lf 128107132035271)) (lf 1080992019110232232) (lf 3178861)) (node (node (lf 125355601207458) (lf 1144001175227400222) (lf 125355601207458) (lf 125355601207458)) (node (lf 62128917192783) (lf 8560081961807954444302) (lf 62128917192783) (lf 62128917192783)) (lf 141303419314353) (lf 878294296917508126)) (node (node (lf 16040386703) (lf 1080977167783411756) (lf 16040386703) (lf 16040386703)) (node (lf 2023641) (lf 129754720993336) (lf 2023641) (lf 2023641)) (lf 140204578889919) (lf 13087211578))) (node (node (node (lf 7379454313395251101828) (lf 79172890787856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1441187619047669808) (lf 123151745286202) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047258181) (lf 3178821)) (node (node (lf 84022336846697872777953286) (lf 8855364980474223640600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8560262142083443753096) (lf 14966718512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129722466349) (lf 3342709)) (node (node (lf 57727112241161) (lf 8264961092519480180776) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595533) (lf 96768029491236) (lf 132505178595533) (lf 132505178595533)) (lf 1675403390463279188) (lf 1008913530189774888)) (node (node (lf 62126769446929) (lf 139650191573046) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288921) (lf 17181573200) (lf 6510288921) (lf 6510288921)) (lf 3293443) (lf 1144024269602144328))))) (node (node (node (node (node (lf 1138821) (lf 112163273244748) (lf 1138821) (lf 1138821)) (node (lf 131953274978448) (lf 14227767354) (lf 131953274978448) (lf 131953274978448)) (node (lf 14564368585) (lf 130857722298476) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 1400971) (lf 8855391997673941401616) (lf 1400971) (lf 1400971)) (node (lf 1597507) (lf 1008916274136809530) (lf 1597507) (lf 1597507)) (lf 7852564549) (lf 3342661)) (node (node (lf 10671546515) (lf 9371954879332323426328) (lf 10671546515) (lf 10671546515)) (node (lf 15772278987) (lf 14161674320) (lf 15772278987) (lf 15772278987)) (lf 13429734148749316948012) (lf 3449251)) (node (node (lf 57728185999369) (lf 927833887450071080) (lf 57728185999369) (lf 57728185999369)) (node (lf 123709085573265) (lf 114360215797796) (lf 123709085573265) (lf 123709085573265)) (lf 2023543) (lf 123158389325868))) (node (node (node (lf 4630814725) (lf 7600743184681767469072) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 1153022671488221232) (lf 1728715) (lf 1728715)) (lf 3195157)) (node (node (lf 43432789794827) (lf 8855193843688383250456) (lf 43432789794827) (lf 43432789794827)) (node (lf 125908377247941) (lf 918844280247222336) (lf 125908377247941) (lf 125908377247941)) (lf 6912794663) (lf 3539279)) (node (node (lf 972878684850667656) (lf 109961766567966) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 14027432133) (lf 1071986467847127148) (lf 14027432133) (lf 14027432133)) (lf 17114718443) (lf 878288798419763216)) (node (node (lf 128105521225897) (lf 14227767340) (lf 128105521225897) (lf 128105521225897)) (node (lf 8855446076609906933904) (lf 96768432144426) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13872496543863466164280) (lf 13423370312))) (node (node (node (lf 13355786375) (lf 900799095143497744) (lf 13355786375) (lf 13355786375)) (node (lf 66524279021593) (lf 131955623329876) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348696) (lf 1153052362060709992) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227941)) (node (node (lf 44531361898505) (lf 116558433779736) (lf 44531361898505) (lf 44531361898505)) (node (lf 57729259986953) (lf 131949449314368) (lf 57729259986953) (lf 57729259986953)) (lf 108807751488355205487820840) (lf 3490145)) (node (node (lf 319523) (lf 1144001175226892318) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 7674728314962298044424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312604388730732592) (lf 10939990040)) (node (node (lf 11879669927) (lf 8053538860) (lf 11879669927) (lf 11879669927)) (node (lf 729111) (lf 129754184122416) (lf 729111) (lf 729111)) (lf 2105581) (lf 1008906383028650038))) (node (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (node (lf 69823350956063) (lf 8265042165009354391606) (lf 69823350956063) (lf 69823350956063)) (lf 1925351) (lf 3359031)) (node (node (lf 46730922074131) (lf 918817891968090136) (lf 46730922074131) (lf 46730922074131)) (node (lf 128107668906181) (lf 1144030862041350228) (lf 128107668906181) (lf 128107668906181)) (lf 109412288176133265261412394) (lf 3211631)) (node (node (lf 10847144912192706764834) (lf 11274813480) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535388905489) (lf 11811553300) (lf 44535388905489) (lf 44535388905489)) (lf 8892402629997261095088) (lf 878301993499017246)) (node (node (lf 1071961176731336846) (lf 131949449314348) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023623) (lf 129755123646526) (lf 2023623) (lf 2023623)) (lf 9408965512754617893054) (lf 123158389325888)))) (node (node (node (node (lf 1204359) (lf 116561319755860) (lf 1204359) (lf 1204359)) (node (lf 11289920815357025861650) (lf 17046683706) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564270233) (lf 17181868148) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 1187979) (lf 711652306961285144) (lf 1187979) (lf 1187979)) (node (lf 1630403) (lf 1144026463994478650) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3424585)) (node (node (lf 12282159239) (lf 756691602709479454) (lf 12282159239) (lf 12282159239)) (node (lf 59928551710789) (lf 16376291444) (lf 59928551710789) (lf 59928551710789)) (lf 1080994218402152652) (lf 3187075)) (node (node (lf 101716705222823) (lf 9371864816135868874792) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912724066449) (lf 134151425392676) (lf 114912724066449) (lf 114912724066449)) (lf 8523800691) (lf 139648916504620))) (node (node (node (lf 1351813) (lf 711647910256951312) (lf 1351813) (lf 1351813)) (node (lf 9076653869361651826838) (lf 113263388508236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1153035865762168882) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 9731956871) (lf 900803493190008856) (lf 9731956871) (lf 9731956871)) (node (lf 8412670170696942895236) (lf 927853678659469376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3473749)) (node (node (lf 3959644171) (lf 123155906297886) (lf 3959644171) (lf 3959644171)) (node (lf 61028331806735) (lf 91268592222216) (lf 61028331806735) (lf 61028331806735)) (lf 1974385) (lf 10939924496)) (node (node (lf 8560118009301034123400) (lf 17046683692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1990867) (lf 114360618450986) (lf 1990867) (lf 1990867)) (lf 2056315) (lf 14228414548))) (node (node (node (lf 7305658333200028598407) (lf 79172890624016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717040758936) (lf 15033368672) (lf 101717040758936) (lf 101717040758936)) (lf 123709958062288) (lf 3162407)) (node (node (lf 1225023082331250696) (lf 139648178307096) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 57729796874249) (lf 8265096218100487585864) (lf 57729796874249) (lf 57729796874249)) (lf 108807751488355205353373736) (lf 3195235)) (node (node (lf 1368227) (lf 954849988058808350) (lf 1368227) (lf 1368227)) (node (lf 44535523156041) (lf 91268994875406) (lf 44535523156041) (lf 44535523156041)) (lf 141303419363505) (lf 89620398735384)) (node (node (lf 12819243175) (lf 1080973869248479276) (lf 12819243175) (lf 12819243175)) (node (lf 974919) (lf 129754318340146) (lf 974919) (lf 974919)) (lf 14093884496544902529118) (lf 13086752826))) (node (node (node (lf 110511187370117) (lf 954842291477364752) (lf 110511187370117) (lf 110511187370117)) (node (lf 69823216672799) (lf 8855446061760190873654) (lf 69823216672799) (lf 69823216672799)) (lf 1925283) (lf 3375425)) (node (node (lf 1243039678052057092) (lf 83570937298968) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 128107132035209) (lf 1728532) (lf 128107132035209) (lf 128107132035209)) (lf 16846282987) (lf 3441009)) (node (node (lf 12282290311) (lf 116559507521576) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192777) (lf 13959299092) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515) (lf 918841536971112478)) (node (node (lf 26941055115281) (lf 12214337590) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777753) (lf 127556503011396) (lf 1777753) (lf 1777753)) (lf 17248952545) (lf 954873085252239432)))) (node (node (node (node (lf 1597579) (lf 1144037463741677664) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 14227767360) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 7010555471708161441828) (lf 761883) (lf 761883)) (lf 3244303)) (node (node (lf 1679493) (lf 7379409281792660979736) (lf 1679493) (lf 1679493)) (node (lf 42336097181701) (lf 1144027563506122810) (lf 42336097181701) (lf 42336097181701)) (lf 15906676933) (lf 3457357)) (node (node (lf 10330573028832560988180) (lf 900806791724892190) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12249052440094493458500) (lf 2097247) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 13503584177088541573222) (lf 3383707)) (node (node (lf 128104447402121) (lf 9371954888128416448552) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353737) (lf 97867675353126) (lf 132506252353737) (lf 132506252353737)) (lf 16577880247) (lf 1335354))) (node (node (node (lf 1006706695) (lf 711647914015047696) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558553) (lf 13691191372) (lf 35737953558553) (lf 35737953558553)) (node (lf 1040479) (lf 8707800059272789360708) (lf 1040479) (lf 1040479)) (lf 3490073)) (node (node (lf 10671480971) (lf 83570937135128) (lf 10671480971) (lf 10671480971)) (node (lf 6912860231) (lf 112158239719488) (lf 6912860231) (lf 6912860231)) (lf 66527500755017) (lf 3539287)) (node (node (lf 10551960982613777399822) (lf 819741997492781086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929465358) (lf 104462731952136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913457) (lf 900827137522073616)) (node (node (lf 10994736881380184383522) (lf 1008906378532012076) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 102762974726248130400632900) (lf 134151828045866) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427) (lf 16107462768))) (node (node (node (lf 22541666230281) (lf 9664200720) (lf 22541666230281) (lf 22541666230281)) (node (lf 11585104751532957909018) (lf 17046683768) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 942183) (lf 3162411)) (node (node (lf 11879456905) (lf 900803493190123544) (lf 11879456905) (lf 11879456905)) (node (lf 99135754527527676485861384) (lf 9372026965513663807564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080992019110461640) (lf 3309929)) (node (node (lf 10773348921001831055364) (lf 9371846796239801221150) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750412361) (lf 127552879132686) (lf 53331750412361) (lf 53331750412361)) (lf 132507057856689) (lf 1080971123154092056)) (node (node (lf 16040583345) (lf 1080976068271767596) (lf 16040583345) (lf 16040583345)) (node (lf 1777875) (lf 107764488110136) (lf 1777875) (lf 1777875)) (lf 115457101795695841518534718) (lf 123156241842234))) (node (node (node (lf 110512261243017) (lf 918813493921579024) (lf 110512261243017) (lf 110512261243017)) (node (lf 17114325151) (lf 109955995140154) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3506497)) (node (node (lf 3691192343) (lf 9371846792941266337816) (lf 3691192343) (lf 3691192343)) (node (lf 8560226109437932765320) (lf 14161362986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613) (lf 3195253)) (node (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901283135817486237712) (lf 2097172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 66528306045013) (lf 107212987891742)) (node (node (lf 62125695672337) (lf 123157516910646) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973385241) (lf 127557308317776) (lf 5973385241) (lf 5973385241)) (lf 3195139) (lf 1008916280780783688)))) (node (node (node (node (lf 2483101701) (lf 684626311150501904) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957927) (lf 17046683712) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007691) (lf 7010555475006696325162) (lf 1007691) (lf 1007691)) (lf 3457297)) (node (node (lf 43431850270731) (lf 9371657641756916432920) (lf 43431850270731) (lf 43431850270731)) (node (lf 97926681115943859833552900) (lf 1080987063388209210) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3408207)) (node (node (lf 101165338640520) (lf 1144001175226777630) (lf 101165338640520) (lf 101165338640520)) (node (lf 130306155323595) (lf 1062965522348212272) (lf 130306155323595) (lf 130306155323595)) (lf 140203907735783) (lf 3506559)) (node (node (lf 101716168319113) (lf 524332) (lf 101716168319113) (lf 101716168319113)) (node (lf 8855446076609906966728) (lf 129753513033766) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1144050111280365750) (lf 548928))) (node (node (node (lf 4765048839) (lf 8855193839290336739344) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136281) (lf 131955220676686) (lf 66524279136281) (lf 66524279136281)) (node (lf 2089183) (lf 8781695128555888640080) (lf 2089183) (lf 2089183)) (lf 3473695)) (node (node (lf 13892837519) (lf 10201071640) (lf 13892837519) (lf 13892837519)) (node (lf 13490512007) (lf 1144027563506122816) (lf 13490512007) (lf 13490512007)) (lf 66528037642313) (lf 3375457)) (node (node (lf 122058542669974) (lf 86865714036766) (lf 122058542669974) (lf 122058542669974)) (node (lf 114912858300559) (lf 129751499767816) (lf 114912858300559) (lf 114912858300559)) (lf 62129454063665) (lf 107212048367632)) (node (node (lf 26941055131685) (lf 112155286781996) (lf 26941055131685) (lf 26941055131685)) (node (lf 134154915848402) (lf 104465416306736) (lf 134154915848402) (lf 134154915848402)) (lf 2056437) (lf 1597560))) (node (node (node (lf 79790579942186610048679940) (lf 116557896908816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35738356244511) (lf 1008906378532044854) (lf 35738356244511) (lf 35738356244511)) (lf 1925349) (lf 3162419)) (node (node (lf 1204243) (lf 1008889885857628184) (lf 1204243) (lf 1204243)) (node (lf 114912455614601) (lf 1080977168320561230) (lf 114912455614601) (lf 114912455614601)) (lf 1080992018976014504) (lf 3195245)) (node (node (lf 1026913085091496068) (lf 11274649640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 53331750412305) (lf 1153022669206519822) (lf 53331750412305) (lf 53331750412305)) (lf 132506789224625) (lf 107212987269150)) (node (node (lf 16040583311) (lf 113257751363628) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 130854232637496) (lf 1777815) (lf 1777815)) (lf 9445881521099734106334) (lf 139648916504634))) (node (node (node (lf 7379454317793767399558) (lf 7822320286348798918672) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 175926223028280) (lf 131948912050234) (lf 175926223028280) (lf 175926223028280)) (lf 7047258149) (lf 3195205)) (node (node (lf 10268893331) (lf 9371873814539030609944) (lf 10268893331) (lf 10268893331)) (node (lf 1663051) (lf 14161477688) (lf 1663051) (lf 1663051)) (lf 59930162339885) (lf 3252619)) (node (node (lf 31338833158153) (lf 918826688061063208) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085573321) (lf 97867541135396) (lf 123709085573321) (lf 123709085573321)) (lf 1675405039932047444) (lf 107213658980392)) (node (node (lf 11879653521) (lf 524346) (lf 11879653521) (lf 11879653521)) (node (lf 8120901705) (lf 129757942218856) (lf 8120901705) (lf 8120901705)) (lf 3318163) (lf 954875282128011340))))))
set_option maxRecDepth 524288 in
private def p21447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x348a68ac43f0a42177c1f380b51a2935fe11e8d7d8b1a16aa65ec44104ea32f26bdc441081a11426a0c4391a8118ee21c82830cde19cc38b87070c761c1409a8d7987a616aa6bbc243050535d626084c5139d35ce15a82d48457151c38287070ddd06161338589048610e407a8403030a08aa2fec0030d7a17f266fc43919bd35c607a81169adf015c08c4c4d887209bc6264d6d823e35ae0908105049535a61f481209ab331dc31a467b8b5614546ac87088c4719ec311469d8e2e1a726b3c1fb03f221326b2c5ef1a59356e21f8d5a9ac718cc3394d078756341a65fc3ab197d358626283ff00b60ad41ad82d49abf1b2c6aec6790509356e2f485230bc535662a28d578de61bc267bc50d0b950eee21585cb19ee143418542a385460eea6aac66f0505061638b866f0e0218c414185ab030a04626a9c38105f9342e21c8d0a9aa3097c07a827f198a335a6a7c26d025310dc0944d4d9a7216a266ec43719b9352e25f82d49a930c1421541dd83ba094c117422b8c761c5409a84230ba108a611483eb0455344e68985a4825304a409a4d47820a10240914d45897e15126a1c58904c233726a0c1351a7f33141414d3d99860a0269dc073099d34e626687029a6f110409e80d50241323e1d58c8e9a6b0ea414a83b69a6700a404c46678e2e199a293c5270b2934c667387008d631c5c35883d48b2b16542cc847499c3108c6704d2f8ae616a2696c43b072e102c22646798cf619e2695c24b17c134a638e86a38de61a8a693c05902313496219858d0b6209ac2e88ce9088d348e1ce84529a4317ac2284d1f87fe347625f85aa9a3710ec68b4d199892006a68bc10d04e204fa68ac3890691344e1e782d49a230e442264cf78a1216dc2e546c78cde19dc38b86c90c761b1c67b813499bf337c07a86cb026a190e33d86429a1f0e4c22746698e0e19a2686c6c30c671c1c3194cd38e2e334a685ccc70269342633786770e2e1b2431d86c7026a105c2234cf384ca336e66d8ce49987330c38a4cd599e618ea320c64119aa0a021dfc3ab077d341e15083ba9a0b03ec66b4d03821a04fa680c3ab077533fe36486c699fb03d466b4081857e0fb203fc07f000a020267dc43f04ee178267cc5110a8933de1e384468a53149c294847499eb148c2ef451d8a3a147c23a4cf1886e33c2679c7170d7d334e21b8cd299e3111c35f871719a718ec38a8cd2815b042c0564cef98a233b613f8ceb8d8e335636486768d5b33543564ce98d7e339e38b871499cb10dc2c982650ba1338e35f8c5099c310dc2c9826f0ba1337e1fe844699bb174466dc7150e2e3366337827e99af10e412f812b02691a36389868c99ab1c4c38c4cd3826a0f4c2e84cd18202048a667c4a90bbd333605280cc99971b243204cc98d8e1b243854cc784fe331631d8cc38e2e19ba645c43b1915330620383bc997f0a841de44b1848a100c08c44af896212bc1f64cbd8b361782026c14f0962013265dc70b0c6f1b2431b4cb9891a1362054c08301510b6624882d909b532de246850e993f054464f41b7828a09540e181b682af05140ab4cb5842a092a659c557091a12b40c984d89963139404181b8995f195c3224cad82a615bc10846858d7a1a12655c64f0c8932a6191842a994f0a241da829c994b097c12e89208dfb101c1f6404d809a05c2301c6030df9328e249862a9943124c0b045f38be6000a2fbc5f70005327e04381bc993b170462446f78dee1c4436a42b1851a0ca4158465f8512121c1da829e8c731c3c32f46078c0e18e237dc57d01de17fe2ff86fa8cc7198c37f865882bf05340af4c9b851a0ac264cc289053e15f437cc6830bf71ba437c45f581c215b40a5867d0d0617d42fd865f0c521be4106857b047e03b264bc14d005e057a64ac45b0ca21c4436746e38c061b8a327c70f0c9d06de27181b689d713ac276842a82b70534017815a82c305340b0462b829a18aa649c14d093a18ae017816080670a34019849f0559059e0a381668bff17fc315415d829a124c0ae46578e1e195a648c6510cc31c443304c8f880e0efa340c6ff0d01323601781990c8f05340ad44f58dfe191a0acc48500460562046c4f5011a06f2645c405089d32260a4803d02d1321e30e8c858e2e18ea641c4970b9532061ea863d0e0e1aca468c23d048e234261ec365097e30f263fc865119a016451549618072128c0b444c392c2130c4e84c7d8b1216ac63dc28318f31c14383867298ef1bcc3484c758876102c1cc844e98e7249c49984bf126102b6056813c89bf156c26ec4df08ba1372635c43b075610141f642fd887a31aa16cc2e705b20fb217bc2fd07b60bda278c14d093e0582277c4f109de10aa638c307085613bc1a544cf881e049a266c7130d5911562678455099931be180831686130c241a546a5970a06645e045dd887e0fb42ee842a8c0b181435243cd87a60f342e84c6d887a0af41828379068931ae15e834898d30af421d837f0689319e21d838b08993196182832a98c718ec38b863098c310e409585b1026e04a62e886410d921c7a08fc12907be047a62fc4a109ca146262ec48f09ad316e03b82f898b31efc3de847498af100c11f85a898ab098c6264c538242048c038824a98a310cc1f8842d088d313e4668a1d046e27ea626c0fb0269312e219837507fa112a624c0890855) (ReplayFast.packedGroup 6 0x392667f84469c8f1aec2d44e4580a2049a721c105024d390615e83429c7f107c18d4e3d80e6047a284c50b0a1138ee01882aa9c730fac0914e37814a04da05ec2b50e2d02de05b80bd003538d62628d7e9baf0df41828dd698cb0df46324e3380e2047a718c339018a151267cc09b018a33e41a54e2f893e326a716c101024d38ae1a887169c5309a40958db89b5f040c6d74e278a2a0ce419b83d11c4b10840994d37820234da274c4e90a1d388e1f3834a9c4316cc6fac5e91be9387e1d5842b077a00c41918df89c3b1a8c38e85d49c3717141df4e19814a1b3a70bc26d1b2d385601882ac9c271a5418e4e11866634a42e74e0f8c6637b2706c085013137861c08de09c170ad40528ded1c131a3c16a42d38d1e0b4a703c573076d37ae200857307820a4c16b8deb05a533ee2d98cfa9b8f04ac6e34e058bc2177c12d851102720cdc040c6a30c7d012602480809c070f4c2d44e0189660be26ffc3331bfb107c2e74dfb884617426fccc49013133866428ce7189b33846264df78bd616cc6fac59b04e617826f9c405089937c62c485ce9bdf377c65d8d7c9bdb18f435086f29bd70f442d181189bd300a404c800d00f5379e2d88de58b1217426f1c573077d0d062778341061535f611f8d7c9bc30af41a24ddf81ee08fc08c4ddd856a0cd26edc6b30da9344e01682aa821f12fc6894109821e04221a3c0b5068d376605a80dc9baf14941a34dd58b8210aa6e9cce9088d1096212871e8c0b0ccc2a086050de91a36168868d0629373e6e785e69a970ad46a54dd1820e006a6e7c511067137361ef813c9b97126c1564d399a720eda6e4c3050685371e2d882690251371621083349b8707fc06e4dc1820e03922fec5fd0d6936fe05a83489b7b0b1c3584dab89220ab2692c16d045d31c635d8c711a4a0a4c2b983c0835f05b40d74d9f9992112a6b3c3cf05a1349625f85ac9a13321464cc6bf089531c634786bb097e0b441e785aa98c314844b0c5b30bbd234628e85de8e2f0c0419947138d3a0cca388c51506651c3e24882a88c17007407380630bee182a383c2bd05e51c1601683bc8dff011c1f641098212006a349c31506661a7434946f3886a36aa375c40918a51ba62198d088d8f10cc36346e5890e326236fc40f1b3d1b6e1fd8d248db310f463846d1805e13c2367c26d18c11b360f68d668d93090c468415982fa25820a2c14502b104de21c813682cb051c0b2444b8866112a106c14b0419083e0a5820e8417052c1054169828e05a20b5c14702d506e60a481b8837705240dd429b85120a6a14ec28905390a7e144829e866b10d419a43b987520ee21dbc3a9076d112621984488ba310dc2e8413b887204ea099c439026504e621c81388ba710dc2e945cf886e173a2ebc4370bad0cee21a833a867310d419c4333886a0cca19bc435066d109636484248c031b2430046218d921882306c6ff0c191ace38886b28bef1c442fb467f8e2219fa313c7110c4d1af638886de89cf1bcc27346978de61a5a30fc6f30c3d18be383862e8d771c1c38246898e261a2234ac7130d2919ae38b866a8cdb19b437546b98cda1b62343c66d0d0d186635e86188c1f1af430740fd8dd203f2314c6e90c51116e387845a8be71c3c2f946b78e1e1b92309c70f0c25139e36d84e688b71b3422d46b58da2116a359c6cf08b5109635d84248d131ae421243d58d6e0f52317c6b307a9180635a83d485771a2415d40fd8c5e03f2001c601000517e62fc80029b7716246a7c5b10256353a6dcc0fb026b10e409a4db787fa111621984449a0f101c6834db5820204fa2eac4370ba9315e2c68c5698ab10e462a4595887e1652687c43b1a1d36ce2f78d229b1b103c6c64d5b8b66356a660c3ab1981348621f8d208cbf009432f4cb1829232c2056c44101590c2621e830885530a3415442af851a0aba072c3b101c905c60a7817088a710ec229444f8876113a226c43b08990f061d583c0877b0eac1de430b85220c2a155c28d05550ab614682ac868b10f41a242c3851e0b0a0dec15103790d1e21e8346868710f41a14349887a0d221a5c43d0695179e21f85e68bbf10fc2ef45e3887e178a109c153042508460a98210827b110409e4141888205022f0c43f0bc1179621f85e49b43102c6d0408d82a20232633c40b18cd36c6049808f1b5f006c07f81209b5b043413881438882050a68bc4411a2d04fe220813e9b5704cc21083349b530af41c182fa9b4f0c0418a4d039a6216a2667c43f04ea340a2ccc02900f10a8e1d58583054516562cc8cce8a3b160c2c0851c8a1314242ca4da5811e006a6d1c43d057a0fb26d0c43b0716113a34cc6c90d31344621d8d1098df0ad463782d30d1b1a3434a46918de60f3c34882d4888f10cc2234d9f873601cc09083e905f53676201824700ba13146cdc119197616aa6ccc37b0655365e21c80f502691bc621f86730cea1c1c37987050de216ac2a285870a22177a6cac3571ae5364e31981189b23330c1414d8f878e18ea2dbc66f050116d62db85b508e91a3e383868e9b1b040403981209a8710dc6a14cf58bd216cc67a4d8b8b6609dc6ad4d438b62350a228c43b0bde11426c4c5ab0e021c5638b84370e2a17426c3c43b08a133d621f8cf49b0b33242d54d838b6210dc13585930ba133c66788d81878e0f140944d238876)) (q (ReplayFast.packedGroup 6 0x3c5a49ec25f12793d3620485829e9726740f988549e930104014807c9e8f103c090812300ee092a434c97d03f221a27a2c40f1e160b940904f4388a20e8c2274f41875210c434447138a2a19ec2a283c30e261bb233dc5890cf5169e2d383c50b593cfe2928e409e7b339c7954f3b8b123ce628a85d51a523a5a69ccd390b5936be78583bf1b5e372a3b3c10500e2049e1248126861309cc2cd81050492349205dc0bb06111d963b287670035019e08180670241160e78583bf0b06385279bc40d01b2113a67dcd8707ba33ea641c5890b62145470845278b66178429383dd19053cd60fa827c9e67102c1bf844e9e6302d429583489d3f0e6c74f4c95860214542ea871b0e3a1aec33486a31aae0ccc2a2854307a20f0c15b82b9098212e427c8219043a16a42b68c9502d13cbe0f9827c9d0f10dc67386b1083637926f7c3871b9b3734227493d84ba098449e44f189aa01d474381ad00d613c211ec58d047935be2018d6e9bbf100c6f74d7d880635f215dc4031bbd0a2e14582ba8b3306442cc4ebb80563aea796c40507790a8e20382a29e5716c41308de49e53145475685d28dfb190409b434187561bf2045c42b01160d02793c04705b60b0a349c3010d253c9618088009e330a34147846908c6101c78c4f2388d2118c26d8f0509b1366614682911b313c862028d009e3f0a4414783871e3b02d41a24f1b851a0a3c234846308160e6478cc2f305ea01d426c4c5988c611c4236846918b13b0676088129e0b0e6c7824f17851a0a3c20782f89e2b36e42674f1384da3c462e88f0f87a604d2610cc251842071460e4c25837e070c6124c5b881e0a3414784d518b53c3621f83ad051e3bfe2cd8efe9c6f09b471b4e6b851a0a447354f0b88120ef2784c5b3087e3c1e14883ad08553c16146828f00e6103c17a4f0385220a3c7304f01833a057277fc10507d93bf640487fd052a204277dc2451d613be61c384529def10346904cdf99d2360a158c4150846337a0acc031092e0ac20a3c14702b13bd665581569de710fc21d85f08b33035c2cc4ef182a206f4236801a9ddf2bd457e81bf15f13bb66af8c509dd7099c12f88e29dd32bd458681c515f93b862b6820e834704ac6cb415f8926068c015815e832f065c7704ee788ce143a772c557040d3b8e2a98cb89db312b40b84a599db2255232cc26d14b113d6658865909ea0512770c4ad008a05c26cdc0f51b35141627085049dbf0cbc62f4063806e018a6e3c5931b8d3b76133826504c224da76dc42d19e13b661348a829daf00f40b44e6387e2398a76ac1691da71324768c6b90ca93b3e02080c09d9b10346c34ecb80c61a1c3084ec9881a343a400c2b506ae0cd23ffc8010ffe006a763c2e9092200b41574ec587f2112a761c5150e22164c70e4daf881201a40904d7588120ef41df849b0126025404782ad00e636bc0904bcd9aae1b12261c95f1aea130c4f34b9796fe2e5c0bb8bcc9d83205425f87f69017202c76087f906d21fb2760c36f06c62012405c8130fee0d64405423d847a361275fc37b089913ce2798c9e9907160c6418d009d7b070c5b94d8587f613046c284469d77066c3234eb9880a361a75bc3371d6b104c2224e7589aa39d2757c42f088934361fe837100b2112c6868dde9bb7376c264414d829e05340d64e7d92661634490406b80d600bc0d64e6781f616341fd826f1cfa399c22348d18a3a23442b44d9f8d763aba68ec3fb06de367c68e4eb38c7e1a8c31e84391d65356620184bf00b204646ac82d69d67029415a862f08320cd2758c403022d39762018e5c9d5f378c62b4ead883e0cca755c29305ad3aa638e86a30e2132fe2038cbe9d4f00c41de48d18b661424468410b827e3a641ef810b02820ef4042803100353a9601784989d47025451b45278bc2149c2f14ea187fa111a74fc07501b9000e00184c89d3b16c47364db987be0fa417c4cd599aa36e230ac67f0c29304e0e28c129d3724a41a8892a9d0f01d47434da58126369274cc107027d3a5e18083369d2b10a42f14dd182163742388c36506020ad43884e9381620502727ce4f0b553a4628885de9d1f295425f8a2c9d1b1aec2d54e8b8726114a6a6c2951a9a0eda744c30b08553a1e26a839b05ed09ae135826f1245127624e81608773105422342eb88620ee216ec2eb05ba0fb2742c52d03c9077e1a281df068539b67368444893312640b04e838b1216344354cc98b5233242224e818b1216345394e7f870a114a73ec417082a04a273dc58d13f939e61c884529cef102c6c34e75857a0e0417d4e7384c603ec738c6e904fd39be03b8249020a133a152c2a5198131962868c649cdb1c5435f4e6b8a1a0caa734c00700f535be1238d6e9ccf338435f4599808a1662732c5230bc9000e35c80029cc710b42224e618a420d0a66accd518a1397e1f581429cbb016425f8dee9cb709a409586bf190a36e2626c71b189933c6095826d0b6233c272cc5890b51395e260895e8d6b1ad4342829a9cab14ac2f34e25814a389419b4e53814a04ca70bc12b1c2d394625f83ff0b1210dc18082b50a2a0ccc35086a31c8a1c7420d85ce9b8f03ec6e34ddd814a37726ffc6a10e3637fa722c6bb0d1e18bc2d582d501e608cc7224e4f8c021c2a726c5b308120efc28e85df07d614240908123035606942b24e4b8e16) (q (ReplayFast.packedGroup 6 0xd240eb8bc311bb07d445448d791ea1c3e18688d711ba12fc1b2870e845713f40fa822a91eb04ac21c836511ea23dc1d48431084a0bfc78e48eb9b66232a302cfa70a6e0c344118c751b66239447684bf06ca18144748fbb070e1c3c475460598ea23946d988ed06ca12fc18082b51f6a23c42d985eb1a423f341ee8e910c093ed663a88e5056a0c041b284bf0a2a3f343024f6d8256097c69f81369e730db40528f389c8f16247958d4f0e360f1c7234f619d0a19ba702c1390102381263dcc7b0b513d2e0fe82849d4f1a3c1684e038d76380a387c2950e1d1a3615a868c8d5b1ab41db4e0586aa0cd26eec3670602377223ac537117d0c1e20283be85830c1c16084749bc70d9c0674dcb858e18ba6b3c23f13dd34d630e80cc8b4b3efc2d24b5f880a3a9c6e54a8b8e02347a29bc53716be34d412280f51ab22a2c63a8a0f10aa07f46b34a8b81ea14dc1228d5916be34d46f18a8a8de31bc41424de38bd62f846fb824c95172a2c4e484bf06ca13f40fa85471eda0a1269acd35048a03d46ac8a0f1e96359e7e48df713d935662c48d409a6b36cc5054b5f9f4a14da53bc9a1134e12fc1b28d1f052a359a313c4311a6914de29b89fe8a83162463a8db314ee113c53f83871a3e29ec380869d0e2114de29b823f13de37dc7db45379f6e16cc2f5812b01ea100c2a08de30c4e215c1b68d59081611341bf8a15060202947b081331c0a0f3c31e863f0b361aec351824d0b563a5c5af84b30a2214dc0ea85e29ab30db407a8a111ab2285a313ca1b1aca215c09580f51f6a189c5084de38a8217ac6f98de31f6a3ef41bf8a149f7b17ac6f9834d01ea215c7de8a109f6b286c2f68a149bc717ac6f9834d080a15040958de310ad15062d985eb080631d47da8ef91b0e114c1ee834d0bbe144450d8fcd142a0c042a084bf14213f3627e899e9ab30a546ac4fcb834e094a6f1c0f5080602947b08133079e18f435d8de30b513f2612280f50b1a098c6488fc78ce60a0a7e2c59b04e6179a732c59b04e6399265dc5ad197612c27e1c36d190713f418d4bf7990e032a387cbed0e1e2fda348c09b019518d664186910c6917b62f68e7e9f83166c2ef4d2d8bda34b27decd591f7a3efe14985731e413ef62018059097e046465d85a69f770e1c6454fb98b3609cc2f24fb781ea27fc6dd8a1e9f6b17b46914fb38bf218a40754fb18b1a08e42d44faf891a135a7d6c1fb0982363a7a0c3011e81324612286bb0c6619a46be8c571df612c410c821d0ada03846484fab84ce098c5394fa384be3e8a648c20f1922051a084c08f012604227d4c5b319ea17a428485ca9f4f3e9c50442fd87060bf27d3ca1911923e961228d50884b16c42128f2a958b01d417d46ef9432097c50445418a82181437783cf1d1929f65628a7d04ce2a82562c25f04da2b127d1c26314bd3e8625781708b3f11a4238859f1eb505460a781509f3f118c23484d69c73107c18b4d25820a38e46924cf983ee1bd243fc29506ca12fc1fa8439025616c46f287190e361c7438f8f410d1e355c66582ff05a20b5c15983d119f204ea437c87f10de3e7625f8f928cf7130433d4f9b89823e4a7ccc05916853e5e03f8b429f2b13147c945fd81ce17f27c9c5890b6209b46c44f918d76313452f4f8f89fa151a177c2ef09b93e361c18dd89e5b28245288f7d1191372e20283bf1b963cb218ec08d08550c6618c8413063936ae25f8c409a6334c468f42e385c636aa7c5c0a506693e2602080789f0f240c14a88f698672f74618cb7302262cfa613c0f51ca514de6138c330a6e30c27c2c3d9085507860b681e09f07125424b83c09f030fd41ff8ace9eff014406e4eaf86a23aba0f2c0af03c93de66478f78989b18f4626438185fe0e027bec5891db90d1e1c48525068d34e654384c51301189e1b382b51ec1129e2628431052a34e2145c42f088d00fe1d482eb076e1ac40708299007e129c075862705153cfe1368de683cf026c0f34d2f846634ba1c0c3811e7d3dee7378d6a9ef300cc1e04f7786d63aba7bac5731ee710241df4f71885e3a8274ec26d1d393dbe7ab870502413db66ab86749ed709144604edd81ea353a531c4bf1c89251e131825f14c524f676e893d128d3da669f81389ecf161c7484f6584ce1c541e38c7c9b1f04ac12f8d8f18d53d8e36681f312bd3d8618080a50266020419a422b845616aa71fc1fb03ea257a27dcc8519ce13ea6a0c2671a16108c66e4c6b8256097c6a0459d882a38fa160c59d058231aa38ac58904ce0a0c6a0866f08461c5227dc2671bca108c6cb44f989f613e43594f5f84c236447954c6384be03d40d18c6309613a166428ce7026e108c6f24d9b880609142d54c838806366a593c12b04be1bf237ac36d09fa0c742a386998d321bd2592c301056a320a237c58d0b122992235cb1f164a14dc593415188d605442378e849ebb06f422f81609eb70a3c1d683ec9d1300541d88e888a8713f42a14f5988ca11ac26b814c9a730fd469c4ee7997212347734f579e16102415fcdcb077d05be057816f057d314e1ee83eb0b36314a7aac3d707c60482072c0ff01c93d4e1eb83e3024538e61ee8e38809f040c0274d6b881e01cc6b58e3c9ea3080c1c48dd89e9f28a428a8a22845b054c0a7822c9ad30f6c6b442bf857e013a791c26704c2248a78bc0731e46) (ReplayFast.packedGroup 6 0x3e463d828305d60f0c33787d70fb2260454c8869190a199c03b82a5152604e410e8219057a14ac05d809b02c60824027403f81f6163421c83f5086216a43808703190a199c2668139043a0864052803e809f013c072801a824f189c07c822b14320b040fc8fa3050619bc64281270ae63dcc2d38a991c5229b22d3c5731f460a0c33986bb0cde32141fa85a71c5235fc3eb87d909823ea454f45a78f921f1c52f8d8f1f521304537412783f23e8c14186730d7619bc64282eb024e169c52f84c101f62a7c09c809b014a354c5494627858203e450c81af084b03e416082990456286407c81f90b3628246c784c119ea2932175c2eb078e31aa1dbc24912e10bae12f88ae85a70c244c041af84860a62093c1f9050606bc33983c70786049a14cc30912e106be0fc828318f619cc1e983cf024f1aec43485a70982148c2958ada81f329440d7822b14320b0409380f90ae63dcc7c0829906ce0b4c11c85a314be29b414a842485a708ac50c81af05820b4c07c4299950e371c53340f9861a0b04088822b143206bc53e81271e9a3e041758dc701f20a6453642eb9f022a1c14c8a98824f06bc160830d020a049c1198125148a08ac1db8367024e0c3416081af020a08cc09282eb0b463e0450c8295141210962c48f2b1a9e1c6c1e88ea6876f06bc51342eb943206bc313429986ce16242188295084a0eda07ccf810b121fc454387f5159e3cac3678d4f08621c64050809d01f213341db82eb05323eca313cf81141229145138f2b08620a543564127835e08ac50c82c1024e0b4e2b98f731f0216245048a45144e3cac3678d4f1ebe0a541b382d2824f162453e81af04562864160830d1c8e1c1454381f907fe26042d481270e062a642668626884b1aac3578ce70d2e38e42e8438183f213147b241af943206bc2b984250dea2944160840f0701109652884251432090c38782c0884b0b0420781af0ae60e061df822b1432162421c8a09148a04ac3678f5f075210c405281fd084a28f41c08a4c835f29f41158a19058206bc37a8a51081e1b7c7238705078e0f0c0fe81f910d22a7c4c08a9300ee39d20d7c1af14a122be63583d318f506be50c82c1045629f40d782430e1f39bc4b841af9c8e1c140f581fd03f22a7c0d789808e0b162438a83c718f51b7e7d58e81081e1b7c38785a900ee39d4382487f81f61c52434c0a5060238120d7c077049213540d7470f9f563a042d48c7b0d7607f45378c4d15d11c163808c850e0a29cc56e80fb014a04e2382c6bb0e02313474280a514d11bd611c89f68dbf1b7c378c243047225f236fcfab1d02030c2d48c7b0d7607e44348c4d132d04962048f570e0a0492302c7091e1631dc755412788123d5c3828126845708ac430434983f613041218d8e824f0414093422b84560d220b7c10502dd08ae1608605045505be0b78db08b4b3c2c1468d7488eb26542538ad2845728641608475061a0b047a68f81143216cc5138c5313522824522829504560c3c4b884c503da169433986bb0d1e16ac1e782d106ca0d3c5268a3d0d3f17a468a422b93ee33d42c68a4d097e0d941154605881e01cc03387b10f6636c22d2c25f04f90d2650c886105820d2453e8a511c7a08cc19989a9141229342a3cf2b19863cd21a4c2c1069211d611982431c6625c21a4c2c1069229447c08a45144e282423a83a908623e4c1f78071097e0c045268f51147911d65138a091f2a25c21a4cf0b051a1ec46ba43339ad6135436f430f849238ca160cfa7066614dc23a82c1117a21fc12f812b1bee22ec07d8d0a85830b0429b830f117a233c6dd83cb118e10c446086050d3d0c4e0fe84bf1ec90c3e187853711790c3e1b383ff058211d429b843902560d242d286f11e5636ec38c871b0e3a0f2c1e884cd0d1e355c37a890103fa12fc2a382d1061e0c4c21246f587fe10c414a83b70b460b42378c2c512063e1c484843103fa12fc37a88b88b4b0d9c1ff844d121224042c48f2b1b763d7c14a86cf05a71c6c1e880c505a511360fe84bf1b1d0d2623a83670a6e1a7c2f7825f02560e142268c3507b614941a4809b03aa04dc615864303e61c8479588b8858311d429b85a505821bc446088c51a5a029446581fd117a21fc7b646f18582169423a85371182233c4628d650b12099c79c88ca8583169429b82c10bd637cc1bf88c08583169429b88bd080a0eac46088cf0e8e1d2415185890d9e36ec6e3809b01e60b0445d45a58a6e11d418680c3058a10142d28f428d3f233c46285891c3116961b383ff0d3e16942d985eb0e1e07f425f86f110ff08e46fb88ba8e1f1a7c46545a586ce232c25f88cf117a16241ff8f2b1b761c6c1e886bb0d1e1694168469f8bde0e146f946058b1210e4095826d0b621b3c6f2809b0e3231a417f86888b2f09b443f42c198d2368c2cb82c086673e9c30285370e1e0ccc41043ef887204ac21243338a6e31d46d988af0b6617ac6908eb908a60f741f7834d0bbe1444460869f097e231418082b506661a8434788d705a11a7e47e890106020ad4218829506661a4c34f84f7099a381c2e548af98ea14dc47588f511ee23cc2c482670a2a175439086791ed63cd445748f58a6e23ac1b288c5117a2c94467470f8a6e1c3c41048d7852a231a387c53711d60e1c22783db1df217ac7dd8c750e1e097c46b8be3016a)))) (q (q (ReplayFast.packedGroup 6 0x1b7e2d983fb0dbe07ac0ff836917b209447e285110a86395c2a2483f944e230441f8c850d7e3dc4434c095144120fe07a8cd7140120f62f485b319ed1b7e07a86de904f08cc2d54825820a3dba346c4bf06021a322aac55518151c3e50889670e1e27ba353c6a70c8604ca3fac403047e163472747f387ce0f7426a8ac48fe300fc50947d78fae0dbc1ab8a948faf2a141ae8a888f8f025446147a5812a28ca3d1c09514251c4e0f681fb13ad1c3e1ff8e348e1b099c27d8cd88e0b007c0ab47038772379237acbf7026d0ede1db827e858303d416046df8266046404d8f7e854f0a9c1e046cd86de31c2357c6cd1ec638fc41f46ad825638da355c1f305011a5e122805d098a32ea33dcd63050919661038e3f178919060528b268c4f190409a40bd869e02f2302c5291f8908be0b6859b04e608ba253c3fb04ce162407a84fb05621afc25381288b5b0a8478545a792d221647b584090ecd165e1bd844e8b0710342274541861225a21c0c27f0ce60e0437444cd9f621c043858c8519fe3154253c417088d11d61fd8cc8889b35743864425884a0d841b988f2884b20941ac8826876f0edc68543ef8a563f121e5c3d31d190ede3398381878e380a189c239048a22ea160c58d04c63242152c24303f20a0a093c24b1a75013e1fd82391ce500fe160803f081a3b3470d8125009e285a092c04f058200fc206844f069a0c340938ef70702160c0928387148e292c5128e511475049618682c1007e1034227804f024a0c4c1c085831dee049c51283ff054a291a1c0c2c1007e10347668e1b058200fc7998c75061a1034227804f024a0c4c77b8127148e292c1c0885e862708cc11c89f51e160c4c016439984be098c4f6402d9e163d5c016811e86270b9408f4125824e013c160803f081a113c1a6830d087204140928f6f1dee292c5238a250b120ffc5038f2b1a9e1c6c1e583d114c50a9625f82a510de2222169c0db17890a960fe8d8f1eca2a72092c2c1020a049c027803f081a113c1a68c751e6639bc7a28125054a0b4c41e8885035e221a169c127007e0b0463a8f331cde103422781051e8a013c09282a504ce162452381fd1e723d7c54842a5858200fc77b804f1326222457281f90982363c54e4125848625ba091c26f0cb1013e0278125058200fc206844f0246049c1528a1b143e27bc508826f1d8627fc50a83870b2e215a152c03f1e6631d40928127009e048c23782a510ae286c4f78a1504de3ce2091c2c1007e103408282d30466048a169c04f07ea0b0401f840d089e0a9416983990ece0e742a0831314350b4e15282c1020a013c1fa803f081a3b342f782d30246092450d89ff06273e4c175c4c1097e2612169c03f05823b3402782a50bde0fd47998e6f14360b4c175883b1f3621b2175c5891e7209b44ff42d394f63e6c4c342a5809e049450f41af860207ec2608712809f0494160803f081a113c1a6804f048608e40d782a505a627c41758387073a27cc72889f885d7013c11c8125048606bc16989f1058200fc206844f054a3b3418685ef10a60e8c4fc859713d90b4e160803f009e08cc14cc40d05310a96119840d13fa0a660828122835f00fc1608c751aca3ccc07c858904ce06bc737885313f23ce44f941af92da20e479c897281f325dc73789fc809f0fd4160803f081a113c1a68299070e0e7402780f9035e394425f8f93140906be160803f035e1034227829907320e1c1ce804f01f2099c2c483f507660d343d287a313e2288c7a785d50e36325435d868f03ea29da07cc431075228fc18083ef1415013e160803f024a10342278299073a0e1c1cc81af07ea0ea421c8a55145a12fc02789fd148603cc2c680f8853306bc1fa82c1007e3b3414c82a50bde0b4c175831303fa21fc4f842a585320494160803f081a219c22882a514a90a660d7812508620ea401f8d651e660a64169838110ba0c041f788548703099c2c481fd1e721c5407d89f285a727e46e38a0a85332954521886713fa02940fe826301f63da20d7c2c1007e04140d7804f881a013a0d7c12507ea0b0401f81af0532219c16982eb90b212fc7c9885485a71034227834d1cde3ccc41c885d03f619ea14cc1af024a07f414c82a506263d7c50042a5824a28b42268a0e853307f401f82c11cde3ccc14c858904ce3ce47b284c112d90a660fe8a43014a3db450741af824e218c160803f024a049c082840d035e28a452a838112e608ae1248122835f39bc799897314aa28fc0fc8267014a3d846bb4127858200fc2f78ecc824b00fc77b82c081f30ad4727404f9e6e048201fca19007e08e431389f6807f00fc2b9804f01f208ac50c842513ee03ec09285731412113409341258fee1fcc5438c6b1f5207f456940bb853227da01fc04f045628641608111061a02ec01f8f4d148900fe13182390b1a0fd42188d4d007d02ee4fb82c1017603e40d78a1881770b04082804f01f20c3405d82a5061226441db8124854b02ec07c804f0456286416082a503fa0c247108474854b0bac16940bb809e08ac50c82c102e607e41758a871a720d9c1ff84a700b616b43028a98809f286431386f50c4e03e41158a19009e27dc2b980bb03fa049e3d987b11f52293205dc0fb18d62822027c04f045628640f989a8809f0b04088822b14320b143138fa3024e27dc01f80fb0b1a) (q (ReplayFast.packedGroup 6 0x134426982c1040a01241ff855b0a92154c06e80af0ad20b4a1e5c27f0c0a0f2a169c8cf03c7354450740af810a096c12f826703c61f7c3f080af012616d44e48ef1011a3ba41d8842a858317a45f082bf9c420932092c125146508b615f83bc830b0b4c0c284fb05a6126c024822d09c20b1426e82c11d8a1afc673896504be3cac4bb8973097e1fca24dc22d05a60614024849b09f725c4764803f12d504d609a8ec489370b0476289730936097c4b2449b8d9619e471f828285830dbc4b9422d85a608b427082c10935138611c8962893736cc27042c1845a0124169849b1d8a1afc67384fb058225da27dce671e5625e224dc22d058208b4024818505a613ec6d9813104f2126c2818bd5059e046c59b44e1807e02544c6422d830a04146d982d3009208b44bb897109c23b1435f8ce71e562592270c2c506c61382281c2c506c6140c270c09512fe20fc678842d1315126e1ff84e10ad2126c4c18ec5025604d2270c9811f26265a24dc09507fe15a41b1898e845b06140828db305a6012421f85b30bd2166c68a85df0a22147c2708c050a1608cc2d1822d181e126c5fe839512da25ac4b8851b856a3b1435f869d1c55126e2f482c5059e0b245a18bf500d20a3424d851d055d142e08284fb1b660ffc5f0850b17fa0e5413f867719fe112c01f898c8a172c5416782c916862fd408e8f2707d9138616284e089f7096c12f82671ab6260a09ac6bf0d86321435d8d7902690f2e1e5827e85a70124162850b09ba13ec2628185180a17c4764840d089e110c01f871305a5142e6d984fb0486012426283ff0a16146c31d8d8f1eca2a8231dcdb3048607b44f28f931385146e12184c507fe146c31d86050505162e72486768a370ffc262824303da146a1e5cd0b079619ca2b4c5890a2e16ac20a8e4a8a3726747c989ae8a2f16246c4450b89f6097c1338a0e89c317a42d984e089f7090c02484c5058a13ec26e8bdb049621a41218049098a0b1427d84dd17b6092c1398049098a0b1412184fb09ba06145058bdb0496166c77b85b30bce1444504836f0ad23b12283c25b1ca913ee2d985e9180a13862ca84db0a16123c2e54185830a13ec2708443007e025445244e180920b140c28db309ba090c27044fb89f609140c287030e1a14dc281c095131d13ee1228049058a06146d984dd09c313141298bda8407091407a83ff0872162427d826702521c043188d97083616ac2588dcb0c7906163818049058a06142f884dd180a12fc2628999132a129c453418580ea0124381818504a60ffc1018bbd114213142818be10a5e0ffc26281ed17b6156c2a4855317b22f7c5ee835706c6138428386dd0d6e146c7c988ac8a07241c7c988de830b1c0c0248253030a25dc2538970830b2f8407a852f07fe13140c28d9d0d2e2f6c2c5855d0a92154c5de8bdf17ba07b427084810a2e140c35e86e68e0701d4129804917c217a4381486984be1fce1398be48e070b1426e807504a62f6c25f84c512e501d612182451141012603a804918ea3b24221803f144115062f88be0858317a4695416f87f619bc33b814d99ce33fc3814127807e28ca07cc23913e1029e1cd8cf507d61fcc09340498bb601d42a080a702de01241198239048634ec07c80f31b7501260b7825f081e01cc0988f7b04f22fac5ea8b03160217c41258f0507360b0426a82050fe601240a68db082df05bc11982391a7604144f645a784f22fac266c267128d05be199816e814f01d405382331c79029e03a85a70c163dec266825f02560fec03980a703fe3e34434842d0d8e09fa434c9f5148e28ec714835d1a11029e12588691a76029c628486992de3eb452344cd87f635ac2d28f731cde15cc26687928c0b19dc20b8e488b4f01d4305816e8ad31814362416f8ad2281c505842d18a21b2c33c816f1cde0e64141823d83ea26720b7c7990f2e103c0398965047a05bc4f645698f2e1692291c2030bd2148c28683950ad1150603a80c30a8208e41218a27140227c44b485a7061221a22a0c0750a82280451388691ee615cc7238a2c90d328b476d8a24907f102404a8dae8a8301d43058a01144e0fec5148fad0a8227c42668e290ae632147b986bf18a228923e8cbcd0a89182e6298cf48c0b355c0fd45e18b12340c795407580ea31d4221803f10d101d603a85db807e1e922c0c3fb0cde19dc6738cff088e10542178de511f514e611780a78d7e03cc6428cd680eb20fc05383fb0b0201d427884470a6b10bc3e344f18d7e339c79588ce80eb097c27880750472090c46588bb114209cc0ff88dd177d01d627883fb0bc2026c302844b069a14d412980751b8514d612f8be117aa176c4658bdf0a7214d46c7460584be33b22f0c25f0256331c09b44f18b6613c46fa82391175160605388bc8583081474f41fb898207ec2a242bd8b6637d445d42a3857a3cc2053c2a3107d00ee1ae842d07f603d43618633023235c435f869d1c563a5c1e7803b014e361430542a3848a35442538a0f048a13c41fd85e108960d34750841718a23dc4505835d05463154160863c854716cc1518a5d07de2a42151c5b30546323c65f8f190b02296c3e886048bc31b0c3628d5714160b042d989ed1f8a14ac502835d012a280c4ce886d13d913c62d985e917c20934129859b040a13c411085e090db3f140fa85110a85) (ReplayFast.packedGroup 6 0xe1c2c48aaf056a14545318dfe80e700b4024807318ea00fc55342a387c6040c68c4071805a00ec0248070821300b401f4071881228645098ef71b6631d46458a1f143628441a683871ca22852016c109005a110c03982c507f600ec02484391426285c4f78363085e0ea414a80fb0b1a111435f86c30d621aec15a870f142a01c471982331a3e16ac50d82c7071238ec5a34109805a110c039803b00920fec5098a1706c610bc14a84450d860c3c35d868f12ce1314168810905ad00b60248a13054600ec2218073058a0fec0248363085e111436186bb005a11bc15f402d87f610bc221807306c6111401d804905461b0c16283fb0dd600b41f5823319ea1b3450d42bf805a34bc7b942a3807610242218073058a2092039c04900e60b02053c5151c3a1c5a039c0730092029c509842f00760a8c199804908de0fec50d8369143e3a744ff42a39ef600ea0d6c1050241029e0248a1080e7012416080490076029c0398a10814f0124509803b0092029c0d682a31422012450d83fb085e0da422286c30d761b0434a803b009238cc7a3823313de16342d584b31b720a4c01d840f07f616342d584b31b5201241c7899e854739bc50841ad814e012450d83fb085e0da422286c51aae01244b384c10796267a053c03b009238840538a10834716c428b410980a20f3c413811e80770b4c15182bf012a012401d84430fe100ee02488bf00920b040d182c5021206b41a6838309320fec22585b30092030c35f8c8514261e6c3cf8a17142a27fc01d8e290a223f144f741ad809206b424cc2331ace1e74269410982120fec1a6844b0d821a541c180491982267c149838f9426285421784fd1b4d042629780491e3206b41198d670f3a04220d6c049142606b435f86c30d8a32143198d5713fe04ac36f41a380920b04297849903460e7c3ce84d083470fec024838f08961afc64285b309360fec024838f08961b0c35d86bf190a16cc50881a30b0e347a268c04909a208cc6b384d38f420422268c3fb00920e3c22586bf190a16cc5ec824d0b36267c0d1838f07f6284c50b8a11142a10bc27e82950d191266024879d0f42126224dcd670b36068e4ff85070345126602482c107f60e3c22586c3093208cc6b38109821208ba24cc38f07f631c4508438f86de0da455342bf8092286c45f80490bd20afc5f08e211acd0af62f485b31a290a8e15e80490546110c01f87a28547012412382530a5e1504024824704a612640248967143214bc2608bdb09ba0e3c5ec835d0546285224cc049048e094c02489670a5e01242608bdb133e3b9c5ee84fd14250f2e0f88f8e857b0af4169c04905a50e565648f7d14fd091e45f824712cd0b4e7db88be857b012415e82d304a22f842f48a1a85a71b24451823f12f50af602482bc858300fc55942bd9c42286a11ec01f090a055a102c3871b7d078e58c842a830b165409acfaf18ba172a035c239048a234a024c135030a01241198e328093081401f81e3030a04d40358049026208f415e8ec90be229f45f08beb049209e215ec4bf07fe280c7c98a38847b00fc5268ec9146908160f18185026a01ac09884430be22f8412485a683c704d477b85db026a061402483ff03c6347409283d30b1a1afc6428cd7061227b20f1c06b03c6025451a41e380d601241b18ec50d9619e4505825f04fd06b67b8803e826b04d4035804907fe06b412288bd119613c4092803f0f8d06b609a806b0092078c4658205007e02540d64205897e3bac1ff8569024a13c447141e38e1a078a0f3c1f5050106b61ff88fb11b23e7447c413580d606140248135046608e412288cb117a22ec0f3803f119206b446141e786de14e47624135830a07fc09a81e7049a2f845de85eb149a07d44d441e7826a00fc6fb87a4826b01240f38135119634742c688ba826b16cc09a82c504e63f145df85110a56097c47087d7097e1f447624135847a08141ff812b119612fc1b78134847b097c102c8e103ea22b20f3c04907fe03d40f3824d177a39c412f826314c207d44d841e781ea110c2d982c51f8a144429581e718d61f5c5e18095073d079e6a8823d058a1f5c54a851b012a2a320d6c5eb1d1505363638280824b0dbc225406b830a01ac1198e331b6601ac11c8245057a232445e88cf0a6a33c2057c701029a1c2a043c49f055d01ae0c2806b00e236cc02483ff0262021c0578a7d061e3a0413c8b3714a206b41678be3072a04920d6cf931f2216aa057c0871b66148c0924087830a01ac02481310c16021c13c84cd00e22cdc05782cf19da3b12057c3ff0795021e035830f030901ae03582c10262133413c824d17a901ae1608db31e5a012404384b30582061403580af01bb05bc13f40af941e09fc6a880950b0101ae102825b04be099c77580f502da01ac1a6839507123b145478a970d7e146c15a8c850d3a14440f386f280d703d412f826700d6014425886330d863dc4057406b840a01ac0d68f510932025454b8567151e0d5c288851a810f0b046d98f2d058201241ff808717c22f6c2ad8bd906c60f2c057c25f04ce0254547408785820614102804907fe02bc6028bc50796097c13385c713922ffc0e081c517622e24043802f1eb902be1608185040a01241ff81ab032a06840578bcb17220f2c12f82671ea22a5c4e48357038a15545fe40af830a))) (q (ReplayFast.packedGroup 6 0x6ea033c19507d601340ae806716c22d8c0a281bb99662dca0dbc53303990516076822116d612145778af1095a012c0e381d316ca2dd40e181b70cba1b8c5778af1039e0b645b78b6d06221412076c1d116962bbc57884ad0096065c76c8b2b038e074c01a8b6516ea073c0e18b6f018e0cbc32d4067832a0fac026815d01da12b40e581bb091e136c0a28ed900ce09420a2c4ad091e13642ae81d10442071c5dc81451721073619783768377072c0e884ad01c2052c0dd8b0f171e2d6c588804b05b2008c2428bf30512073c5fd8311039a2d0401b82cb053619f42f98083038e2eda0e6c1970442071c0e641cf8abe0b7426e41bb839615b40e880e1039e071c0dd814515ee2be4256804b05b22eb401183b5090206e62b680e10df5012e1ef8225009505160a284e30386191432b81b70372020c5aa41bb969a2e0c5bd84e3037507365c78be9176e051465781b68397072c0e880e1091e12346048b590ada073c0e381d317ce2ecc60384e50377020c12a81bb0cc6083a0e5c4ad196613642ae8c0a81db03b40b8cb9f0b8e2e92076c04d032a0fac0ae8b790412072c5d1848f0496094c10a8111020a08c4076814502e103b601180e10c8a192431c8629041a03b42b583b30b09072e0ca804d02ba2de401180e10396191432486390c521f7c10a825102221e7a0e5c15d16f2008c0e68ba1028a2e4c5d2855d09ba081c0e580db05fa2d3c5ce8533065e2b7c01689591b1a36b412841cd895207320b8c1c9172501360ca815d049d012e026817100960fb2127cb6716fa008c5ca84ad15fa2bec1f58195049e0854112821f05b22eec5e080e1091612ac5e4848f09b6136416282dd0a5e2f0c2be8bc706220a6c33e86850c721b8410684590a0115f67718bca8957122c07083b50ada1f7c33286030af9093e5b38023095a2bf457d8171049e003c025811100ce0b6426d8bc108c211dc2478211179217fc5dd43eb832a0f741f584ab044e1fcc090824e895706545ca8869107e12ac1f383dd09ba136424882f5104f036c10341cd904e2e7c2a684dd09b20b1423b84930922123c5bc8b9b17460ed414e86850c9605140e68b9290d306545ca80d7040e2e5441fc55d1749209e2ab8cb8832b069c0ca8b94828b070c0a24007801a001c03e4825801a001c03c41ab844606ac12545058a6614123f9c227032d1fc67c480411b6a0302178c11d05e201fa076c0e101d91f7e2b6820c8faf122401181568cb7020c65880ab0c32196a23fc47f02ad1f462008d268f8f030c02c8f96862f1a5418b47a5821a02fc0a147a38bde39fa2ffc0e1076a15b407685ff0af91b962b686e48f3f038407540a786a6029a3cdc3531e751c4e2c48e7a8e1f04ac07d826902751c362d985e9197911f623e8147053619fc3284707878e0f4416a470383fa31f2379cb07161210aa375c4411e0d1ba63738ce91e551b9e1fd844a8dbf1a7467385d08dbb100c12285a88d9b0ed451846c9971e2d841da8b848d8b0c4c627468986f21c1a2ebc42f06d611221e4c5b30b950cc61e483310d11174619c8337079e37f229ac0b31bdd148e29185d10e361c7c3178ccb083a04ea291c4230836320409d44218d7e339c79586c30b1203dc1328c9086770d7c16386bf0a6a148a09bc139026e0f441e9842108460cec69485d682671afc09946bd84be04ac1fd8c631b2e11bc64280c919311ade095825f026d0f0e13383c28d4f0024109403b8a5600ea040c25f01010f3609585b11b02112a1e1cce7190a0f32099c139026e0f1c09942c78d3a321416340738c7e01cc35183c30671148e224844b0826148a34bc35f0103135435f80808d1b17ac67d44cd899a24f231ec3fb1f0118ee0688f4880cf103c033460b87fe3912302c4311c250eee78383ba8bcb0d8471845db8bd239322d3c5e911a116061ad8eb28ab70d3c6374555805201ea2a9ce230bc90afe1fc82be8a930f3c2eb42bf86e2029415f45418256339c64285b11e2514e67148a748a17099c28a8506810302941af850b0896105c20983c3026e02047c54523878e148a29ac4170891148e05286a7066d0afe15a82be8a43099c669451f86be13521e6c1370272108c1e6451b86e23b12285c35f0892135435f4507990a339c2e985d508463c3a281c2670cde19dc3748ce719fe0ee41e642a7893a0a9c0b04235846a0a0a27dc5d5079e3ca2278cc6d03b20b0211dc057047503a667f8ccb1d42105c6cb405580aa03a408a423b8476046226ac69d190a029409c813707a237121bac37509a913866b388be89ab33ac22544d3885a28c2268c35110b902be1fd80ae898309144614317852a0c5a24dc245119d126611c8263050511be07a824518d50f2e1ba844a871f16cc2f485df0a42147c21f83ab081214741f6801105850e36286838d06550e0e3148682829b04ac12f842d02990df60f981f912bd0bce20382f286df13541794363887a3522199c0a51c4d0c3e1fd812506de31c436142d78cfe1b52163c0a5058d0b4e0fb8542821f016408742c79c4a0f4419c42c1860a0de472042bf8c7e321435186bf1d6a0cd2099c417088904260998e25082e1a7435f8db680e718fc64286a30d7e3ada038c30506fa398201dc5b31f8900b604a803b009210e4016807100e60ffc0848ab31562103477b8db3089e0ea455c8ab5069a) (q (ReplayFast.packedGroup 6 0x60c15186490c9a17ec35c857908ae132a0dac1b503c6116e5d881c317fd078e1dd800903c60f0422d81c316ca2eb436683b509fa0c44523855f175d078e24881e288b72dcc24481eb07822fc41c183b5167e116c0d3800f02ea25ba22dcc33023e231a0f1c031055a323c64d41b5877600242e3814502b230142ab81b508b63b9c2e084ed0352078c5778b051ea62bfc57683b50226231a1ddcbb703860eea22dc557196d0eee60485c7181d083e1678bae836b069c77240c58c9e051a004c015036a3bbc107845b001213ac28785c7193a17042e48099077610ac0a2802900622f2c0df86c9165a217c06280c9169a0cfc5c340098012116e57d81bf15e5002622d8497090e125423b8461193a02640048213096e06fc5e484f5177512de5c784f516fd121e5c281bf1781116e5b381bf16c10e0e1da802500520264006845b0fae05cc0038825058a0444653838301e1116e1da80250c92192c314868501e2329c08882c500f5083e0da8eef002a2e9c5b28af7193a172404c8bb7028a00c45d683b510be07cc50b41b59d4a005625d84e5161a2c2c5d98149037e2e2c0178b731bf2026424e8015010a30247bc84ff16b238bc5e78bf101c215b41448487076a009442f80ef018a18943168b3f0c721a1c301815f041e329c2bd8bff036a12dc22d44e5838a07045bd8af915ee00bc04c8df9002a12745db848109fe13945d444ff8ae2084a272cb651ef22edc27a8e2f175912ee5d38bc703862df4017809916ce005425d84ff09c913d61da802503711396017862b093a118424f8bc917820ed401281b904262eea26ec3b5004a1b9225dcb67005e18ac24e849f17923de43668bc0891b03d42018245097e0dcc02c86350fa10b5602c824506e612fc14186730d1e18cc08ac7070fa103361ef848c8143099c283409d9eae0aaa02ac3f701ea016402a80cd05aa045404e80a1097617f226dc6430e4218fc35180a50a2a1742267c0bf147912ae0588dac85fb097c11c8d3f1c5109be07d859304de0bf220fc2b506b60ce2209c6230cf20a0c066823300a2133a1bfc4ab01f2040409e809b1b6a096c1bf8a151432287420f841309b62842209c3fb06ae104c400869d0d461afc38e8445082a379220fc37f041a287a1bfc4ab01f2040409e809b1b6a096c1068d1701623d1c1bf8a5114ae27f44338a2d047233b428d437f89ba0dfc515886513f6283466f851a86ff107c511885d06fe281220fc41f10b228041af86e8883f0d5c20988010d3a1a8c35f871d0a363cac42a441387f6162420f84131cd91376527886113ee282411c8d830e4219e479789a889b30404246437f86e21ba20d1c42d039d03e677b858301f2068c521837b06fe02e20d1c4db086a03e477b8a1f081a114452a85831a6e219c0fe84e514960ea452b834d1b6a096c5168e8f056a345c38989fd0c1608e47e340f98b06068c26c84dd09ca0dec07c8a3a89cb3b342068e1a89bb02e426cc1a309b2160c080813d013636d412d8d651b423ccc7a28a4714621e6c51d41a38346136e0808d171e8d0fd62208d170b3d068e25584d907ea10346da825b08a203e45118a3f142a12fc68b89f3140a08e40d140f9881a114426c8583069a040409e809b1b6a096c26d871d0e421a8c33c84dd0f36145419c82b514222884764885903fa284412d8d1701f209f226ecdb509b2103422884db0e4219e42c1825b143634dc4318d1713f208e479789aa89b7162412d8de50baa16c428a8a0a89b3160c1a6840d020204f404d8db504b6114452984db1b423ccc51b8a410602145426c833689b710342288a530b060d34080813d013636d412d8a2b01720dec5208515056a0ce426cc6a30e3a174c2d88a0c8173160c2068d3708a202e41d144ab820202fc09e40b9820204f405c8535081a34cc09044a9886638ac7b3862e891f3a542a94367858a0a541b38e3b17d91236058813c891703d4122871488b3096c74944298c4219da114c153029e08a21f5c5890ba90cae150832a879b09dc05f85e708520d2c1f48142877f04ac37e43af81f631aa1bbc927052a24b219ec3af04250ca6080813c864b13740d381a9023d0bf62c0813a83e300fc56341ef83de26240fb883a83df07bc0f8887a85bb20bc01f887685b31a1c308806085af10fc77f410382061bfa161c2df008e0b0a151c4890e0903fe07f82a2855f13bc19e830a855307f45e5425582de0a02128c497064a0e7c1548eb90b860c1a127c01d08f60b341da829d05ae132a045c5b3088234842f583d707ba0f7c2ef808b0279089634e8ce70e2e0f3c2e742218b160a02106c2771b69073e1fd8dd31e55073633785030d8e339c1e28dfa839709c43d2411781ee08fc08b41c7846e33ca0ddc589048a33720cbc3cd0a821afa0cace5f0bcd05c67af853f0dd1057614486b4828b3e0c1e083bf0652101c70a40ed890e0512033c491055d013618882cb0535003e0ca83eb009a057403380ed001e05c412581d1043e2dfc5a981c703a62ea45e881c309e905c641f84dd0496094c7bd8206801f03b40ae800f02e105161da8ca700971be42bf400f83a212b46598b8b179e2c2c5868b590046087c02581971db2073c16c8b3f038e074c007803517f22fc45d98c07195a0b2c063848b01060cbc60480ab0c2a329a076c15d16c22da45b1821f01da) (ReplayFast.packedGroup 6 0x1b5c33f860f053a0a6c1868009010e00dc03285f301ce2d8c0c48b60801305cc01381c100462df45ca8009031a030c0318b3281db05cc24184cb099214c40768b7d172a00bc0c5849d177a168c5e440ed819e03ae5bc81d31719033e0cc81891732168c017849d1745021e0438b2f03122cb2043c19103362de201ac4830ca2051432a400182e6019c24180270382008c03d802b0336069404381e3061a0a6c33e86830d0a2d8432786290dae05a40b384cb000208fc075402b96fa00ac0cf849d177a2f2401a8b66810f066c5a6802901ae383203dcb2d166606640178b35093a2d0459580358b4600d2033c4a3059a0084241847d028e13f47694035804a03b2019c5a3090600840c38033053613f42bc86f708a900ce34185fb0af1009e0138bab00662eb40118b7b02b6067c0cc8b31006a2d92013c033004e008c5bd823300ce191c64b802b09262d945988f151762061c08988a080cf05cc0198bad00462dec0338c931e023aec0c48bb717622cc45c985a30946093c5b2406780462dec0198bad0906009c1628173174e00bc24e8bb70c56124c5d8853d0b46115436a867f16ca0094653403380461b445bd402780462dec01386d11759009e0118b7b004e00cc0338199033a2ec459882cd1756324c5db85a31455019e011815b16f500ce0118b7b005e191c0118b7b005e009c5988b65006a2eb401982a7010d00d600e817300462dec0178ba7093a2edc24080350d061a1434386290dae18440338bab02260eec1668ca31761019e0b9818b03422e4c5d884a3059a14f42644035803a008c5bd802f093a2edc2408ca7059a32845d8402780462dec27b802b02be2ec423c8027174e14f424e8bb7006a05cc0c6819f17262eac25185a3098e1b4c36a864f0cfe3b5c5a880d10082005403d8f73061a021c5b2865f175900d60158646804f008c75d8b7a804713dc1ec81c5090a070c57c8ba7004e2cc401480d700ce06941038043019e01f403f863b006a011c022811d07da2e4c18c802301ca116c0bb84a31dea05a2072c54d01dd033e0148ba701ae069402182070a5e2be41ec82c502aa026427880e502ae2e4c5a880cf17620bc407840438086046c03c415783aa1fc2072c1a50052053c0228599023604747d0821f044e03947ad801a82ab0b145d381a501ae081c2978af907b200340448085104a37845a8811b023a03c422d80cf17263e8425781d3044e0fb4161856301220d52078c54d05c2003c1f6816301df06ac0f440cf82ee128c01e8ed4813b0c3414d406783860bdc0e184f7090a07145d38027166205540f18067175e0c6401180d7019e03bc04e845b0302168c29d81570c9a1ae40bf84c681df070c27b80cf090a07145d380271662019c5d783190046055411683c1076a0c4414f86830d0a18a432580f10fae090450b409d9d8e06a41748f7300fd019e18c80d700ce033c011802907b205540778099070600341b382e5013a01ea077caf9061a0c9c190822d08560ed432f86830bea18a45d480ef0ae2037c109406781ae00a457c83d900ce026419085bf0855019e57c85bf1891009e0e18027047a2d92013c1c503862e9c27b815500ce08b401381a70306081c0ba80db05962eba0bac01f090a081c06180d301b60aac5a88baf02ea01341888b930d02074c35481b71769060e2ae8bb8804f13dc0aa8067045a007c0e181c5174e121422d8183059a0dac06782ab05460c3401342a3859a060c00f848505361a1432582a28557030c06980db16a22ebc01b8ecb009905fe25184a11726074c5da40678386019c17b8bb680cf07140e18ba709ee05fc033831902262eac08887d70c8a193c12981a7031e116c0a38b92841f0384770406783862d940e1848509ee00c400f806702ad05fe0c1817f02ea2ec40078baa80cf192432586290c1e0eec16280f10766019c155845b064e083a11ec15503c605fc11e864b0c1e19243148051023e044c011836b055a0eee032800101d50ab60e184f7038a2e9c011811302fe08f432486290c96033c1dd83670062228430785fb058a0ab41938baf059e2ec40c9806717260c1c01c88c906e2017a156c031090a13dc71d82ad076612442bf85a308b50eee1da80f086d7070c17bc5c5177108b61b38b8483c72e040e18baa836b17145c841598d0e184403241458cfe1ae414d84fd0991033e5db81c31811009e00483bb091206d425980cf03c62ee40e18c0b028a2ddc0ac8bf5004e0e0c1da855916860bdc1668a2483c7033c1dd81b50012171c18c81e306ce00c404c8089045a0f64779836a87b32bdc0e18b0a845b00c404c80890a9e15841aa8e3b045a0eac1ec836b8b7a10aa1aacd651c8216f4379835510b61344430435588c20d541b58a3c88c328cc1af8a2e86cf2fc40e18bac83c7168c0f5829307820ed4366885f142e0a1433b8cff0bae29142f78027804e122410381e302e61a14325847e86333af45b241e3876a329c25f8a46819f0eec06785c716ee05140ac8a49076a2fd2067ca3710ca0eec0da800903d60d9c527842f06d6112436086cb0d2a188c06781e3038613f45d78bb90ac2294a0f1c1e306310d9e51b81eb060e29241b38a5309fa0db45b98bf9076a2fc43028a1d1c7619c414282e5046630c408f88cc86cf292451b8d651c7628ac14a83670ac22fd20f1c489059a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c4e04067933e0d340318067135d01ee0ec81d70281019e03d80670b12164c041407b81ea029413384db0271019e03d866f0a2a07f403f871d0d463a5c04d80670506091411b8083923a345c4dc406784b60984033407f8b9e17542d882651362345c48a407b8a2a1a74673850b0dbe089438b809b0b620f3c2ea825b00cf050448a40639092212c4278851007e162428a882900c6339c36f85d50136096c0a0406390a216244cf82450e021bb46cd86dd00c601962d8884480c712e425a899f10a214540fd88290b120c04396872b1be2384438d871d07a20ae433486a31d2e026c09e8141021a096c421821d043215b403184f90ca205a2031c51506023b5c32886530d66186405484e680c309144d6405f9956051a026cd651355011e2bb85751bb50116052826e80871604317841d1ca500f6052835b056a03d470787d0807316cc2ca8d871cee0f744b0854b026900de20080591c1500ce48d891d097e245a015c0a5057e147c099402787fa03dc11d4023915603ec4474021814a0b1c69a4015856a0f52007c32705c500260118027001e00045c2800903c607045be8af515e600545c380db005500560e08b7d15ea2bcc0198b2d002a2d34069802a802b2d8400e8113051a07045be8af515e6020c01b80c70042061c0bc801517122de45c68491095a053c19785b5015610ac30b83230c1a3854162806080672bd457980d700570194012402196c200dc0638113003a017c304861300ca020c57a8af3189210ac19180ab065a0cbc18584ef171900560bc802a801f0024000802703821b445e08bd7005e12745f98b6d1e022fbc2d18ebb1672047c08988cc8013000401381c100460024315815b093e1a92004c00915e62bd45be8b85006200540078b87064e02640328c48801f00540188af515e6003c59681a5008600845bc80450b3201f408e82db07da089c7d04021834a00cc5a682070a7600f4251803902d619543368edf00422e3201cc1a51969003e29d8479059e003c5a6803903a22de402381d91719011e25084c9018a1b4a01cc17d00c5003e028809b010600dc063800e802b11e406180d701a6036c5968b4d170e020c01b853b001f003c5c6832f18be0054055400f965a2d34167800f0057074c5bc40218a9e2e42007c4a302fa13247688c88801300240108b89001e2e1200ac66d0c35003e5be81a709c6003c00a8206804b00c46548df8801f2df40d38039170e014406180d3169a020c01b80250a5e15345c6832f0156186c3368519094a003a012cfcb034e0c941738d6c804332343688bc08003009c0e08023000200940158021191a328c5e2402196fa2e240d38039170e005410380d3169a00840888252805700940288001004e0704011804716fa078c5c48b61023e044c0158b79032607445a68021170e00e62af8826804300dc01084830596013406382d880572d8408981c116fa00842418293051200e40bc802b170e0b2c0ac804c80572d840898af515e6036c0338b7f00f61b24015407b8ade1a9c025406782f203840a48039042e059432886610bee06cc10540658b7a2e42023c0250002328c017849d18062f6c028829316e2047c08983b500570f0446340258002009c0e0802500562ccc7808b3c8057057c75d8bc4804b008c596802300022e2401381c116fa06a406b82070002008c5c4802703822df400ac55d172100260128af315ea2df45968b89034a00a406b804305e2081c01980f100fe01f402280e50205000601381c10046000416282cd05920054004802582b606640cf8b3280132bcc57a8b7d165a2e1c00481a50052081c03f800700fa18ec0218551023a02640228047027a07a4081832100c9005600082cd004e0704011801516c22cac75d8b66802b008c00a81e3052600ac012404b8b7e00d66fc8321085500ae01181b4804b2e3c364802a802b000416482cd09060a4c01381c109ee324c01283b5006a2ccc5e18bbd01b2168c00a830d0096197a01ac0251d762cd4015c5a307822922012cbc91d762d02004c0d701b62cea000c0270382008c000800902b62df2004c00102b600040138023004a2de400481d3171a00ac1888b8701b6081c2b08b908057120c14d853109c61a143708500804b008c0128b2d02fa019a012c0250946008c01380010966035c0158b8101ae00cc5a682070052010c0b18af515e6120c271813d16c200d4186831101322e1c04480070aa20bb416f81e907da019611185dd04f100d601e808302c60a240a4815d053615ac33e864f0be632240b580df01c22e5c10a8210806700a406b80850c7607640ab82c1013100ae01484a309660a4c119817b006a32245a680850c7601047c48099081e334434480c0804b008c004c02516c100060138023000200840128b61001207040cd807a801307040158b328003009c0e080230002115c251800916fa2e54017818b031a12745de8b3300662f22004c0010946115c0118087001206640c48b99005e12740198ba28013008c00084a3094203aa000c173004e07040118009000201945be802b172a00bc03d818b093a2ef45e485a3049e2d9a032c009000205cc24180650312033c5a784cb005e021406986d5013219fc04e4065804600240008b4d00c707445bc400982e600d42418289004e07040a480230106322407686d30daa) (q (ReplayFast.packedGroup 6 0xa4423883ad0032012c109842b0b7a2ddc5fa8bd309ba303a073ce6b00160eb421f80e6820f02543d5402b902a1ddc3fd835f04be00aa03cc07905e9040e119822e80cb0d841ff84bf056a0192078c28d051e102c1cb836e81cf012c41e40df80b2015c3bd40d78256309a063c6430e4218fc351851504da152419c40b584c202b62d885150ba502760958cd4810f0e44735407f851a3c2a033c3f91b2900de07a803680cb17946b940558a2a3032026c015135100e604a89af0072013402a899d002a26a4032807f00ce1364458407f89b222ca033c42f1b061c7c67f8351089101966c1871f19fe0ff44d28eaf1345015602680ad013a041c03280550f0a1e0c6d24065813a041c056878f0f22369202ac0151352015421789d880ab360c38f8cff013a040475088a8809b12ac4cd4039807226bc02684ab1361013622c8015009a12ac4db404d8b62379438f8cff07f60a2c4d14039935e1364454899f133a09942d881ba802b005403380391b6626ac02680cd1a1d0136346807f009a14d46d9899f00ca015413289ea80cb08e4749825b135e0ffc68f84bf0e02145c34e8ce70b6203bc4e0405593d6279c4ef8ec313b100e602a801500ce021c1bf899f016a01342f585ef007222dc45c88b507fe099425f85170b6222b201cc99f016a100401c884f10a2213413284bf00ca145a043c055002a021c4cf4039807201fc05a80f70fa2038408986311e7a271201cc0b5116e279c4f580f703fa099401c40b5846e08e445b40a984ca03dc3e88e870c61021e6bd810280ff164c2c689ea80cf01544cd40638bd6319a01cc2830067358c3e8402383fa099403f8d54802b015402682c5002a36cc031891d1226246c019858d00ce247c4cf82390072347c44780230e01019e2f580f91809018e01689b900c622dc0338e8b0bd6267c4f580f1046e338466c4067933e27640268063116e10044dc80fb1b66279c131823700ce27ac6708ec30cde18c44ef828302320e1c05a81eb1efd019e2f5810280c736cc4f389b9009a3bdc2068ec9133e27ac22789d901e20e1c76189de807303dc2c682391a3e1c04673869d07fe099406980ef1d0e144448c82b30409008e673869d1b66246c48e804d1dee103448f844f01de0e1c48c401580aa00542068451133e3bdc0268023109e20a442188511d06213411c80c680471034227834d08a2267c77b84430046244c4fc89bb1372018c01f89b506f626ca011c40d08a2267c77b804d058a008c48e891f123600cc1ff823904ca1c0a011c40d089e11444cf8ef7009a03c401189eb1b8e271a011c0fb0872110c1ff858d0046037c4f4837b13ba0ad405285228047163411c81fd1a3e31e424c401580aa021c00a88b7111e22ac01180390bde17ac4cf88b500ce22e201cc443116e00fc458858d009a0ffc229837b116622b42c08e28802b021c02682c50802016401c891d122603dc15d8ddf0b1a181c01985ef0f462c5c5898015123100e6043804d00b20b1407387c71686035c01c89b913ce02a45f081a50552267a054c237133d00e604380e7009a114c02c80a9022600e4602899f097e318c4e240a9809a02a44cf40e7809a17bc2f5899f0152044a043c04d0886213c414881f010e210c1ff823f022a114c2f785eb133e2134089820301e212fc073411581ea10e4427823f0b1a01341c8837b109a212c25f8d1f056a1c043fa8ce1162617ac42840a9815227e424689b8815303d467082370151044e4f589bb10a222e472e89e8820709343628be081e3098c13389ba80ab015407840f98b660612078cdf7135d03be15a83590a2a3ab46f840ed817e375a070c059097e0dcc68f87090e1631dc31b811480ab038445480e500aa03ae01689ac80ab03944cf826701c2035c026840100aa213c42684bf04060914073c4230a2d01564cf80ed01c2039406b804d00aa322c073806106f603ba02ac26701ea03ac2d88edd1c2e36ec2a083cf0b1e164432187890f16279c4f1868b0c3a18c4390837303fa015428985d281db110c07680e481af013416281310a5e17bc6d98e7901ae01646f48b4281df00f44ef40ed935a00fc4d140eb938a271c42281fd0915039e24581fd1355039668b891081c3345c48880e105320134162840d08a2130c4cf8267020a08cc09080e5005a0ffc3578c7c81cb013416284c30b063b3426f899f13ce3cdc32c40e1820a103411540df93ce00fc4eb40d7888620a40438e791099034e2c482451a620faa067c10d045d031e6708a8a818b03dc2c68d7d1b7a0aea055c2771d2502860508ce2815318c43e8409d816604f2044c5410b6d020e1b0806280ff339c34e851506c213ea033c1fd04721c52026c0671b4201342218ef700fe276c044808280ff0134033899f1e6631d46b28da10106160c1a6807f13ae212403189d480ff160c1a68ef7088600fc4f3844300fe277c031c26700c5022601f89ea810f212401f884e810703e4488407f90922114428884f109600fc130879b1052026c1944067933e0134206806708a2273a033c04d00ce03e448b4067809a160c1a68ef713a627442218049007e099c42389cb06f62734031c51509b6029409b404d934222a40268da10816267c2218c751e66113c1a68d2100c607f403389d913b609147af89be80cf267c1a6806303fa019c4ef89e1048a) (ReplayFast.packedGroup 6 0x27e1af835d0e790276001809f0ec6043462c83fb0f421eb41ae844b0d96188c138814301363c243a081fd019501e63d687a118b20254060802d07f6000c03c835d08961b0434a80791a2e0d743b7875f060210bc64140798eea333c40d404b881e1d9c78b400398b200043d087ad075a0a3c04e80790096000c20782d7051a3c2c069885f03461d02069cc5b07f60d7c22586e90d961e041be8679054a019412f877880071eb43d0800118b2027403c804b00061c941af86e90145000e3d687a10002316404e80790096034c086824507f614bc1628435051a0a1c148870d071a1bac06085af0e821c8c51c835f060210bc75786bf0d821b0c34e86bb0c6609c40a1809b066e0cd41e883cf056e0ae41988efb096235bc2d586dd025a04bc00e847b0005034e3d08c591f4a01e43d08c590f5a000404e804b0e4e0d7c3748e210ef1012e04a8f050182388404a83fb009628e475786bf190a33f468b877881831ba41a887aa8097012c3ad83510dd101e60008079013a316400087a1075a0a3c2078d6518b63c1416b877d0e76205c12181f91ebd027662c80010f42027403c840f1aca316c78287c90de21df439d81f9016a0ebc3b940b5888204046da82770b3d01e63d98c7500f1027662c80010f421eb43ca828d0522027405a835f06a20e3439c40b584ba08e41fd8ced0895027611c858d07f60a340058019051e005c00980950736021c33986770d7633fc2d58c511d5e12cc17987fe810f097403fc23904fd01f6784874080f30a34005828f0026102c078839700f1019e0288e0080cb04046da813d04b6026c209405d84ba0272015cd870b721baa000c7a10f5a0004015806700ca20543fd83f900ba0492032c06500fe1e84000802b00ca021c03e40a98ee600fc40140878f5a019c1fd835d08961eb403386bf19ce3cac04380a39e121d6a043c245061e028a033c7f91032204c1ab86e9013d019600087bb005600040328f0910160e7c3d6828d08da11a429685f1188630e428a8efc80cb1e84000802b00ca3e7c3d6846d08d2021c3f7880d097e3c2429685f100ce2042043c7a1000200ac03287ad010e1fdc3fc835d1cc61afc6738f2b01473c243fe408780561e8400080650c7a1eb403e842d06ae111435f8ce71e560254043409f9e12206a043cf9f074e3c242f88dab103501f601580011f3e3b04784846d08d2204c3d688170a5a17c4033c515188d01963d688151032203c1ae8e6300bb1afc67380b500b9016e07b87f4805700043d0805b00ce01f403287ad0ff6207415a8359016a145438d871d0c661a8c3888339100e026c04a813d1a2e1cfc01580f30f961d6411b87d080cb01f47cf87ad010e345c015809f04c23cac28a871b0e3a1a3c3518d5701461c9403287528147145412280d30f8a008c39b409f8ffa1d043e6875b03fa097416a408788da118c04a850f002a07d40438a390ffa13f425f8c3d01b630b2043c1f51e56145438e8d57010e1fb41a98542810f0d646a2407d8f5a10d414687f91032206c15a83ff1e56162438d871d0e3e1aec351807d012a2014180834f066a026c68d813d13f203cc7d886010ae60ea4790880c80fb206440d858907fe1eb415a8d170e7a27e411c80a90eae00ae206802a80cf016c22180010f421eb403387751032206c795803f0e3e20146658e170eae3b24356873c80cf016c3d087ad00ce1fec40e8777056a0d6405a85150e3a1c7c3518ccb06721c4470b80a5100e1d64764873e80cf11b4000846900b614b47cf87a10f5a019c3b6877906b212fc7958515164a1c6c38e8c3f0ede1a3c3518d570726019439340678f4211b4000846900b614b47cf87ad00ce00b43d680170026030425f8c0116ae1454052874080cf110c01f87fd0fda3cac38e871f0d46332c70b87531d92160c39b834d0665016e21d8291075a16cc21540018016005c0008db3010e0262025c0950ea900ae08083f480031e9c3d9804b0f5a0fe475786bf0d3a3c9404d8ce7085e1e84015800100b61f2c6c1805d9e12207202dc05b1b5a1dda02dccf11c422072000c3f91d5e1afc6738f2b0d3a3c9404d86c30d820c041ab8001027a0ca41ef810d085e3c2418b88110f9a367c3ad400187f23abc35f8ce71e561b0434a830106ae10bc146846d002e01243bc85e917ea06f43af8001063500ae3d9804b0f5a0fe475786bf0d3a1b0c3478ce706020c341ab82b50f420a340058013074200ac03e805b1e56027c39484c500ce0b4402e82950e4a3c2c42f409f856a3e2c6b087810eba2cec10680df0e89016e39f877f00b62cea015c3f91d5e1afc34e8f2519ce027c04d873f00563c2440e8d831b5a1f2a04fc3f91d5e1afc67383571e56027c3a085e917f9027e1fc8eaf0d7e339c795869d017a1444361868f06020c341ab82b5051a0a1c23880191f16027c3bc82010dd6028c2dd85670966019c16880591dfa3c2c3ad40a3985607cc089409f87f23abc35f869d1e4a028c04f8357056a0c047c580bd0a221b2c33c86c30b6617a45918c390bc63f04254829704b60844617814b01c609fc2fc8239048a03f2025c7ab0f5a1e843d981071cd6143407381150ac20d5c089846d002e06f400584630096058477741158f5a0d5c089846d002e06f40058463009605845948b1b03862c72089c78d0dd21e42025c28d0016))) (q (ReplayFast.packedGroup 6 0x65a11dc88315ae07cc1084235913600fc47c422d84c2151a101c261040508a62f585ef0b8e16f400a821503f7126c2de85c70876233c10f81fa82ff03d40bf422790aa098479587210cf23cd443142259a2e1b12111c5c5060d085621d820d012a0854122821f842e345c126421797ba2bfc18e8008842b2084109c8bd04c23cac66186aa841b08341228d43042207cc0fa8871005a2512108c2451a86122c491420d841a07cc0fa8821005a226a106c8bd01122242105c589007e3b7453c420583e605fa0ebca3703ae28aa066c0cd089d064618081910e31080e69e8f2a83f724d47d28a0e83f3255401f8ab8839b073444a41f1827e0f7c22741258806091407a8124801b003473441ed9d1236920f4c32904f207a20f5cdd1027905e60bc83db1d7d079e0c5893283c73dac515406b80d6241411b8a7083b303ec2c98d4080f701ec1a541d79bba29020e9c0f5007e09146ac8a38806703dc11b803304fd05fe095817e83a307c455a41cd91ce00fc47741c5906220dc25f8834838700a46fc41c1950200b449f414783ee03ba084c5b1028e1c64084404b90fa21e443a804b10f506fe4a9894d1292012c4a841bd90b2012c42e41b9958600b442f41b7860a0caa0daca1502ca28420aacd831b3e1c6a025c5890a2a012c15a81548097162421b84bf00960ad430541b38e1a218a0d5c35901df12fc07741a99bee20b20d0c1f303ea22320cfc309121906762c68239089a16a20cdcdf710a5065e2f785eb12b50656202828d000202d468085c31d7d03be28a85450dda1a7467380ee832709fc63c86dc830b109c1574055830a215a018c5eb00a9003e018800e818b100c062419188620c5a051c3730145031e2d880c681ff0f9407f418d822214da060c0c10b4d00de1ad803683170914448418991c6097c44f4187847224820c2c23910a5060e0fe808882af0a3c1488156830309dc293417f84be189a0b3c2731f8a08a40b340ad84c23aa4056408984ce02220baccc502e905f61bb8928823308dc08c417b846609ea0bcc37b1b9105de0fa81fd109d05d60f68234826f09dc0318e99000204da0b5c5b30bcd059e29580010a51032e21480ca8103020434c8fc282cb0dcc025868f080601646a54163879e3822010c515004101ce28a807280cb0fec032415f9cb60f2a0aec5410d7e0f2c1e383c51a9d055e1a58000823309941fe827f02ba071a064c3fd19ca08dc0ab80f70e361c7c3198cff02320324225415d882a162a032c3cb19d601920adc1fd03aa2f2a0aac41b02a905660fe8d5e82af339411b8d9080af07e412080570502337433983d3078a364a0aac4191c21042613680ac82031034080812080eb01d44668109143904e6148813882970a3c1488343000104e61478139000105260578e58828f10d47a0413987120d12099c139026504de05b8140826704cc60a4135826a04da0a2c009028e05145e3414780122eca0a2c1bf171504de09b8c168273308460881c1183104de61481c3183d04d609a8c1b037e308a09ac1c1182504ce6128c1c80ab01546c3412f8b1a366a096c587079e373a092c67b0231048e4408acd014a255a08ecca50732248a00ec01d0371046e1d8833c822f0e1c6ec411585ca344a02fc05f08fd044e1eb8f84821f090c4864109848225d2083c8c3112200fc46640fd84ce0732078c25f032d039e1fd856881c7100c08b40df8bd23182069cf1f000103067818000816b366400040a387fe043a04fc353164902061b682d280fb0fe4092407580ea091a03cc267024501ce2e78d29083d019e0fe862705020f1c1ba406384ee14ac05f848f079a17640ca405587ba2582025c6a10e3603ba011c009178d00060008798800703d4052835f00e60422000c04b0006316400087a10f5a015401187b3014a1adc32187211e56368401f8805147207f477b846f0ea9008e0118d170ec50156011804b0006316400087ad08da11a4040806300ce1dcc667852d102e17c402a40679e36346c3934063807e01e478d8da10e71008e025800318b200043d087ad0046019c01f80791e361ccc6e3806280f31cec04a880280c73c6c39c80630e81019e3dd80a50256097c1b081fd0de9008e025800318b200043d0800b0032005c009802313f21d943e4840b1e3602d4399874b03fa09147af80d28047000c3dd87a100023164001804b00f2097411c87ad0046019433986bb0c66019c04f840b1b0e16f43754067851a0a3c3b9877908163bdc3a18d7d00ce0aea03cc08100f219bc6738f2b00fa3c6c04fcf09102d020639e8f1b102501e612e81e70e623c6c3c3406583fa0a0a025c00318b200043d087ad0016006400b801307f6012c03c809f0102103c05a844b0d7e1b2c33c80a300ca1dd43b2872703fa08e414140a3990a097c714851f0e65020604f83fb0102112a03cc04b18b20fec3d0800300021eb4016809500f202043738eaf06ba2012040c28d0d7e339c79580a319820202051c6bf19ce3cac05180c101a73c243e640c1848a027612e8cee81033c24408407986fe1d8a032c00b0032005c009825b04ba36d43b2404b8006316400087a10f5a01e42078f0d00960fec04f844b0dd21b2c40d874103fa0194040877880f331643d080030f5a01e404f86e9014631641fd87a10f5a000c04f844b0d7e32143748cfd0139) (q (ReplayFast.packedGroup 6 0x215c0528a14805f00342f78021003e00bc20685830b2e0d341c5837f020100be0368894804b2a040688abc804317bc010802f18ea00d45af8c75001a267c2f585c7003e110c68980410452046c0e084fd124a00b45618aad052a00941b28abd070e30da020c5eb008100d62f7800d143500be006899f0bd616f42e380210bde044400f843b088600d406a811b005e13f458581c281030c0428a8080804302542f78111001a007c028806d0b7a17ac4cf8da1048e035406b885703ee008454180d1157d008650a83610041035e4a98955105e25340b2894881ab2b1c1ca895081a3035c643810880db3684002400d803e003403680d101aa3cdc2f5890b005a227a06ac5eb003e01b402f80d10bde003448585c70b7a089400a40d181a200342f58a5681a317ac00f800d00da0344016893481a30914028809f04b609fc3398633096203cc068813c810b3e9442a406d8bd617bc006844300da103404280150342035451c8935007e295a06ac597126a219c5078641148502161bf806d806a17bc0068015010a07ec036408592122bac5518fa512b501b6006824f121500d600f85bd010900362f78035001a005452981f50481017e2c180d5065100d62e680350a6a00042f78150806b003400f843b0b8e16f42f78015023e160c02f8207034a01b47a9803480bf041402f41358b62096208fc00d0bde005408285bd003e0904042c43b000a368401480991bf202141f1813c820b05dc0f9888a80230414115400d803e00442c1810f01b20032087c5c51ee50036008800d003e110c2f78015023e043c09a803f028a28d40c18a02826b20ac496892902fa24c4639843119f1043e2c1834d088601dc79986af021e00fc1338135048625aa09ac27d0cde339c7958a02821f043c0a382610269051e4a18941128a06bc487411f802a17bc2de80110b060d34206800d048e0e2c08f8267028e3cac39086790d5606f4431414782f6282a08fc82b124e24ac08f8930826b3cac3908679045a3cbc41a411f83e606aa008c00d002200542f7802d0316047c091c22d1261047e0168922802300342e385bd0bde005410a8196801b0dfc2e6800d0a6a00040088150808314d40008150802317346d9800d803e00146b285c70b7a08d400a4005800a004c2aa40058aaa00340028011008207aa084c361199904060df8954813f050406a81f0804b04ac084401f804a047c00f81230bde17142e385eb133e04d418382330202027c29a808d028e08a204fc233020231d404f8a13028f13f4618409f91de23c447388e511d2027c46a4101820201e40e04135812a047e091801f0466047c0808d17022d047e0a3801f0466048c22185eb0236047c09a81cd124a082c50e414782da368400f8233024617bc4cf85bd0bd6091c0c281011436051c42b81b5143d06164cf8233023e04d450d81471f6e24920a3c82311e223944748425028d047e119811f022d05b60918a1c828b216c01f882a826b1034721411789c2313a080c40d1c590236477802d1129007e2f5801f004b048c2f78a1a803f007c2e385bd002a040410f401f842e048c2f7843b0b8e16f400a8025003e31d406981c1044601e412980950126023c11484fd03fe05b408b8f59011a18ac7ae845d08be14b40f281ec811b05140468c9f09e610ac22f846709ae11aa03cc4431d9201e408dc1f9159501e676482290b060e1c1a6840d18ea030c0df802d037204ac0848abc805f252c1058ab6803f17bc09182170b8e16f400a80250876215c017825302e601e40d38199031e046c004801e823702340e4842b07c60f8408d823080f307dc21d805f80462bec18e402f881a06b2012c24d04f201e420680251a1e08a427e8be6804b09342c1840d00f209e4125843b1ad23d546248035004a10ac04b802f011a061409a81a7031e0be40f4833f0745011650b89ff13de284450a83f30256011200fcb8b167e2ffc5cf801f00bd054604780930a6a02c46e681eb01b6054210bc43b0b8e16f410b801484532adc016894a82770b7443e407387a601ca03cc07914b22992063c12b018e04ea03cc07904d624e2106c87302fe20da0ecc64111fd05ee42a892301062812091c20d0bde17142de801502023dcc77b81d914aa07d40918ec9147213f449a8ef71d9228e42c1838718ea0d340168ae7154a2b54570843104be0a5418083150d3619e40bd811e82473bdc0ec893503b210340d68ef714aa07d42c1834d099a047c119827d0cde19cc64286bb024614e45524123990a1334221803f147236841238a0f045216343878d1f024508a643584d514d5076677b840d03b206b40fa84cd023e08cc13e82290cde339c1378d83124509be49b8f2b127508a60fa827d0cde339c67089ed1e5627ea0ecc40d035a27e449881d90472294a106c20d0452171c2de801504de087c68d8c4e84df17bc529824f83ea17ac11ec2410479091e2cb8305022509064998089141908f64ae817f154908a6466820d845217bc2e385bd0bd600541068235846a089211dc867045a2152112c23b044a233c11688bc8477232c11ac245043f10ec10f420d8bde17ac0cb802d0419065e2f58443032e08d411d803f041b083449a423b848a07d451c822d0916250211ac235007e227c0c5822d112508d651c88d9098208b20cbc443046a17ac11d803f041a) (ReplayFast.packedGroup 6 0x9fa01cc911003f007c2e68038803f007c2208059134e22a42048f730b7e387a021c50d0085007e02683fd00b2269c4cf89ad0b12016c1308265108a26c40e589c106be112c36186bb0d1e18cc36e801f0ae6017a02dc9ad133e09142c4804d02de02bc07382830dba15cc02d899c80bf323c4de405b80b2269c02681cf0dd210bc29f8841134626ac1b8835f1a0e03b4511403587fa00d421083b880b301341f8842d088e1afc673899f133a3cac4d6404b94ae008c499401b8ec21d8c00d404581ea0ac4094404386f206da01eca4f06fe00f2020c42f09a500f6093892e806f097c355403584ca0322018c6c5022d00be1248d24805302fc00080b68047099c011401d9d620aec628801c804b02c4049808f03d5008e33780fd190a339c20b84151e21008612f81751a09007e02c8dea802b07cc110400d8012302a003c37300b21aec34786331bd6028a002c00d000a001c00f8ecd117e022c5098925031a2872006c0071d720034002801f0116001c7668443020d0036006802f000e007c0028015004600d4014808b0886009467e863f0d46008477c80310a2200fc51580bd148100d6003801f000a022c00a8023005203e4498882b124e05f463984fd1df20d946208c3b04a23112014c08b146a07d40144023800a007c0458db30bda217c1fb83a91056219442e885910aa0ad4011819a805f003400a8005003e022c2218c751aca008643181f5005220ac01f8864801b0054002801f000e00bc0f9808b1d9a110c0108029001a009412f8cfd0c7e321430f866f006a078c13d4025807e2832006c93112660034493402183e617b4012802104be33f431f8c850d4619bc0eb824504f500865068a0500422802012c5ed004a24cc496892b124e05f4201843100b2156a012c0c3004a28da017c0071ced00a64948a3708de280a012ca211252216c4618021145d0016003801f004a00146918ef91d72114c1a6801514ae31d451b802915862b445718ad9015a2a6a014cc75146e10c45158a5314820a5428a84fd056a1a4a002c00510ca0096002801f000e009400a8ecd0052348c0168935124a079c09189228053110c0a24025800e361c1ef813d0162001c6c3840b003e10142298ecd000a0054433885710b6208442f834d048a089c42a8859070a3cac0c8885c800b001c7668029143a00a445f8029003e001c0128eb9031a00146c3840b005e2842002c0c3129e361c20580051f322aa2017c29500b2030c6f48e3b169100a601488cd0052001c00a81f3005e08f201ac0591bc500be0618d870816001463f8b42805300a400a8213119d00a600a81f3048a007c003844303a60a1433a861f005200f449a402988a6361c1a683df0d2204f2012ca13003f001c766801e804710e407d858d190238a200fc0071d16007c0128856803f0094410802510ca0094011804510be0ea4014801f000e319c01b8085106220cc0e28435056a016c0d440298d1a008e0128023002a00dc01481f5041a091411d402994a620d47d2887080470094003843b08a6361c1c883d707be04fc09e8029005e076c0ea801503ea008a014c88d11160914113884c804b009445f8041006a001c633802500be109400a81fd00da010c02580690052236a025c04b113101b600a803503fa001c21d84531b0e0f5c1ef813f005e04f40ed81d5004501a60fe8083014a06241df88e28087010c479404b913e03bc44e404391ee020c44b40418b66001c2298d870642044a01ac025006e232a014c1f301120762012c007009600d4020899f03ee00a40218059124a00940108a1480bf001c025c37b08a5010e00380428053001c6c383df027e04f40368041006a012c02c899f03aa00a2025c0070082010e6338a108083010c0208035001a24cc00681fd02fe2832006c059080209140064043808200d40fe800718ce010a022c0071d71010e493817f1401010601a80071b0e0f7c09f815b027900d60038c67006a010402180451556254400f8abb00422b1a00fc007003d011601a8043000e319c529801503e628a402c81251261010e00380411a220f7467a4041806e295401a803701aa005452981f30916080c4a2403d842207cc00a4037800e39e201ac00708a6361c1ef813d027e0f5c21d801503b60024605802f863e3752014c1f71689008615a835b086a100c07a80a5007a00dc6f685a10085007e2958178801b0dcc7a580e1097e058c3394007805231d4003801f001a008401780691eae160c1c3839d069a017c77b840d0886040401681d100f22a02017cc7511ca239c22181cd11de027c29a825b11d20ad4055853511d223c42c480a70bde23b2014c0070042003400f8443005e3bdc0e6874f005204da017c02f021e007c0178583000e0454006843b0886171c2de85ef133e00d405c8a13124a074401f84fd155a2b0c14a8b21038500d6006899f0bde16f42e3802f000e007c21d844300ee01bc79981ef040e0dfc09d811b142600d40e884fd163e37e201ac94d129e25442188080800f008400680071d920e4c066808c800f008400680071dee22fa017c021001a22fa003c5ef0042003400f8223005e22fc20685830b2e0d341c58a1b000e21f45658aad15022af42d8826d014a01cc0634007869a001c50f80450095001e50d8131133e00440f78207000e0bbc1758ecf16ba)))) (q (q (ReplayFast.packedGroup 6 0x24bc1fd804f0d9619e41428243033d013e0098c5107960132023c9250022009c08880470d9619e402789351c42000c0fa81e70509013e49289231e4616c40274047800a24bc49283fd18a2111c225892d082a10bc4948047126a3c8c027c1bb1265011e002892f0b6632fc493851b00fa0d5c41580030d3e24aa013c005125e10cc490804f11220ff44928237023224d40138053023a19bc339867719de1aec3198cff125a111c65f8411008e24ca027c011124200144978013124a013c01380591ee616942d685731056249c0f983f9033a24ca02cc005125e24b462886cb0cf2014e49289211246021c499404f926a24944918933030e350a013c0111252009c4928005125e10bc00181f506d224cc1fd8187088a1b2c33c811d04f9013641585a51259009e4928933030e001449783fb1cfa16cc494842f002617a467a811d004e00542e5882b0ae60af474d8474808f0314493400180260002020c00500d6286201fc095005a28da012ccf1085a10bc2a08ac1156a1afc2d6851b155500060008024807b00040f540398002060201ac0011f5100ae000810a805300042ed40278002142200fc0010a39006e0098dc10051004e009879c8033096c06e401787f6099c0a44013802e1e5c00c87c104c2004c3b08cf11b8e008c21687930f5e09fc119801b1a8e1d1a00dc79700321f0400987611efa1ef2009c01b06fe004a00dc0170f2e00643e0826104fe05bc3de40198f2e006c00f876100320dfc3c9874704ba08dc13f401f80361e5c00880370e5e00b43de401b8f2e006c3b0825f003d006e6c5801a803f000400b867719fe31443d7866f190a1e5c00d812b01d2335c68286c70e8e03cc3c9842f1ee63c2c2cd87a905420e3a00dc797003e006c00b87c100061d84078815d06d21cbc04a87a8803f1e5c00d80170f82000c1bf85b104c21d1c1fe87bd048a05c428b401d82b20f2a00dc0030f2e006c3de8017003a1d8400c837f0f261b1412e806501561cba00ec01707f600b412f872f00ca1af40af82330e8e351c3c9401b8f2e1ef400185b3002e1ebc00d876100320dfc189809d0f25006e00b847308ca00b412f805d0e5e1e4c032823302cd00662cd814f02a609d40868230802f00143d840138f7a09143a34003802600043db800314aa00644988017004a218a00bca530006295400c89311436005c465803513f2072c51f835f0dd2282a001c0171196286c529801b10c6000c49886bd1415000e00d88631436005c4658a53048a0ff42198063147e0d7c22586bf0d86199c35d8633000627e407b80e318ae0aec2c68d0d1afa009c2b98053145211ec6478a4707521ac415b84c90da6193c31c81690436087412e820e8007018c51f82770036218c00b85b30005006e529802d015624c2001c59b02d61444529843f1436232c1fe87b90f6a000c1af89310896043435f86c302861a7435d809b03ba107c19c8337025a05cc51482b3056e0c0c6cd86dd0682011c523401794360dfc498801914aa282c12f85b314a600b443180170d2e27e41f78a3e802f0dfc4988a0b025609a47148cd5190a291c35f85d70a36005a00cca0b0b6204ac50d852119e21afc217842d146a291c00c88cb094e294a00cc0010f6e35d42d688630a3628a200bca290b5a28d2009c0051499003604a803d000231d4206844f1d9a36cc2de809301b2036c6b681211eb203fa005c0f7047e0072000c7a100161efc000800d0f66065400b8762801b002c3d98001051a10140158f2080171e643df800b0ae6003412283fb0bc23c243e1400d80020a3478587488017000414683c08003000401c800b070a007a005c00b0072110c0068f090002004c40e87eb0fc21d0440d803f03fa2024237837b0b061d6a009c00b0072110c00080130fd21f3c2c4803f1dba1f8c3a8837b0b05004e00580390886003400080130fba1cd43ed803f03fa1f4c245837b0b061d32009c00b0072003400985410cde00dc0084017807e1eaa009c44300021cfc79f803f0e3e1ce4665837b19fa160c392400b80b2002c00c80170026006a01cc0591e1200e43bb876b0ee21da43bc81a30ee500e678487c300721f943e78edb0fcd00e60068f0900020a3413380410072319402f804d0e76060c3ec404d81e21e6201cc0590072013a020c00105220a3c1a6814b03be14942f88bea8073010467887cf0faa00e405086bf0a2201341e1400d80020a441a380951e1211b423180d30be2143c0058019002e004c0088ef100190166000800b05220064147801708c6004c02c809501660d2c09c83291b5a01840088ef109d209340b08031026501860008291051e02fc03d405f90321f6c40986e910350166005801701321bac0008059016a0dec2dd845280b33c24146800118ca004c00c801700163bc4008843d05220eb42f88dd50019013e0548814809b026c0ab40398082112200fc525029500464d680111336007c1bf8911009a013c4cf4011803e0dfc4888011135e01342cd899f133a04ac12f89ad005a210403386971356037c4d2401f933e013445483fd135a26747d2806101ca266c12e80870b1a33bc33986770326269c35d863319fe15cc6478d7d0576112c16789a0802300e400f8059134e013442089ad1cce266c4cf802304ce129c15288a912be1024008401f803e03ac488405b8046) (q (ReplayFast.packedGroup 5 0x642f48013001600540138a0d00220f2400f89611f720f744fd802112ea0ef410080c1001e159200cc015004e002c50680110096295c01b8cf110ca10bc01f4017802a009c005801714ae292476d8a0c802f0054013800b0bd22924506805d1cca27ea00ac0150466005a00ac01506fe005c01880cf00e9005e1bf8017008e002c00c8865003a000c6c58014803302ac00a4017802a004c13b802a802b002c52b801500160dfc466401580160ff408c8017085e28344fd8261002200542558864802f002c751800b146e04641fe800b012e28344fd886504c216c400880570d5600544ba866f0cee105c3358cff026a095c62581b10412000c138820100360782005c02907f6002c00e8003002e00640138e73094e3e9401789ec803300a41fd800b003a000c00881f31dda0a1433b8cff0a36175c373835f003228145038a010086280a00cc00b005200440f983fb1dda00740018d431b1600cc5254017802e0dfc45e801706fe002c0148d43119e0fec00e8d8b0005005e01483fb0016007400180271ce6006400b827f1176008c71088ce802f009c01483fb1ce6002c00e8003002e15cc7b9801904fe33bc01189f51c42292a00cc02704ce014a00bc02700520fec005801d0006005c00c805384be0474017ce21141d00661fd8380801700a40058027005a215412f8d51025633bc41083b71eea217a005c0010032219c1bf88210016214c01481b3002216cc0fa8cbd1dda171442f8c8f00a5002e42a802901ee09742c68087032633bc33786730cee15cc42f8c8f0cce1aec3198cff10b2086409784bd001500660148019005e0dfc0138f2300b500660148119094e350c01389ed021a006409f402f8052350c45e4029848a00a41bf8031005e12ac410402f80520dfc122802f119e22f4130816f0d560042017c02906fe00c4086810300e900a6013824304720fec009802d005e00c402a896300220e644f6801503e604ac216825500ce27d44fe8029000500be013802d048a08cc017805f00c222f44108011006e081401180f300b101866a383090022018442f886703462152030c3fb03e6005412a842d1495017e121823307f601d441c80111a8e0054216896e805f009c121824504b6097c45e802f12c90166117849a80a70fec00e830f10b100ce009837f0002345c015803104b609dc52b88cf10ce27f43898193006615cc6478a2c809b0dfc45f8857009a013e68b89ee809b055468684071421011e1f883fd118d009e0088923008e2244013893512662494002892f1e561c7c67f8203002607cc628804c804f16cc0138df5008e22444928011000624cc0fa8027000a) (ReplayFast.packedGroup 4 0xdfc46482bb149d00260098009012e024401e4009800a001c50c834d028204f408689f706fe2324000886104b6000c0fe804104f619c434a83e907c628cc1d286d9193e0044004859d00c6071c5284007801627fc0078027143a001c50b8015143e02ac00589ff001e009c0088a1d000e285c00a8a1f18a21b2c3118857002e28541af8d8b000607dc34882770281005e0078063004d0056216800b0db6013a003c00f004e00041d5800b001e009c4ff801106fe22fc2208a1d07f6215c00a8a1f0b6610ac17f8017088e1b0436186951b16001c0018fc31425005e1d5800b002a287c2d9885706fe22fc2178a1306c628541af86e70d86001e0098d8b0072000c2e280071a0e284200ac00b0099003e00589ff143a003c50f802d10ae005412d826913de166c2d98cf50bce005c288833b142900560058a1d005a215c4ff800f143e0fec34b8a15002e00545098f770d7e32147148e2113dd005e0058a1d001e287c1fd800302be00ec4f7401580e20f9c06f400f8256002c2c48f3f04da011438f88bf19fe00b442b86cf02ba1a5c01285d7013628546eb8a1280170054013800b0022003c00181f5002e29240a68a0c802f0044007800303ea0054013800b0026283412f812b02fe019c46685a510c9003e0098019001e172401a400f802e))) (q (ReplayFast.packedGroup 3 0x2e0038005000224bc50c8011001a282401b88608013001c0028a19000224bc07d80090cde321466b8a088013001c0028a4f000224bc50c826300fd000600280070012133c004809b000e001450c837f11920004430800b000607f41b08a4f048a032c7a5400b9b16001c0028a1906fe345c4fb804114a2099450485b100150026003800514320dfc4648009048a293a005c007000a286466d8a50801300246c58007000a28645048a511a86293a004c005000e00044308a19000607f41bf88c9028204f412d83df01e60fa408689f7008209ec33986bb0c661f4451380090016014417d84b3025e293a005c005000e) (q (ReplayFast.packedGroup 2 0x14000892f1432293c00188c91f4a2822001c007000a293c004800314320004497804910c207f4504808905fa0d2405d8a508013001c0028a19149e002c00488c9048a001c0028001125e28646a88a088017001c00280010dde24ba004c00b0cde339c0038005001227dc7108007000a293c5288de71411) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21447 : (runProg 6 (evenMask 217) (s21447,get4 s21447 0) p21447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h87 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s21447 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4628,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1234 87),(R (R (R Z5599 u26 26) u90 90) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2251 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3327⟩,⟨⟨Z193,Z4875,Z193,Z193⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5714 u93 93) u96 96) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2527 49),Z3635⟩,⟨⟨(R u107 Z545 107),Z5043,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u45 Z1892 45),(R (R Z6262 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2755 u62 62),Z3858⟩,⟨⟨Z1004,(R Z5368 u93 93),Z1004,Z1004⟩,⟨Z2081,(R (R Z7297 u16 16) u80 80),Z2081,Z2081⟩,(R u126 Z2978 126),Z4312⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4738 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R (R Z5617 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u45 Z2310 45),Z7593,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3397⟩,⟨⟨Z305,(R (R Z4939 u26 26) u90 90),Z305,Z305⟩,⟨Z1768,(R Z5746 u93 93),Z1768,Z1768⟩,(R u49 Z2576 49),Z3683⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z5235 u26 26) u90 90),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u70 Z1973 70),Z6638,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2821,Z3886⟩,⟨⟨Z1030,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1030,Z1030⟩,⟨Z2097,(R (R Z7317 u16 16) u80 80),Z2097,Z2097⟩,Z3061,(R (R (R Z4432 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4800 u26 26) u86 86) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1430,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7836 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3465⟩,⟨⟨Z348,(R (R Z4982 u26 26) u90 90),Z348,Z348⟩,⟨(R u107 Z1827 107),(R Z5775 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2646,Z3759⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5260 u93 93),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z2038,(R (R Z6777 u16 16) u80 80),Z2038,Z2038⟩,(R Z2861 u64 64),Z4048⟩,⟨⟨Z1099,(R (R Z5457 u86 86) u93 93),Z1099,Z1099⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z7336 u16 16) u80 80),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u126 (R u94 Z3193 94) 126),(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4833 u26 26) u90 90),Z163,Z163⟩,⟨Z1576,(R Z5659 u93 93),Z1576,Z1576⟩,(R u113 Z2508 113),Z3555⟩,⟨⟨(R u1 Z414 1),(R Z5008 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1873,(R Z5851 u124 124),Z1873,Z1873⟩,(R u49 Z2682 49),Z3816⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z5324 u86 86) u124 124),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2059,(R (R (R Z7173 u16 16) u74 74) u80 80),Z2059,Z2059⟩,Z2886,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u87 Z1195 87),(R Z5493 u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2233 107),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3260,(R Z4552 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R (R (R Z5603 u26 26) u90 90) u93 93),Z1254,Z1254⟩,⟨(R u107 Z2272 107),(R (R Z7393 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3351⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4893,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5721 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2531 49),Z3644⟩,⟨⟨(R u107 Z554 107),Z5053,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u109 Z1931 109),(R (R Z6272 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u126 Z2762 126),Z3862⟩,⟨⟨Z1016,(R Z5378 u96 96),Z1016,Z1016⟩,⟨Z2085,(R (R Z7302 u16 16) u80 80),Z2085,Z2085⟩,(R u43 Z3005 43),(R (R Z4357 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4769 u86 86),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1407,(R (R Z5621 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u109 Z2325 109),Z7663,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩,⟨⟨(R Z321 u23 23),(R (R (R Z4953 u26 26) u86 86) u90 90),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1778,(R Z5755 u96 96),Z1778,Z1778⟩,(R u113 Z2602 113),Z3691⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z5239 u26 26) u90 90),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u70 Z1988 70),(R Z6700 u64 64),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u87 Z2831 87),Z3988⟩,⟨⟨Z1034,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1034,Z1034⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7321 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3075 u64 64),(R (R Z4438 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4805 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1447,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1447,Z1447⟩,(R (R Z2459 u16 16) u64 64),Z3493⟩,⟨⟨Z372,(R (R Z4986 u26 26) u90 90),Z372,Z372⟩,⟨Z1849,(R Z5785 u96 96),Z1849,Z1849⟩,Z2651,Z3763⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5268 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2047,(R Z6868 u64 64),Z2047,Z2047⟩,Z2871,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R u87 Z1176 87),(R (R Z5463 u86 86) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2216 43),(R (R Z7341 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 (R u94 Z3202 94) 126),Z4496⟩⟩,⟨⟨⟨Z178,Z4844,Z178,Z178⟩,⟨Z1584,Z5688,Z1584,Z1584⟩,(R u113 Z2513 113),Z3575⟩,⟨⟨Z474,(R Z5014 u96 96),Z474,Z474⟩,⟨Z1879,Z5865,Z1879,Z1879⟩,(R u113 Z2708 113),Z3823⟩,⟨⟨(R Z959 u23 23),(R (R Z5343 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2063,(R (R (R Z7177 u16 16) u74 74) u80 80),Z2063,Z2063⟩,Z2890,(R Z4212 u93 93)⟩,⟨⟨(R u87 Z1200 87),(R Z5505 u86 86),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2239 107),(R (R Z7375 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3292 126),(R (R Z4580 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5608 u26 26) u90 90) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2298 45),Z7413,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4924 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5732 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2551 113),Z3656⟩,⟨⟨Z565,(R (R (R Z5209 u26 26) u86 86) u90 90),Z565,Z565⟩,⟨Z1955,(R (R Z6288 u16 16) u80 80),Z1955,Z1955⟩,Z2787,Z3868⟩,⟨⟨Z1021,Z5403,Z1021,Z1021⟩,⟨Z2089,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2089,Z2089⟩,(R u43 Z3016 43),(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4775,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1412,(R (R Z5626 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R Z7762 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3432⟩,⟨⟨(R u87 Z334 87),(R Z4958 u86 86),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1782,(R Z5762 u96 96),Z1782,Z1782⟩,(R u113 Z2617 113),Z3716⟩,⟨⟨Z724,(R (R Z5243 u26 26) u90 90),Z724,Z724⟩,⟨Z2008,(R (R Z6766 u16 16) u80 80),Z2008,Z2008⟩,Z2841,(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1042,(R (R Z5443 u86 86) u93 93),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7327 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3121 45),(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4812 u86 86),Z141,Z141⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5646 u26 26) u90 90),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R (R Z2484 u80 80) u110 110),Z3500⟩,⟨⟨(R u70 Z380 70),(R Z4992 u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1858,(R Z5804 u124 124),Z1858,Z1858⟩,Z2661,Z3773⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5273 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2051,(R (R Z7055 u16 16) u80 80),Z2051,Z2051⟩,Z2876,(R Z4084 u96 96)⟩,⟨⟨(R u87 Z1180 87),(R (R Z5478 u86 86) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2223 43),(R (R Z7350 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3234 u64 64),(R Z4522 u93 93)⟩⟩,⟨⟨⟨Z184,(R Z4855 u93 93),Z184,Z184⟩,⟨(R u87 Z1615 87),(R Z5699 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2518 113),Z3615⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5020 u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1883,(R (R (R Z6172 u16 16) u74 74) u80 80),Z1883,Z1883⟩,(R u113 Z2719 113),Z3829⟩,⟨⟨Z986,(R (R Z5347 u26 26) u90 90),Z986,Z986⟩,⟨Z2067,(R (R (R Z7183 u16 16) u74 74) u80 80),Z2067,Z2067⟩,(R u113 Z2937 113),Z4232⟩,⟨⟨Z1214,(R (R Z5589 u26 26) u90 90),Z1214,Z1214⟩,⟨(R u43 Z2243 43),(R (R Z7379 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3315 u96 96) u124 124),Z4601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4712 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,(R (R (R Z5612 u26 26) u90 90) u96 96),Z1383,Z1383⟩,⟨(R u45 Z2306 45),Z7449,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3388⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4930,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1749,(R Z5738 u93 93),Z1749,Z1749⟩,(R u113 Z2555 113),Z3677⟩,⟨⟨(R Z590 u16 16),(R Z5215 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1966 u6 6),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R Z2810 u23 23),Z3882⟩,⟨⟨Z1026,Z5414,Z1026,Z1026⟩,⟨Z2093,(R (R Z7310 u16 16) u80 80),Z2093,Z2093⟩,(R u107 Z3042 107),(R (R (R Z4428 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4786 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1420,(R (R Z5631 u26 26) u90 90),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7822 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3439⟩,⟨⟨Z341,(R Z4965 u86 86),Z341,Z341⟩,⟨(R u43 Z1802 43),(R Z5767 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2639,Z3735⟩,⟨⟨(R Z749 u16 16),(R Z5248 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2021,(R (R Z6772 u16 16) u80 80),Z2021,Z2021⟩,Z2850,Z4020⟩,⟨⟨(R Z1065 u23 23),(R (R Z5451 u86 86) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2178,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2178,Z2178⟩,(R u126 Z3185 126),(R (R Z4455 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z4829 u26 26) u90 90),Z159,Z159⟩,⟨(R Z1490 u30 30),(R (R Z5653 u93 93) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2499 49),Z3521⟩,⟨⟨(R u70 Z392 70),(R Z5004 u93 93),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1866,(R Z5840 u124 124),Z1866,Z1866⟩,(R Z2676 u124 124),Z3800⟩,⟨⟨(R Z908 u26 26),Z5294,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2055,(R (R Z7064 u16 16) u80 80),Z2055,Z2055⟩,Z2882,(R Z4112 u124 124)⟩,⟨⟨(R u87 Z1184 87),(R (R Z5485 u86 86) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2227 107),(R (R Z7356 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3238,(R Z4536 u93 93)⟩⟩,⟨⟨⟨Z188,(R Z4861 u96 96),Z188,Z188⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z5709 u93 93) u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,(R u49 Z2523 49),Z3619⟩,⟨⟨(R u43 Z525 43),Z5032,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1887,(R (R Z6244 u16 16) u80 80),Z1887,Z1887⟩,Z2737,Z3847⟩,⟨⟨Z997,(R Z5352 u93 93),Z997,Z997⟩,⟨Z2076,(R (R Z7293 u16 16) u80 80),Z2076,Z2076⟩,(R (R Z2968 u26 26) u62 62),Z4252⟩,⟨⟨Z1218,(R (R Z5594 u26 26) u90 90),Z1218,Z1218⟩,⟨(R u43 Z2247 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3323,Z4608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1237 87),(R (R (R Z5600 u26 26) u90 90) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2252 43),(R (R Z7390 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3328⟩,⟨⟨(R u1 Z206 1),Z4879,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5716 u93 93) u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2528 49),Z3637⟩,⟨⟨(R u107 Z547 107),Z5046,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u45 Z1904 45),(R (R Z6264 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2756 u62 62),Z3859⟩,⟨⟨Z1005,(R Z5372 u93 93),Z1005,Z1005⟩,⟨Z2082,(R (R Z7299 u16 16) u80 80),Z2082,Z2082⟩,(R u126 Z2989 126),(R (R Z4326 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4741 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1393,(R (R Z5618 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u45 Z2311 45),Z7608,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3399⟩,⟨⟨Z307,(R Z4942 u96 96),Z307,Z307⟩,⟨Z1771,(R Z5749 u93 93),Z1771,Z1771⟩,(R u49 Z2579 49),Z3684⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R (R Z5236 u26 26) u90 90) u93 93),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u70 Z1976 70),(R Z6669 u64 64),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u87 Z2822 87),Z3970⟩,⟨⟨Z1031,(R (R (R Z5435 u26 26) u86 86) u90 90),Z1031,Z1031⟩,⟨Z2098,(R (R Z7318 u16 16) u80 80),Z2098,Z2098⟩,Z3067,(R (R Z4433 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4801 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1431,(R (R Z5637 u26 26) u90 90),Z1431,Z1431⟩,⟨Z2435,(R Z7841 u64 64),Z2435,Z2435⟩,Z3467⟩,⟨⟨Z353,(R (R Z4983 u26 26) u90 90),Z353,Z353⟩,⟨Z1833,(R (R Z5776 u96 96) u124 124),Z1833,Z1833⟩,Z2647,Z3760⟩,⟨⟨(R Z776 u77 77),(R Z5261 u93 93),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z2043,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2043,Z2043⟩,(R Z2864 u64 64),Z4056⟩,⟨⟨Z1102,(R (R Z5459 u86 86) u93 93),Z1102,Z1102⟩,⟨(R u43 Z2212 43),(R (R Z7337 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 Z3195 126),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4834 u26 26) u90 90),Z164,Z164⟩,⟨Z1578,(R Z5662 u93 93),Z1578,Z1578⟩,(R u113 Z2509 113),Z3557⟩,⟨⟨(R u1 Z420 1),(R Z5011 u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1875,(R Z5857 u124 124),Z1875,Z1875⟩,(R u49 Z2688 49),Z3817⟩,⟨⟨Z936,(R (R Z5340 u26 26) u90 90),Z936,Z936⟩,⟨Z2060,(R (R (R Z7174 u16 16) u74 74) u80 80),Z2060,Z2060⟩,Z2887,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u87 Z1196 87),(R (R Z5496 u86 86) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2234 107),(R (R Z7371 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3261,(R Z4560 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1275 u26 26),(R (R (R Z5604 u26 26) u90 90) u93 93),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2273 107),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3352⟩,⟨⟨(R u65 Z233 65),(R Z4898 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5724 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2532 49),Z3652⟩,⟨⟨(R u107 Z556 107),(R Z5055 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1939,(R (R Z6278 u16 16) u80 80),Z1939,Z1939⟩,(R u126 Z2771 126),Z3863⟩,⟨⟨Z1017,Z5391,Z1017,Z1017⟩,⟨Z2086,(R (R Z7303 u16 16) u80 80),Z2086,Z2086⟩,(R u43 Z3007 43),(R (R Z4359 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4771 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1408,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1408,Z1408⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7677 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3418⟩,⟨⟨(R Z323 u23 23),(R Z4954 u86 86),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1779,(R Z5757 u96 96),Z1779,Z1779⟩,(R u113 Z2603 113),Z3707⟩,⟨⟨(R u45 Z634 45),(R (R Z5240 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1990 u110 110),(R (R (R Z6748 u16 16) u74 74) u80 80),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u87 Z2833 87),(R Z3989 u86 86)⟩,⟨⟨Z1035,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1035,Z1035⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7322 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3077 u64 64),(R (R Z4440 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4806 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R Z5642 u26 26) u90 90),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,(R (R Z2460 u16 16) u64 64),Z3495⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4987 u26 26) u90 90),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1850,(R (R Z5787 u96 96) u124 124),Z1850,Z1850⟩,Z2652,Z3764⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5269 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2048,(R (R (R Z7037 u16 16) u74 74) u80 80),Z2048,Z2048⟩,Z2872,Z4076⟩,⟨⟨(R u87 Z1177 87),(R Z5473 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2218 43),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u126 (R Z3205 u110 110) 126),(R Z4504 u124 124)⟩⟩,⟨⟨⟨Z179,Z4848,Z179,Z179⟩,⟨Z1585,Z5692,Z1585,Z1585⟩,(R u113 Z2514 113),Z3589⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5015 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1880,(R Z5870 u124 124),Z1880,Z1880⟩,(R u113 Z2712 113),Z3825⟩,⟨⟨(R Z962 u23 23),(R (R Z5344 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2064,(R (R (R Z7180 u16 16) u74 74) u80 80),Z2064,Z2064⟩,Z2893,(R Z4216 u96 96)⟩,⟨⟨Z1201,(R (R Z5507 u86 86) u124 124),Z1201,Z1201⟩,⟨(R u107 Z2240 107),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3293 126),(R Z4588 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (R Z5609 u26 26) u90 90) u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 Z2299 45),Z7415,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3382⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4926 u93 93),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1731,(R Z5733 u93 93),Z1731,Z1731⟩,(R u113 Z2552 113),Z3671⟩,⟨⟨Z579,(R Z5210 u86 86),Z579,Z579⟩,⟨Z1960,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1960,Z1960⟩,Z2789,Z3875⟩,⟨⟨Z1022,Z5407,Z1022,Z1022⟩,⟨Z2090,(R (R Z7307 u16 16) u80 80),Z2090,Z2090⟩,(R u43 Z3018 43),(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4777,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,(R (R Z5627 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7767 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3434⟩,⟨⟨Z335,(R Z4959 u86 86),Z335,Z335⟩,⟨Z1784,(R Z5763 u96 96),Z1784,Z1784⟩,Z2628,Z3719⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5244 u26 26) u90 90) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2017,(R (R Z6767 u16 16) u80 80),Z2017,Z2017⟩,Z2843,Z4004⟩,⟨⟨Z1050,(R Z5446 u86 86),Z1050,Z1050⟩,⟨Z2155,(R (R Z7328 u16 16) u80 80),Z2155,Z2155⟩,(R u126 (R u109 Z3134 109) 126),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R Z4826 u26 26) u90 90),Z146,Z146⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z5647 u26 26) u90 90) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,(R (R Z2485 u80 80) u110 110),Z3505⟩,⟨⟨(R u70 Z382 70),Z4997,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1859,Z5807,Z1859,Z1859⟩,Z2667,Z3793⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5274 u96 96) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2052,(R (R Z7057 u16 16) u80 80),Z2052,Z2052⟩,Z2877,Z4088⟩,⟨⟨(R u87 Z1181 87),(R Z5480 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3235 u64 64),(R Z4524 u93 93)⟩⟩,⟨⟨⟨Z185,(R (R Z4856 u93 93) u124 124),Z185,Z185⟩,⟨(R u87 Z1616 87),Z5701,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2519 113),Z3616⟩,⟨⟨Z512,Z5022,Z512,Z512⟩,⟨Z1884,(R (R Z6234 u16 16) u80 80),Z1884,Z1884⟩,(R u113 Z2720 113),Z3830⟩,⟨⟨Z989,(R (R Z5348 u26 26) u90 90),Z989,Z989⟩,⟨Z2068,(R (R (R Z7184 u16 16) u74 74) u80 80),Z2068,Z2068⟩,Z2946,Z4236⟩,⟨⟨Z1215,(R (R Z5591 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u43 Z2244 43),(R (R Z7381 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3317,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4720,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1384,(R (R (R Z5613 u26 26) u90 90) u96 96),Z1384,Z1384⟩,⟨(R u45 Z2307 45),Z7464,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3390⟩,⟨⟨Z300,Z4933,Z300,Z300⟩,⟨Z1754,(R (R Z5740 u93 93) u124 124),Z1754,Z1754⟩,(R u113 Z2556 113),Z3679⟩,⟨⟨Z599,(R Z5218 u86 86),Z599,Z599⟩,⟨(R Z1967 u6 6),(R Z6348 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R Z2811 u23 23),Z3883⟩,⟨⟨Z1027,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1027,Z1027⟩,⟨Z2094,(R (R Z7313 u16 16) u80 80),Z2094,Z2094⟩,(R u107 Z3044 107),(R (R (R Z4429 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4789 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1421,(R (R Z5632 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7826 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3460⟩,⟨⟨(R u87 Z342 87),(R (R Z4979 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1807,(R Z5770 u96 96),Z1807,Z1807⟩,Z2640,Z3739⟩,⟨⟨Z750,(R Z5255 u124 124),Z750,Z750⟩,⟨Z2022,(R (R Z6773 u16 16) u80 80),Z2022,Z2022⟩,Z2852,Z4032⟩,⟨⟨(R Z1068 u23 23),(R Z5453 u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2202 u110 110),(R (R Z7332 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 Z3186 126),(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z4830 u26 26) u90 90),Z160,Z160⟩,⟨Z1572,(R Z5655 u93 93),Z1572,Z1572⟩,(R u49 Z2505 49),Z3524⟩,⟨⟨(R u70 Z395 70),(R Z5005 u93 93),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1867,Z5843,Z1867,Z1867⟩,(R Z2678 u124 124),Z3806⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5309,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2056,(R (R Z7066 u16 16) u80 80),Z2056,Z2056⟩,Z2883,Z4120⟩,⟨⟨(R u87 Z1188 87),(R Z5487 u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2228 107),(R (R Z7357 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3246,(R Z4540 u93 93)⟩⟩,⟨⟨⟨Z189,(R Z4864 u96 96),Z189,Z189⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5710 u93 93) u96 96),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2524 49),Z3620⟩,⟨⟨(R u43 Z531 43),Z5035,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1888,(R (R Z6246 u16 16) u80 80),Z1888,Z1888⟩,Z2746,Z3848⟩,⟨⟨Z998,(R Z5353 u96 96),Z998,Z998⟩,⟨Z2077,(R (R Z7294 u16 16) u80 80),Z2077,Z2077⟩,(R Z2970 u26 26),Z4280⟩,⟨⟨Z1219,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1219,Z1219⟩,⟨(R u43 Z2248 43),(R (R Z7386 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3324,(R Z4612 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4636,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1246,(R (R (R Z5601 u26 26) u90 90) u93 93),Z1246,Z1246⟩,⟨(R u107 Z2269 107),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3337⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4883,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5718 u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3639⟩,⟨⟨(R u107 Z548 107),(R Z5048 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u109 Z1918 109),(R (R Z6266 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2757,Z3860⟩,⟨⟨Z1008,(R Z5373 u96 96),Z1008,Z1008⟩,⟨Z2083,(R (R Z7300 u16 16) u80 80),Z2083,Z2083⟩,(R (R Z2996 u90 90) u124 124),(R (R Z4328 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1394,(R (R Z5619 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z7648,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3412⟩,⟨⟨Z309,Z4944,Z309,Z309⟩,⟨Z1772,(R (R Z5751 u93 93) u124 124),Z1772,Z1772⟩,(R u49 Z2588 49),Z3686⟩,⟨⟨(R Z615 u74 74),(R (R (R Z5237 u26 26) u90 90) u96 96),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1981,Z6674,Z1981,Z1981⟩,(R u87 Z2823 87),Z3976⟩,⟨⟨Z1032,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1032,Z1032⟩,⟨Z2099,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2099,Z2099⟩,(R Z3073 u64 64),(R (R Z4435 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4802 u86 86) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1432,(R (R Z5638 u26 26) u90 90),Z1432,Z1432⟩,⟨(R Z2457 u16 16),(R Z7845 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩,⟨⟨Z359,(R (R Z4984 u26 26) u90 90),Z359,Z359⟩,⟨Z1837,(R Z5782 u96 96),Z1837,Z1837⟩,Z2648,Z3761⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5264 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2044,(R Z6828 u64 64),Z2044,Z2044⟩,(R Z2865 u64 64),Z4060⟩,⟨⟨Z1108,(R (R Z5460 u86 86) u93 93),Z1108,Z1108⟩,⟨(R u43 Z2213 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 (R u94 Z3197 94) 126),Z4480⟩⟩,⟨⟨⟨Z165,(R (R (R Z4835 u26 26) u90 90) u124 124),Z165,Z165⟩,⟨Z1579,(R Z5671 u96 96),Z1579,Z1579⟩,(R u113 Z2510 113),Z3561⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z5012 u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1876,Z5859,Z1876,Z1876⟩,(R u49 Z2694 49),Z3818⟩,⟨⟨(R Z957 u23 23),(R (R (R Z5341 u26 26) u90 90) u93 93),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2061,(R (R (R Z7175 u16 16) u74 74) u80 80),Z2061,Z2061⟩,Z2888,Z4206⟩,⟨⟨(R u87 Z1197 87),(R Z5502 u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2237 107),(R (R Z7372 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3262,(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1278 u26 26),(R (R (R (R Z5605 u26 26) u90 90) u93 93) u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2275 107),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3353⟩,⟨⟨(R u65 Z239 65),Z4900,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5728 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2549 113),Z3653⟩,⟨⟨(R u107 Z557 107),(R (R Z5195 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1943,(R (R Z6280 u16 16) u80 80),Z1943,Z1943⟩,(R u126 Z2774 126),Z3864⟩,⟨⟨Z1018,Z5392,Z1018,Z1018⟩,⟨Z2087,(R (R Z7304 u16 16) u80 80),Z2087,Z2087⟩,(R u43 Z3009 43),(R (R Z4360 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4772,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1410,(R (R Z5624 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u45 Z2330 45),Z7678,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3420⟩,⟨⟨Z331,(R (R Z4955 u86 86) u93 93),Z331,Z331⟩,⟨Z1780,(R (R Z5758 u96 96) u124 124),Z1780,Z1780⟩,(R u113 Z2605 113),Z3708⟩,⟨⟨(R u45 Z637 45),(R (R Z5241 u26 26) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1996,(R (R Z6764 u16 16) u80 80),Z1996,Z1996⟩,Z2834,(R Z3991 u86 86)⟩,⟨⟨Z1038,(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124),Z1038,Z1038⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7325 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3078 u64 64),(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4809 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R Z5643 u26 26) u90 90),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,(R Z2482 u110 110),Z3496⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1853,Z5801,Z1853,Z1853⟩,Z2653,Z3765⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5270 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2049,(R (R Z7053 u16 16) u80 80),Z2049,Z2049⟩,Z2873,(R Z4080 u93 93)⟩,⟨⟨(R u87 Z1178 87),(R Z5474 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2221 43),(R (R Z7348 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3211,Z4512⟩⟩,⟨⟨⟨Z181,(R (R Z4849 u93 93) u96 96),Z181,Z181⟩,⟨Z1588,Z5693,Z1588,Z1588⟩,(R u113 Z2516 113),Z3613⟩,⟨⟨(R Z483 u26 26),(R Z5017 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1881,(R (R Z5966 u16 16) u80 80),Z1881,Z1881⟩,(R u113 Z2713 113),Z3826⟩,⟨⟨(R u87 Z967 87),(R (R Z5345 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2065,(R (R (R Z7181 u16 16) u74 74) u80 80),Z2065,Z2065⟩,(R u49 Z2902 49),Z4220⟩,⟨⟨Z1212,(R (R (R Z5587 u26 26) u90 90) u93 93),Z1212,Z1212⟩,⟨(R u107 Z2241 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3298,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4700 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1360,(R (R (R Z5610 u26 26) u90 90) u96 96),Z1360,Z1360⟩,⟨(R u45 Z2300 45),Z7424,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3384⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R Z4927 u96 96),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1742,(R Z5734 u93 93),Z1742,Z1742⟩,(R u113 Z2553 113),Z3672⟩,⟨⟨(R Z587 u16 16),(R (R Z5211 u86 86) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1964,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1964,Z1964⟩,Z2795,Z3880⟩,⟨⟨Z1024,Z5408,Z1024,Z1024⟩,⟨Z2091,(R (R Z7308 u16 16) u80 80),Z2091,Z2091⟩,(R u107 Z3037 107),(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,Z4780,Z88,Z88⟩,⟨Z1418,(R (R Z5628 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7807 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3436⟩,⟨⟨(R u87 Z336 87),(R Z4962 u86 86),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u43 Z1789 43),(R Z5764 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2633,Z3722⟩,⟨⟨(R Z747 u16 16),(R (R Z5246 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2018,(R (R Z6769 u16 16) u80 80),Z2018,Z2018⟩,Z2846,(R Z4008 u93 93)⟩,⟨⟨Z1051,(R Z5447 u86 86),Z1051,Z1051⟩,⟨Z2175,(R (R Z7329 u16 16) u80 80),Z2175,Z2175⟩,(R u126 (R u109 Z3137 109) 126),(R (R Z4453 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4827 u26 26) u90 90) u93 93),Z156,Z156⟩,⟨Z1477,(R (R Z5649 u26 26) u90 90),Z1477,Z1477⟩,(R u49 Z2490 49),Z3506⟩,⟨⟨Z386,(R (R Z5002 u93 93) u96 96),Z386,Z386⟩,⟨Z1862,(R Z5815 u124 124),Z1862,Z1862⟩,Z2673,Z3794⟩,⟨⟨Z883,(R Z5276 u96 96),Z883,Z883⟩,⟨Z2053,(R (R Z7060 u16 16) u80 80),Z2053,Z2053⟩,Z2878,Z4092⟩,⟨⟨(R u87 Z1182 87),(R Z5481 u86 86),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2225 43),(R (R Z7354 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3236 u64 64),(R Z4532 u93 93)⟩⟩,⟨⟨⟨Z186,(R Z4859 u96 96),Z186,Z186⟩,⟨Z1617,(R Z5706 u124 124),Z1617,Z1617⟩,(R u113 Z2521 113),Z3617⟩,⟨⟨(R u43 Z519 43),Z5023,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1885,(R (R Z6236 u16 16) u80 80),Z1885,Z1885⟩,(R u113 Z2726 113),Z3831⟩,⟨⟨Z992,(R (R (R Z5349 u26 26) u90 90) u124 124),Z992,Z992⟩,⟨Z2069,(R (R (R Z7185 u16 16) u74 74) u80 80),Z2069,Z2069⟩,Z2949,Z4240⟩,⟨⟨Z1216,(R (R Z5592 u26 26) u90 90),Z1216,Z1216⟩,⟨(R u43 Z2245 43),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3318,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4728 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1385,(R (R (R (R Z5614 u26 26) u90 90) u96 96) u124 124),Z1385,Z1385⟩,⟨(R u45 Z2308 45),Z7568,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3392⟩,⟨⟨Z302,(R Z4934 u124 124),Z302,Z302⟩,⟨Z1755,(R Z5742 u93 93),Z1755,Z1755⟩,(R u113 Z2557 113),Z3680⟩,⟨⟨Z611,(R (R Z5219 u86 86) u124 124),Z611,Z611⟩,⟨(R Z1969 u6 6),(R Z6448 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2815,Z3884⟩,⟨⟨Z1028,(R (R (R (R Z5432 u26 26) u86 86) u90 90) u93 93),Z1028,Z1028⟩,⟨Z2095,(R (R Z7314 u16 16) u80 80),Z2095,Z2095⟩,(R u107 Z3045 107),(R (R (R Z4430 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1422,(R (R Z5633 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7833,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3463⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4980 u26 26) u90 90) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u107 Z1815 107),(R (R Z5771 u96 96) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2642,Z3756⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5257,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z2025,(R (R Z6774 u16 16) u80 80),Z2025,Z2025⟩,Z2853,Z4036⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R Z5455 u86 86) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z7333 u16 16) u80 80),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u126 (R u94 Z3188 94) 126),(R (R (R Z4458 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z4831 u26 26) u90 90),Z161,Z161⟩,⟨Z1573,(R Z5657 u93 93),Z1573,Z1573⟩,(R u113 Z2506 113),Z3525⟩,⟨⟨(R Z404 u80 80),(R Z5006 u93 93),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1869,Z5846,Z1869,Z1869⟩,(R Z2679 u124 124),Z3810⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z5311 u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2057,Z7113,Z2057,Z2057⟩,Z2884,Z4192⟩,⟨⟨(R u87 Z1193 87),(R Z5490 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2229 107),(R (R Z7358 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3250,(R (R Z4544 u93 93) u124 124)⟩⟩,⟨⟨⟨Z190,(R (R Z4865 u96 96) u124 124),Z190,Z190⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5712 u93 93) u96 96),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2525 49),Z3632⟩,⟨⟨Z533,Z5038,Z533,Z533⟩,⟨Z1889,(R (R Z6248 u16 16) u80 80),Z1889,Z1889⟩,Z2750,Z3849⟩,⟨⟨Z999,Z5358,Z999,Z999⟩,⟨Z2078,(R (R Z7295 u16 16) u80 80),Z2078,Z2078⟩,(R (R Z2971 u26 26) u62 62),Z4296⟩,⟨⟨Z1221,(R (R Z5597 u26 26) u90 90),Z1221,Z1221⟩,⟨(R u43 Z2249 43),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3325,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4640 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R (R Z5602 u26 26) u90 90) u93 93),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2270 107),(R (R Z7392 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3339⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4890,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1678,(R Z5720 u93 93),Z1678,Z1678⟩,(R u49 Z2530 49),Z3641⟩,⟨⟨(R u107 Z551 107),Z5050,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1930 109),(R (R Z6270 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2758 u62 62),Z3861⟩,⟨⟨Z1009,(R Z5375 u96 96),Z1009,Z1009⟩,⟨Z2084,(R (R Z7301 u16 16) u80 80),Z2084,Z2084⟩,Z2999,(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4744,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1395,(R (R Z5620 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u109 Z2322 109),(R Z7651 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3413⟩,⟨⟨Z315,Z4948,Z315,Z315⟩,⟨Z1774,(R Z5753 u96 96),Z1774,Z1774⟩,(R u49 Z2591 49),Z3688⟩,⟨⟨(R Z616 u80 80),(R (R Z5238 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u70 Z1982 70),Z6690,(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u87 Z2828 87),Z3984⟩,⟨⟨Z1033,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1033,Z1033⟩,⟨Z2100,(R (R Z7320 u16 16) u80 80),Z2100,Z2100⟩,(R Z3074 u64 64),(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4804 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1433,(R (R Z5639 u26 26) u90 90),Z1433,Z1433⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7847 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z360,(R (R Z4985 u26 26) u90 90),Z360,Z360⟩,⟨Z1847,(R (R Z5783 u96 96) u124 124),Z1847,Z1847⟩,Z2650,Z3762⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5267 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2046,Z6863,Z2046,Z2046⟩,(R Z2866 u64 64),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u87 Z1175 87),(R (R (R Z5461 u86 86) u93 93) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2214 43),(R (R Z7339 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 (R u94 Z3199 94) 126),Z4494⟩⟩,⟨⟨⟨Z176,(R (R Z4837 u26 26) u90 90),Z176,Z176⟩,⟨Z1582,Z5675,Z1582,Z1582⟩,(R u113 Z2511 113),Z3572⟩,⟨⟨Z463,(R Z5013 u96 96),Z463,Z463⟩,⟨Z1877,(R Z5861 u124 124),Z1877,Z1877⟩,Z2705,Z3820⟩,⟨⟨(R Z958 u23 23),(R (R (R Z5342 u26 26) u90 90) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2062,(R (R (R Z7176 u16 16) u74 74) u80 80),Z2062,Z2062⟩,Z2889,Z4208⟩,⟨⟨(R u87 Z1199 87),(R (R Z5503 u86 86) u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2238 107),(R (R Z7373 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3263,(R Z4572 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4684 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1279 u26 26),(R (R (R Z5607 u26 26) u90 90) u93 93),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2277 107),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3357⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4922 u86 86),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5731 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2550 113),Z3654⟩,⟨⟨(R u107 Z558 107),(R Z5197 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1949,(R (R Z6286 u16 16) u80 80),Z1949,Z1949⟩,(R Z2783 u86 86),Z3866⟩,⟨⟨Z1020,Z5396,Z1020,Z1020⟩,⟨Z2088,(R (R Z7305 u16 16) u80 80),Z2088,Z2088⟩,(R u43 Z3011 43),(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4774 u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1411,(R (R Z5625 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z7722 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩,⟨⟨(R u87 Z332 87),(R Z4957 u86 86),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1781,(R Z5761 u96 96),Z1781,Z1781⟩,(R u113 Z2616 113),Z3712⟩,⟨⟨(R u45 Z638 45),(R (R Z5242 u26 26) u90 90),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z2006,(R (R Z6765 u16 16) u80 80),Z2006,Z2006⟩,Z2840,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1040,(R (R (R Z5442 u26 26) u86 86) u90 90),Z1040,Z1040⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7326 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3105,(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4810 u86 86) u124 124),Z139,Z139⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5644 u26 26) u90 90) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R (R Z2483 u80 80) u110 110),Z3498⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4990 u26 26) u90 90),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1856,Z5802,Z1856,Z1856⟩,Z2654,Z3767⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5271 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2050,(R (R Z7054 u16 16) u80 80),Z2050,Z2050⟩,Z2875,(R Z4082 u96 96)⟩,⟨⟨(R u87 Z1179 87),(R Z5477 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2222 43),(R (R Z7349 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3232 u64 64),(R (R Z4516 u93 93) u96 96)⟩⟩,⟨⟨⟨Z182,(R Z4853 u93 93),Z182,Z182⟩,⟨Z1591,Z5698,Z1591,Z1591⟩,(R u113 Z2517 113),Z3614⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5018 u96 96) u124 124),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1882,(R (R (R Z6170 u16 16) u74 74) u80 80),Z1882,Z1882⟩,(R u113 Z2718 113),Z3828⟩,⟨⟨(R u87 Z979 87),(R (R Z5346 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2066,(R (R (R Z7182 u16 16) u74 74) u80 80),Z2066,Z2066⟩,(R u113 Z2928 113),Z4224⟩,⟨⟨Z1213,(R (R (R Z5588 u26 26) u90 90) u96 96),Z1213,Z1213⟩,⟨Z2242,(R (R Z7378 u16 16) u80 80),Z2242,Z2242⟩,(R u126 Z3304 126),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1362,(R (R (R Z5611 u26 26) u90 90) u96 96),Z1362,Z1362⟩,⟨(R u45 Z2301 45),Z7426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3385⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4928,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1744,(R Z5737 u93 93),Z1744,Z1744⟩,(R u113 Z2554 113),Z3675⟩,⟨⟨(R Z588 u16 16),(R Z5213 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1965 u6 6),(R (R (R Z6291 u16 16) u64 64) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R Z2809 u23 23),Z3881⟩,⟨⟨Z1025,Z5411,Z1025,Z1025⟩,⟨Z2092,(R (R Z7309 u16 16) u80 80),Z2092,Z2092⟩,(R u107 Z3041 107),(R (R (R Z4426 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4781 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1419,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7819,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3437⟩,⟨⟨(R u87 Z340 87),(R (R Z4963 u86 86) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u43 Z1801 43),(R (R Z5765 u96 96) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2636,Z3724⟩,⟨⟨(R Z748 u16 16),(R Z5247 u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2020,(R (R Z6771 u16 16) u80 80),Z2020,Z2020⟩,Z2847,Z4016⟩,⟨⟨(R Z1064 u23 23),(R Z5449 u86 86),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2176,(R (R Z7330 u16 16) u80 80),Z2176,Z2176⟩,(R u126 (R u109 Z3139 109) 126),(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4828 u26 26) u90 90) u96 96),Z158,Z158⟩,⟨(R Z1489 u30 30),(R (R (R Z5651 u26 26) u90 90) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2496 49),Z3517⟩,⟨⟨(R u70 Z391 70),(R Z5003 u93 93),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1863,Z5834,Z1863,Z1863⟩,(R Z2675 u124 124),Z3799⟩,⟨⟨(R Z907 u26 26),Z5284,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2054,(R (R Z7063 u16 16) u80 80),Z2054,Z2054⟩,Z2879,Z4108⟩,⟨⟨(R u87 Z1183 87),(R Z5484 u86 86),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2226 107),(R (R Z7355 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3237,(R Z4534 u93 93)⟩⟩,⟨⟨⟨Z187,(R Z4860 u96 96),Z187,Z187⟩,⟨(R u87 Z1618 87),(R (R Z5708 u93 93) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2522,Z3618⟩,⟨⟨(R u43 Z522 43),Z5028,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1886,(R (R Z6242 u16 16) u80 80),Z1886,Z1886⟩,Z2734,Z3843⟩,⟨⟨Z993,(R (R Z5351 u26 26) u90 90),Z993,Z993⟩,⟨Z2072,(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),Z2072,Z2072⟩,Z2960,(R Z4244 u124 124)⟩,⟨⟨Z1217,(R (R Z5593 u26 26) u90 90),Z1217,Z1217⟩,⟨(R u43 Z2246 43),(R (R Z7383 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3319,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4736 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1388,(R (R (R Z5616 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨(R u45 Z2309 45),Z7570,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3395⟩,⟨⟨Z304,Z4936,Z304,Z304⟩,⟨Z1756,(R Z5743 u93 93),Z1756,Z1756⟩,(R u113 Z2558 113),Z3682⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z5221 u86 86),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1972,Z6478,Z1972,Z1972⟩,Z2818,Z3885⟩,⟨⟨Z1029,(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96),Z1029,Z1029⟩,⟨Z2096,(R (R Z7316 u16 16) u80 80),Z2096,Z2096⟩,(R Z3047 u124 124),(R (R (R Z4431 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4795,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1423,(R (R Z5634 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7834,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3464⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4981 u26 26) u90 90) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u107 Z1819 107),(R Z5773 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2645,Z3758⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5258 u93 93) u96 96),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z2026,(R (R Z6775 u16 16) u80 80),Z2026,Z2026⟩,Z2859,(R Z4040 u124 124)⟩,⟨⟨Z1096,(R (R Z5456 u86 86) u93 93),Z1096,Z1096⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z7335 u16 16) u80 80),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u126 (R u94 Z3191 94) 126),(R (R (R Z4460 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z4832 u26 26) u90 90),Z162,Z162⟩,⟨Z1575,(R Z5658 u93 93),Z1575,Z1575⟩,(R u113 Z2507 113),Z3553⟩,⟨⟨Z406,(R Z5007 u93 93),Z406,Z406⟩,⟨Z1870,(R Z5847 u124 124),Z1870,Z1870⟩,(R Z2680 u124 124),Z3811⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5314 u26 26) u86 86) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2058,(R Z7136 u64 64),Z2058,Z2058⟩,Z2885,(R Z4196 u86 86)⟩,⟨⟨(R u87 Z1194 87),(R (R Z5491 u86 86) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),(R (R Z7359 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3258,(R Z4550 u93 93)⟩⟩,⟨⟨⟨Z192,Z4870,Z192,Z192⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5713 u93 93) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2526 49),Z3633⟩,⟨⟨(R u107 Z542 107),Z5041,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1890,(R (R Z6254 u16 16) u80 80),Z1890,Z1890⟩,Z2753,Z3854⟩,⟨⟨Z1003,(R Z5365 u93 93),Z1003,Z1003⟩,⟨Z2080,(R (R Z7296 u16 16) u80 80),Z2080,Z2080⟩,(R (R Z2972 u26 26) u62 62),(R Z4304 u124 124)⟩,⟨⟨(R u87 Z1233 87),(R (R (R (R Z5598 u26 26) u90 90) u93 93) u96 96),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2250 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3326,Z4626⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21447 ok21447)
