import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 1062963868517138444) (lf 57349)) (node (lf 56628540203047) (lf 10939760686) (lf 1044939578966605872) (lf 56628540203047)) (node (lf 140200551833759) (lf 9372026936926361485336) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909264) (lf 1144014369366933558) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 84122371432583) (lf 3178801) (lf 8707908115977032499214) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 1144030866671910996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1008893186003435550) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 123153624793184) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 26939175854089) (lf 3162467) (lf 129754989428796) (lf 26939175854089)) (node (lf 35737416622097) (lf 9664659472) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412305) (lf 9371873825534146887724) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144046262788374758) (lf 747672307484426248) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 101715094462613) (lf 1080971122617221136) (lf 1153035864822644772) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 927825091356901400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 12214829110) (lf 1827015) (lf 1827015)) (node (lf 16443654356) (lf 846754799297871884) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 1597579) (lf 3514795) (lf 101164599672846) (lf 1597579)) (node (lf 57727112241189) (lf 14228676692) (lf 1098982775032021048) (lf 57727112241189)) (node (lf 141300197744829) (lf 837756396002197534) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892547) (lf 1008908579166224442) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3244349) (lf 127554355527716) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 6715299469142098378768) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668971721) (lf 109962437656616) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461640) (lf 122608163454988) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 936845489248256136) (lf 3342703) (lf 134154378182736) (lf 936845489248256136)) (node (lf 132503030833321) (lf 7600923328666862616592) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 17046683694) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992464) (lf 97865662087176) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269907) (lf 89620399226904) (lf 1153022670817132582) (lf 1269907)) (node (lf 864792845495894168) (lf 10201563160) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 12885884992) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280365750) (lf 15838576652) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 8781388847497343172622) (lf 13221568645)) (node (lf 57728185999369) (lf 17046986878) (lf 8560172059089269456956) (lf 57728185999369)) (node (lf 581699) (lf 10604183582) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 954868682172563520) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652990688889487364) (lf 3211591) (lf 103365502009386) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 7084261372214724771856) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 7822320299542938452008) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 16376291444) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243039678052057092) (lf 3449251) (lf 8781397866791225835556) (lf 1243039678052057092)) (node (lf 63225878437907) (lf 79173159682064) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728707) (lf 1144019866924613678) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 1153011673687425032) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1288081172555055126) (lf 89620801880094) (lf 1153022671085568042) (lf 1288081172555055126)) (node (lf 138001394393259) (lf 837753101896597528) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007691) (lf 123159530176596) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 1044926379994693644) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 6936804512115580141582) (lf 11208351879)) (node (lf 101716705222793) (lf 954870336271843392) (lf 140753461821550) (lf 101716705222793)) (node (lf 15369543813) (lf 9371810767442782191646) (lf 15369543813) (lf 15369543813)) (node (lf 7047274535) (lf 9371900865823608832078) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3490133) (lf 17181311024) (lf 113809185431691)) (node (lf 61026184060943) (lf 9664053264) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 123156845821996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 1071972721737187378) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 3441023) (lf 9002803831672416895012) (lf 10671546515)) (node (lf 11437512781245968597014) (lf 92369177608216) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 974937) (lf 123153624596526) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 11543273516) (lf 1153051258388316202) (lf 1351717)) (node (lf 1423205656265465914) (lf 8265069170114444247064) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389369941) (lf 8264979114614571089974) (lf 8389369941) (lf 8389369941)) (node (lf 1720444884563640414) (lf 140749299908620) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564758318907584) (lf 1071984262045827084) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 13087719478) (lf 9002893910262034235440) (lf 100616656707719)) (node (lf 1144019871287689374) (lf 92369580261406) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1153045214564909264) (lf 7822284280641524072506) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110511187370119) (lf 3227955) (lf 1153055654555844622) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 1144037463741677664) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874249) (lf 1080950780309930014) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 1144046255204171888) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3309923) (lf 13960200272) (lf 44531361882121)) (node (lf 62125695672361) (lf 7379517363785671557136) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 9372026947921477763116) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144045712696983758) (lf 78074452492296) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 119309428007061) (lf 1144003925214478352) (lf 1153049058962374692) (lf 119309428007061)) (node (lf 66524816023607) (lf 83570937151512) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 113262180548666) (lf 1630359) (lf 1630359)) (node (lf 8121147507) (lf 1071934784021839884) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1089541) (lf 3227913) (lf 127552879132686) (lf 1089541)) (node (lf 31338833174537) (lf 15033983072) (lf 8560226100085774745656) (lf 31338833174537)) (node (lf 106115557171377) (lf 1008893184392413214) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 102262903865402) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 93469628776486) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 7600743184681767469072) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 11275272232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110232232) (lf 134154579509260) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1204243) (lf 3457393) (lf 134155988795496) (lf 1204243)) (node (lf 106114751733905) (lf 7822320286348798918672) (lf 106114751733905) (lf 106114751733905)) (node (lf 16175079633) (lf 954863182198259758) (lf 16175079633) (lf 16175079633)) (node (lf 13577312604388730732592) (lf 107761266884616) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579275) (lf 107212987285534) (lf 8781695105466144456742) (lf 10671579275)) (node (lf 864792845495894168) (lf 7600878297068635340824) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368537) (lf 116561655005256) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164312) (lf 765702099425329164) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1105927) (lf 3375385) (lf 8560036925811680657422) (lf 1105927)) (node (lf 128104447402149) (lf 1008913531129298998) (lf 8707800054874742849596) (lf 128104447402149)) (node (lf 1613893) (lf 8264961087021922041886) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1144019866925105216) (lf 16443580645) (lf 16443580645))) (node (node (lf 1206988890263601156) (lf 3490121) (lf 127554758180906) (lf 1206988890263601156)) (node (lf 130304812916909) (lf 9371657637358869921808) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906463941) (lf 1008898683561574440) (lf 15906463941) (lf 15906463941)) (node (lf 1941613) (lf 1004406082002976804) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 3187075) (lf 6936741473815424745508) (lf 14295441557)) (node (lf 133602945163411) (lf 86871619387416) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 109959484866606) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 8781397851398063046664) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 999903581552459926) (lf 11275624488) (lf 8781496949281563050026) (lf 999903581552459926)) (node (lf 9224227824150620029098) (lf 7822284261949826400280) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827019) (lf 139652204838996) (lf 1827019) (lf 1827019)) (node (lf 68727732084845) (lf 104465013489676) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 7231970431693979353102) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 1144021520621748288) (lf 1153049061915164752) (lf 6789194545579406164104)) (node (lf 6912860231) (lf 900806794946347038) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 113258020143182) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 3473751) (lf 103366441533496) (lf 113810124955787)) (node (lf 61026049777679) (lf 1080943082922688528) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 139649520484396) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856929839) (lf 1044951124644003900) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282159239) (lf 878285499884830736) (lf 8560118002699601379364) (lf 12282159239)) (node (lf 135802505339063) (lf 9371702677753190219800) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 1144046255204073518) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 7674692286165279014920) (lf 2007157) (lf 2007157))) (node (node (lf 10773348921001831055364) (lf 1008913530458210348) (lf 7674674293757002055728) (lf 10773348921001831055364)) (node (lf 12685107373) (lf 9371873814539030609944) (lf 12685107373) (lf 12685107373)) (node (lf 778271) (lf 7600923349557583544374) (lf 778271) (lf 778271)) (node (lf 141304358985919) (lf 1098979471933243404) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 140753461166092) (lf 1335429)) (node (lf 1035927981128999074) (lf 13087801408) (lf 9003074054247129382960) (lf 1035927981128999074)) (node (lf 1441187618913452080) (lf 8855193846986918133790) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 106994141370981130044981282) (lf 900822188109135930) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3424567) (lf 129752305074196) (lf 110510650499205)) (node (lf 26941055131685) (lf 1144046259834699888) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 94569274638376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 1004406080123928584) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 16376119412) (lf 10035389090457605750796)) (node (lf 35737416572945) (lf 819734305340571664) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448521) (lf 12885426222) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946225) (lf 6789041405042750504968) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972878684850667656) (lf 13087473688) (lf 6936741474914936373286) (lf 972878684850667656)) (node (lf 35737953443865) (lf 102264782405656) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 12483231802) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 11408850956) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 17181032462) (lf 4630585349)) (node (lf 26940786647049) (lf 1335416) (lf 1153049060304551992) (lf 26940786647049)) (node (lf 869299194305118384) (lf 100066161770526) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 900825486644019264) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3522881) (lf 114360350015526) (lf 2885804043)) (node (lf 33538124849165) (lf 684626316250775568) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 7084387486198430908456) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 14161362986) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3391859) (lf 17181802604) (lf 10134659219)) (node (lf 864788446778294416) (lf 927820696129224720) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085524113) (lf 1144014369366392878) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107185) (lf 130851011411976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12684845205) (lf 13087522846) (lf 6936768498711723900970) (lf 12684845205)) (node (lf 33539064487963) (lf 9371765728147973521432) (lf 33539064487963) (lf 33539064487963)) (node (lf 1008925627771322520) (lf 13422788680) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13872496542763149099064) (lf 104464610787340) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2617368583) (lf 3490073) (lf 7674611224670521081870) (lf 2617368583)) (node (lf 101716168335497) (lf 878307492936286266) (lf 1153049060572987452) (lf 101716168335497)) (node (lf 11953940565910645915652) (lf 8264979101420431556638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 1008916276016054344) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3457359) (lf 101166881374256) (lf 25840603766799)) (node (lf 1062952877965025450) (lf 7379454313390888255504) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15839396042) (lf 1144006672785571880) (lf 15839396042) (lf 15839396042)) (node (lf 68726792429613) (lf 1071972720797663268) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080579607) (lf 3416479) (lf 8707628904894762926116) (lf 2080579607)) (node (lf 1089973376418857106) (lf 7379409281792660979736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704738771141) (lf 113257751363630) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107209818288) (lf 6789194527430081380360) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 303139) (lf 900827139132686376) (lf 140750240432170) (lf 303139)) (node (lf 9224227823600260169882) (lf 7600959361861928157208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 139653010145376) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 1071950177184858124) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 8781496933888400261134) (lf 22541666230281)) (node (lf 8560118009301034123400) (lf 109964249989192) (lf 9003074085033454960744) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 8265069173412979130398) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1008922872817385556) (lf 16040911047) (lf 16040911047))) (node (node (lf 927820697673220230) (lf 3318163) (lf 129754720993336) (lf 927820697673220230)) (node (lf 1450033) (lf 100065222246416) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 9371765739143089799212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 140750642372676) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 107212047761424) (lf 8560136017098110894116) (lf 31337759285257)) (node (lf 135802505322675) (lf 8855211858086892765208) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 102266795671606) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 1153035862943596552) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 774711505958748292) (lf 1597486) (lf 9002839867066505691184) (lf 774711505958748292)) (node (lf 106115691405471) (lf 954846692208443416) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 9371873831031705026614) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 936852081955274764) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 91268994875406) (lf 1335431)) (node (lf 1384489) (lf 13826023502) (lf 8560136028093227171896) (lf 1384489)) (node (lf 175926222979120) (lf 94568603549726) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876163) (lf 927843786141843514) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 3391803) (lf 101166076067876) (lf 92919001391241)) (node (lf 33538124898341) (lf 5829855753602429288464) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 92367298609192) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 122606955347980) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114910844559503) (lf 3244397) (lf 17181474884) (lf 114910844559503)) (node (lf 91880723694654925561987088) (lf 8264979093723850162192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573321) (lf 15033172014) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 90169080578056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080595979) (lf 954870333587488792) (lf 855785095410679846) (lf 2080595979)) (node (lf 106115288719529) (lf 116558433779736) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 113262583201856) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 1556492) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 6936714440123032567822) (lf 4630683653)) (node (lf 57727112224777) (lf 1335420) (lf 882809993186279484) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 113260301500446) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 8855365002464456196160) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3227973) (lf 17181229094) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 6346391609265000529936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7181262859) (lf 7822284270745919422504) (lf 7181262859) (lf 7181262859)) (node (lf 15906726091) (lf 1556563) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 6272640672762163413028) (lf 7748434236364146507923)) (node (lf 1080969475564830864) (lf 1008885489690476560) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 696403) (lf 927847081589604398) (lf 696403) (lf 696403)) (node (lf 141303419363505) (lf 6493992579054663139336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12617728148) (lf 954870333990141982) (lf 6936804527508742930474) (lf 12617728148)) (node (lf 105016045559979) (lf 7822257240352062128152) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 131955220676686) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 1071946878649925644) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 6567833601843698991118) (lf 10134560903)) (node (lf 128104984289445) (lf 1080971125435793466) (lf 140753059168360) (lf 128104984289445)) (node (lf 125908377215173) (lf 7600923336363444011038) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1144024264971583560) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3375445) (lf 127555160834096) (lf 43433863667727)) (node (lf 26941189349391) (lf 774698303832293392) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 102266124582956) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726061) (lf 1098994318964588586) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893331) (lf 3539325) (lf 6936768495413189017636) (lf 10268893331)) (node (lf 11437233557518980268054) (lf 8855148807692109463576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 972894631594852500) (lf 116556286296110) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852679219) (lf 9002803816279254106120) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 1144021519011135528) (lf 8781695107665167712298) (lf 1351843)) (node (lf 68723570860077) (lf 900803496411463704) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056347) (lf 1015928) (lf 2056347) (lf 2056347)) (node (lf 2089087) (lf 104465416192012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 8707800029585975410702) (lf 79791760605864921497911300)) (node (lf 25841543503883) (lf 1008922877850550356) (lf 1153055660998295662) (lf 25841543503883)) (node (lf 8486430125394151096454) (lf 8265096195010743402526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 116556555026516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 3473761) (lf 12752224316) (lf 1187857)) (node (lf 62125695688749) (lf 113259361976336) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 8855337969871575646252) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 1099008065611399276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84628054252196339615170568) (lf 878301992559493136) (lf 1062953976670814244) (lf 84628054252196339615170568)) (node (lf 9076653869361651925158) (lf 819738698689396760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 116560447045686) (lf 1777815) (lf 1777815)) (node (lf 13724918087124272316500) (lf 1153055654153191432) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1026915284114751620) (lf 113262784528430) (lf 8560136023695180660784) (lf 1026915284114751620)) (node (lf 140200686117023) (lf 1008889887736987672) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 1008906380411404342) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 140750105313292) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 141304291786976) (lf 1071971067906097164) (lf 90117)) (node (lf 88859811120685952419553314) (lf 13087244334) (lf 1062953977476120624) (lf 88859811120685952419553314)) (node (lf 864796144299327646) (lf 83571206193176) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709958062288) (lf 1144014369366966326) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 92918464454791) (lf 3211569) (lf 8781695092272004923406) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 1080987068958376032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 1008893186271871006) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 1144037459111116896) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 44531361898505) (lf 3195235) (lf 134153036005436) (lf 44531361898505)) (node (lf 62126769446959) (lf 9664692240) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434513) (lf 954857687056285740) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080995317913796814) (lf 792708304429219848) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715094462601) (lf 107212048367632) (lf 8707908128071660404772) (lf 101715094462601)) (node (lf 1515577) (lf 954846689523777560) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 139650191573046) (lf 2023647) (lf 2023647)) (node (lf 134706416615636) (lf 936826793187459084) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1335443) (lf 3547567) (lf 103363622961166) (lf 1335443)) (node (lf 31339370061863) (lf 15033172003) (lf 140750240546872) (lf 31339370061863)) (node (lf 106115691389105) (lf 864777994169073694) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 1008908579434659898) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3277117) (lf 129753378816036) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 6862873421732043227152) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013001) (lf 116559507521576) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461608) (lf 14161526796) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114361021636750) (lf 3375473) (lf 17181573200) (lf 114361021636750)) (node (lf 106114751766673) (lf 864770301345923088) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 837769590141796398) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992432) (lf 101164197019656) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269899) (lf 107212585271320) (lf 7231970444888118886438) (lf 1269899)) (node (lf 105565532897448) (lf 139648178307096) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901657) (lf 12885917760) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 15972810764) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074183301) (lf 3424531) (lf 6272640660667535507470) (lf 11074183301)) (node (lf 97318121824421) (lf 17047249022) (lf 8781532987974186729532) (lf 97318121824421)) (node (lf 1614019) (lf 10604216350) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 9371900858127027437632) (lf 7852564517) (lf 7852564517))) (node (node (lf 1206973497100812292) (lf 3342663) (lf 12752076842) (lf 1206973497100812292)) (node (lf 130304812884139) (lf 7379409277394614468624) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893197963) (lf 900812292772921384) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 2097375) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876947) (lf 3473785) (lf 1153012775078117412) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 1143993478646005776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 954873077803057198) (lf 1990867) (lf 1990867)) (node (lf 141303419347121) (lf 6494001586253917896712) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1288081172555055118) (lf 107212987924510) (lf 7674692304856976687146) (lf 1288081172555055118)) (node (lf 105015911211163) (lf 9371783742546483036184) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 131955623329876) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 792726996127137804) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 855785093800067086) (lf 13355835527)) (node (lf 128105521225897) (lf 1008913531800387648) (lf 140753864474740) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 7822320294045380313118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1008919574550937678) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3539285) (lf 12752142386) (lf 87420906365063)) (node (lf 25841409253391) (lf 819734300642885648) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 131952938975276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152620) (lf 1098994319904112696) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282159251) (lf 3473791) (lf 1153018272636338212) (lf 12282159251)) (node (lf 105015777091763) (lf 7379454317788934766616) (lf 105015777091763) (lf 105015777091763)) (node (lf 729111) (lf 1144037459110920238) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 1153022668803866632) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773096719422698307588) (lf 13087637548) (lf 1153052357899960362) (lf 10773096719422698307588)) (node (lf 1423205656064114732) (lf 8855364980474223640600) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 794719) (lf 837769594302578742) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 104465953128460) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1106053) (lf 1157564758318907584) (lf 1099005860212703244) (lf 1106053)) (node (lf 127005875314855) (lf 12483584058) (lf 1153035865627951152) (lf 127005875314855)) (node (lf 1144019321196298398) (lf 7084306415907579953182) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 843877) (lf 8855301948771138011194) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3277107) (lf 93468420816916) (lf 110512261111943)) (node (lf 8633913990596238000266) (lf 131954482544752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877828) (lf 86869741076510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 139646433460344) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44533509398541) (lf 3342691) (lf 15570813032) (lf 44533509398541)) (node (lf 35737416605713) (lf 7600878292670588829712) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192721) (lf 1144008871808794668) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 6051171642093026263048) (lf 1974385) (lf 1974385))) (node (node (lf 828746454143238280) (lf 1144021517400522768) (lf 1153051257985663012) (lf 828746454143238280)) (node (lf 31339772715033) (lf 83571205586968) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 116560715481146) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 9932275724) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 872488965) (lf 3293449) (lf 129751902421006) (lf 872488965)) (node (lf 57728185999399) (lf 16107462768) (lf 9002947957855609290808) (lf 57728185999399)) (node (lf 141300197728441) (lf 86869472034846) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1144016568390189114) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 96768163708966) (lf 7379454317793767399556)) (node (lf 33538393350157) (lf 7822104113566684741648) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 11275305000) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992018976014504) (lf 17181597708) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812111379) (lf 3482023) (lf 17181769832) (lf 1812111379)) (node (lf 132504104607913) (lf 8855337954478412857360) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101206673) (lf 1008906378532012078) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 114358336749576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550660251) (lf 10603487262) (lf 1153049059096592422) (lf 12550660251)) (node (lf 105565532782744) (lf 8264961083723387158552) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272265) (lf 123158724870216) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 792723697592205324) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 6494019603950962294798) (lf 1006706695)) (node (lf 101716705222823) (lf 107214598537270) (lf 9002947960054632546364) (lf 101716705222823)) (node (lf 46734143692805) (lf 819742001653530654) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 8265096218100487585864) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206988890464952324) (lf 3359055) (lf 129753781469226) (lf 1206988890464952324)) (node (lf 130304812884133) (lf 756683905322778640) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513093) (lf 1008898683830009896) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930667) (lf 122608298524708) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295408773) (lf 3219847) (lf 855777398694952996) (lf 14295408773)) (node (lf 837769598262853778) (lf 6715326495137909162008) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 1144024264971190318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 1153012773199069192) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 999903581552459918) (lf 11274838056) (lf 1153024870108856362) (lf 999903581552459918)) (node (lf 9224227824150620029082) (lf 864774699392434200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056415) (lf 131956428636256) (lf 2056415) (lf 2056415)) (node (lf 68727732084797) (lf 936842186350477324) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1122313) (lf 3162407) (lf 7674692289463813898254) (lf 1122313)) (node (lf 8560118009301034123428) (lf 954873085252239432) (lf 1153051260938453072) (lf 8560118009301034123428)) (node (lf 5302181895) (lf 900806795214782494) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 1144027563506466894) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3490135) (lf 12752191544) (lf 113810124955783)) (node (lf 11142049619144025096206) (lf 79172890640400) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 131405532684431) (lf 6863008545114027376684) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 1044957721713770556) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6715326495144419672198) (lf 878288798419763216) (lf 8707691955289546227748) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 94568200896536) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 8322482222) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 8560136001704948105224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10773348923200854310916) (lf 107213927415852) (lf 8560118009296671146032) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 8265096191712208519192) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 900819989085880374) (lf 1843423) (lf 1843423)) (node (lf 141304358953151) (lf 140749836845068) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 140753863868428) (lf 1597573)) (node (lf 1035920284480454790) (lf 13423108168) (lf 1153051258790969392) (lf 1035920284480454790)) (node (lf 1441187618913452080) (lf 756691606870229022) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 900822188377571386) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3506487) (lf 91270471270436) (lf 92919001325701)) (node (lf 33538393350187) (lf 13087244408) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 774711502937882664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 140751649439752) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10035389090457605750792) (lf 3342697) (lf 2097342) (lf 10035389090457605750792)) (node (lf 62126769446953) (lf 9371765723749927010320) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206735) (lf 13422362670) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 6936615357632695353352) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684850651272) (lf 878301993096364056) (lf 6789194543922755797030) (lf 972878684850651272)) (node (lf 66524816023593) (lf 105563317338136) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 12483264570) (lf 5973385289) (lf 5973385289)) (node (lf 8523800679) (lf 11811553292) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 6125057700878335901710) (lf 2483134469)) (node (lf 57727649128485) (lf 983107) (lf 9003083065844430651448) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 102265185058846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315726437) (lf 900825486912454720) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033517067) (lf 3547567) (lf 127554489745446) (lf 5033517067)) (node (lf 59927477723173) (lf 684626316519211024) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 837761897989619752) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 11811840048) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403094675) (lf 3178869) (lf 134156391448686) (lf 10403094675)) (node (lf 1080969475564863656) (lf 927820696397660176) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178546321) (lf 1008908577555300398) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363561) (lf 134149546344456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261716) (lf 819744752982736926) (lf 855780697632538666) (lf 1261716)) (node (lf 67624059232307) (lf 7084387477402337886232) (lf 67624059232307) (lf 67624059232307)) (node (lf 761939) (lf 139651399532616) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 936838887815544844) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 8560054940210190172174) (lf 4764852231)) (node (lf 128105521160359) (lf 900827140340645946) (lf 1153051259596275772) (lf 128105521160359)) (node (lf 14295834821) (lf 837756400163045406) (lf 14295834821) (lf 14295834821)) (node (lf 15906676901) (lf 1080973869785677896) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3490127) (lf 103365904662576) (lf 43432789811215)) (node (lf 1062952877763674276) (lf 7600815242275805528080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15839346884) (lf 11543101484) (lf 15839346884) (lf 15839346884)) (node (lf 13429734148749317144620) (lf 1098994318561935396) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3691192343) (lf 3441021) (lf 8781415881189735350308) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 7600770210677578252312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311307415701) (lf 113258019799086) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464106941382832) (lf 855780695350837256) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 319523) (lf 1008913530189774888) (lf 1153029268155433002) (lf 319523)) (node (lf 1548349) (lf 7822320290746845429784) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 16107110512) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 140748897206284) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 40133852274697) (lf 3162411) (lf 1098982772213448718) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 109964250021960) (lf 1153051262549065832) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 927828392710619166) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 9371954912317672259668) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764490) (lf 3375457) (lf 130854232637496) (lf 927828394321764490)) (node (lf 26941189365801) (lf 102264245534736) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125265038) (lf 7822257251347178405932) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 140751447679056) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428896601853558792) (lf 10939924496) (lf 8707709969688055742500) (lf 10330428896601853558792)) (node (lf 105015642742935) (lf 774702706844860440) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 105565330604086) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 8781695088973470040072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1026915284316102818) (lf 107214866432046) (lf 1153022671488221232) (lf 1026915284316102818)) (node (lf 140200686117051) (lf 9371900836136794882072) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 954863184882860086) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 1044938474622779404) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 93468018163726) (lf 1597575)) (node (lf 26940786663461) (lf 14227767331) (lf 1153024871048380472) (lf 26940786663461)) (node (lf 1441187618913452080) (lf 8855211861385427648542) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 8265096210403906191418) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3506491) (lf 103365099356196) (lf 110511187435657)) (node (lf 24741897609229) (lf 6346364587667236257808) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 100066832859176) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 116010288283660) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114910844559497) (lf 3309933) (lf 127557308317776) (lf 114910844559497)) (node (lf 91882494582086001678942224) (lf 837748703581650960) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 16107044910) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 91268592222216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3959676955) (lf 1008913529116033048) (lf 8560118003799113007142) (lf 3959676955)) (node (lf 106115288719513) (lf 123155503644696) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 116561118134336) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 13153894412) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 855774098683625486) (lf 4630814725)) (node (lf 31339370061833) (lf 1015875) (lf 1044939579771912252) (lf 31339370061833)) (node (lf 1153027620096901296) (lf 116558836432926) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852630117) (lf 927847084408291392) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3293509) (lf 96768432144426) (lf 11476885643)) (node (lf 97318390292645) (lf 86871082516496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 864783495485456424) (lf 1695947) (lf 1695947)) (node (lf 15906726059) (lf 1728702) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3375481) (lf 6494001601647080685604) (lf 1220629)) (node (lf 1466419) (lf 1080943083460100112) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 1080969471201902638) (lf 942163) (lf 942163)) (node (lf 141303419347177) (lf 6936714436824497684488) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1540244) (lf 1008913529518686238) (lf 8560118005998136262698) (lf 1540244)) (node (lf 138001528627387) (lf 8264979098121896673304) (lf 138001528627387) (lf 138001528627387)) (node (lf 680011) (lf 13825409102) (lf 680011) (lf 680011)) (node (lf 8523833403) (lf 140748494503948) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 6789194530728616263694) (lf 11208302727)) (node (lf 101716168319113) (lf 107214866972730) (lf 1099008064202113132) (lf 101716168319113)) (node (lf 117111478853765) (lf 7822284265248361283614) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1144024264971616328) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 129754184122416) (lf 81604190059559036492267526)) (node (lf 61026184060971) (lf 94567664025616) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 105564659515436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 950362887279837232) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671562903) (lf 3359103) (lf 855780697229885476) (lf 10671562903)) (node (lf 11437512781245968695334) (lf 711652312061558808) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1098997070630109332) (lf 1144030862041055278) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111830139851395719213236274) (lf 1153018270757289992) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368227) (lf 107213926809644) (lf 9003056036550084984874) (lf 1368227)) (node (lf 68723839311917) (lf 900803496679899160) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126021966727823514) (lf 17046683768) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 14093884496544902529118) (lf 1044931877552914444) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79791760605869319544422404) (lf 3391789) (lf 8781587005880947834894) (lf 79791760605869319544422404)) (node (lf 32438747488267) (lf 1080980471888609364) (lf 32438747488267) (lf 32438747488267)) (node (lf 1646665) (lf 8855392005370522796062) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1144030862041350228) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3490145) (lf 107764756545596) (lf 9346855575561)) (node (lf 35737416622121) (lf 116557896908816) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 900814491527741484) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 1099009165123027054) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988168) (lf 878307490117713936) (lf 140750240383012) (lf 10330573028832560988168)) (node (lf 9076653869361651925142) (lf 837753097467314200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 123157516910646) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798484) (lf 9529573388) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368103) (lf 116561319460910) (lf 8707709976285125509168) (lf 1368103)) (node (lf 105015911309471) (lf 9371954879332323426328) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348688) (lf 9371954895824997842998) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358904033) (lf 17181425676) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 90119) (lf 141304291786944) (lf 140751447654412) (lf 90119)) (node (lf 88859811084653856798556166) (lf 139651063988270) (lf 1098982774495150128) (lf 88859811084653856798556166)) (node (lf 1144019871287689398) (lf 1143997876692516888) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 140752589668568) (lf 7379562422871689527354) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110510650499207) (lf 3162419) (lf 9003056021156922195982) (lf 110510650499207)) (node (lf 837764100167843978) (lf 123158389522528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535120437257) (lf 9371954882630858309662) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 1144037459111149664) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44533509398543) (lf 3228003) (lf 17181409340) (lf 44533509398543)) (node (lf 62125695688721) (lf 139647641436176) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 9371900847131911159852) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 1044909887320064008) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 101715094446217) (lf 89619862355984) (lf 8781695104366632828964) (lf 101715094446217)) (node (lf 35737953558569) (lf 1008889885857529880) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 105565599039546) (lf 1826967) (lf 1826967)) (node (lf 16443539668) (lf 1044913185854963724) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 1597587) (lf 3178761) (lf 12751847438) (lf 1597587)) (node (lf 26940786663433) (lf 15033720928) (lf 8560172056890246201400) (lf 26940786663433)) (node (lf 141300197744825) (lf 900806791724908574) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1080966173472718906) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 134151425392676) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 7084234350616960499728) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 123156577386536) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 14966833164) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 936845489248256136) (lf 3408241) (lf 129757942218856) (lf 936845489248256136)) (node (lf 132504104607917) (lf 864770301614358544) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 864791188308672558) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 103363220307976) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1532059) (lf 1144021517937393688) (lf 1098982773824061478) (lf 1532059)) (node (lf 105565532897432) (lf 6863008534118911098904) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272277) (lf 139650862661696) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077785) (lf 16375513100) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 6936723447322287325198) (lf 13221666949)) (node (lf 101716168335525) (lf 878304194132918326) (lf 1153029269363392572) (lf 101716168335525)) (node (lf 1630403) (lf 139648580960286) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 105561438748736) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 3424585) (lf 107763548586026) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 711647914015047696) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415749) (lf 8265069178910537269288) (lf 14027415749) (lf 14027415749)) (node (lf 15772246187) (lf 950356289404665892) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408787) (lf 3506553) (lf 6494019616045590200356) (lf 14295408787)) (node (lf 11289920815357025861650) (lf 1143993478646038544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 1008916274136809518) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 6789149491433807593480) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1288081172555022350) (lf 1144021518340046878) (lf 8560136020396645777450) (lf 1288081172555022350)) (node (lf 138001528610987) (lf 7379562404179991855128) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 14228062292) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 828755793682972684) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 8560117990604973473806) (lf 11208417415)) (node (lf 128104984289417) (lf 1080971125838446656) (lf 1153055658179723332) (lf 128104984289417)) (node (lf 1630279) (lf 8265042151815214858270) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9371954909019137376334) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431687) (lf 3359063) (lf 129754318340146) (lf 113809185431687)) (node (lf 61026049810471) (lf 864770297587679248) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 11543707692) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 950367286131720252) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3506559) (lf 6936804524210208047140) (lf 10671546503)) (node (lf 101717107957927) (lf 7822176175558769311768) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 131949449314350) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 855787292420702216) (lf 16846315699) (lf 16846315699))) (node (node (lf 10773348923201055662114) (lf 878301994438541356) (lf 1153055656434892842) (lf 10773348923201055662114)) (node (lf 106115557187757) (lf 927825094175735832) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 837769594571014198) (lf 778319) (lf 778319)) (node (lf 141304358985975) (lf 1044936275599491084) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1138821) (lf 141303352131776) (lf 140753058463756) (lf 1138821)) (node (lf 127005875298439) (lf 13087752250) (lf 9003056039848619868208) (lf 127005875298439)) (node (lf 1581121) (lf 7379454321087469649950) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 7600959380553625829434) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3326259) (lf 96766955749396) (lf 84122371432581)) (node (lf 1053944578863022218) (lf 131952335093872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135164195684672269221896) (lf 1144001175227400222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 14161084424) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44533509398537) (lf 3178857) (lf 15839248492) (lf 44533509398537)) (node (lf 62126769446957) (lf 8264961079325340647440) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771728) (lf 12214255662) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 6272532570977943535624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972861642219094152) (lf 878288798956634136) (lf 1153052357497307172) (lf 972861642219094152)) (node (lf 66524279136297) (lf 1143997876691910680) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 123157785346106) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147495) (lf 11006148620) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 130851414065166) (lf 1409359877)) (node (lf 57727112241161) (lf 16107724912) (lf 8781695115361749106744) (lf 57727112241161)) (node (lf 141300197728433) (lf 86869740470302) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 1144016568390221882) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3473729) (lf 101166210285606) (lf 1006739467)) (node (lf 59927477755949) (lf 8264825971336519286800) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 139649252048936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 14966439950) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3506545) (lf 130857722298476) (lf 3422724115)) (node (lf 132503030800529) (lf 900799098364952592) (lf 132503030800529) (lf 132503030800529)) (node (lf 16174948497) (lf 100063611633710) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363565) (lf 127552476479496) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550627475) (lf 10940039198) (lf 1153055656166457382) (lf 12550627475)) (node (lf 1531963) (lf 819738703118647320) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 131954818023496) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466033208) (lf 828752495148040204) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 6789167509130851991566) (lf 2617319431)) (node (lf 97318121824393) (lf 1144021519950659638) (lf 8707908141265799938108) (lf 97318121824393)) (node (lf 11953940559313576148996) (lf 819742001921966110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 954873080487510088) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3408207) (lf 134151828045866) (lf 1171471)) (node (lf 846773498580123812) (lf 92368640737296) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129756332376260) (lf 1080956277868068904) (lf 129756332376260) (lf 129756332376260)) (node (lf 68727060930661) (lf 1062965521542905892) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954846693886673028) (lf 3375485) (lf 7674611236765148987428) (lf 954846693886673028)) (node (lf 1089973376620322978) (lf 6862900447727854010392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762089264516544363790356) (lf 954876376337989678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 6936741458422261956616) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 999903581552427150) (lf 878301994170105896) (lf 1062953977073467434) (lf 999903581552427150)) (node (lf 9224227824150619963546) (lf 864774699660869656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 15033368672) (lf 1826971) (lf 1826971)) (node (lf 68727329366077) (lf 1044928579017981964) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40133315338247) (lf 3211559) (lf 8560136005003482988558) (lf 40133315338247)) (node (lf 8560081976655523119240) (lf 1008916280780783688) (lf 1153055658985029712) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 9371846796239801221150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1144027563506499662) (lf 15638257831) (lf 15638257831))) (node (node (lf 711647915559436422) (lf 3359067) (lf 114361557975096) (lf 711647915559436422)) (node (lf 11142328842871013457934) (lf 79173159075856) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8781650092566125297862) (lf 7600878308063751618604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 1062972120223285308) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1253401) (lf 774708755769425936) (lf 1153022670682914852) (lf 1253401)) (node (lf 135802102669479) (lf 6715389545532692463640) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 139646433427502) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 1153024867827154952) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95119098552453) (lf 1144021519279570988) (lf 8707691961886615994416) (lf 95119098552453)) (node (lf 105565801365676) (lf 8855392002071987912728) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827023) (lf 900819989354315830) (lf 1827023) (lf 1827023)) (node (lf 141304358887615) (lf 104466221596684) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 81373390077966) (lf 1138823)) (node (lf 8486322021408760414342) (lf 13423370312) (lf 1153052358302613552) (lf 8486322021408760414342)) (node (lf 175926223011896) (lf 756691607138664478) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 9371846811632964010042) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3522871) (lf 93469494558756) (lf 110511187370117)) (node (lf 26941055131661) (lf 139651063988344) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 11274666024) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205353373736) (lf 116009482878988) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 97316511015049) (lf 3359083) (lf 114362363281476) (lf 97316511015049)) (node (lf 62125695639569) (lf 7084387473004291375120) (lf 62125695639569) (lf 62125695639569)) (node (lf 16174948559) (lf 13825065006) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913457) (lf 8559928836122088685576) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 878304192119652376) (lf 8560081975002093977638) (lf 1269787)) (node (lf 66524816023577) (lf 109961363914776) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 139650460008506) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 12348489740) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 6493992582353198022670) (lf 4630618117)) (node (lf 31338833158153) (lf 1597560) (lf 1153052358839484472) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 105563719991326) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 9371846814931498893376) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3178821) (lf 129753513033766) (lf 10403045515)) (node (lf 59926403915789) (lf 9371630615761105649680) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 7379562412976084877352) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 14161412144) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3195253) (lf 17181818990) (lf 12013707411)) (node (lf 1080961228892078224) (lf 8855446040869469945872) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353681) (lf 102262903357486) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 17180983304) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12617728148) (lf 878301993499017246) (lf 8707655929791062081578) (lf 12617728148)) (node (lf 11585104750433446281242) (lf 7379535382582227583000) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 761931) (lf 116562057658446) (lf 761931) (lf 761931)) (node (lf 8523849851) (lf 1044925280483049484) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 8707628892800135020558) (lf 4765048839)) (node (lf 101716705222821) (lf 954870335869190202) (lf 1153055657642852412) (lf 101716705222821)) (node (lf 15369576645) (lf 837756400431480862) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 1080973870054113352) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3539279) (lf 12752126000) (lf 43433863553039)) (node (lf 1062952877965025444) (lf 7822176171160722800656) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15839396036) (lf 94566053429292) (lf 15839396036) (lf 15839396036)) (node (lf 13429788191944845590572) (lf 1004399485335765034) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080563219) (lf 3473789) (lf 1153014974101405732) (lf 2080563219)) (node (lf 1499191) (lf 7822131139562495524888) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1144027563506122798) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818463007429755056) (lf 8560081958509419560968) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 352291) (lf 1080971124227833896) (lf 8560226092389193351210) (lf 352291)) (node (lf 35738222026797) (lf 8265042148516679974936) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 16107143280) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 828759092217905164) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 140750240202766) (lf 40134926016521)) (node (lf 1400875) (lf 1144024264971190307) (lf 1153055660595642472) (lf 1400875)) (node (lf 13893165191) (lf 927828392979054622) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1080980467123880020) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764486) (lf 3408225) (lf 134152767569976) (lf 927828394321764486)) (node (lf 35737416622125) (lf 105562780467216) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092016033906830) (lf 837764096744439852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 1071984268823871592) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573011789929414664) (lf 9664225296) (lf 8781496945983028166692) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 9371720692151699734552) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 109963377180726) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 9003056017858387312648) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8412490009117514285188) (lf 107215269134382) (lf 855787295105056816) (lf 8412490009117514285188)) (node (lf 106115691372703) (lf 8855446045267516456984) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 9371900852629469298742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 1062952873400696844) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 96766553096206) (lf 1204363)) (node (lf 31338833174565) (lf 14228414548) (lf 1044939579503476792) (lf 31338833174565)) (node (lf 106115691421881) (lf 9371720695450234617886) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925351) (lf 9371900854828492554298) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3522875) (lf 12752027684) (lf 110512261177481)) (node (lf 59926403964965) (lf 684626311284719632) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 102265856147496) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388457) (lf 122607358050316) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96766755192968) (lf 3342701) (lf 129756331606096) (lf 96766755192968)) (node (lf 106114751766697) (lf 837748703850086416) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858284177) (lf 983086) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 93467615510536) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959644179) (lf 1080971123154092056) (lf 8781478932684030279718) (lf 3959644179)) (node (lf 101717107875993) (lf 131951596797976) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288921) (lf 123158187999296) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 13959299084) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 7674584203072756809742) (lf 10000343173)) (node (lf 57728186064937) (lf 1597564) (lf 140750240579644) (lf 57728186064937)) (node (lf 1597507) (lf 123155906297886) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 927847084676726848) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3342661) (lf 97867943788586) (lf 13624500363)) (node (lf 103915728511147) (lf 6715326490739862650896) (lf 103915728511147) (lf 103915728511147)) (node (lf 1925323) (lf 864783495753891880) (lf 1925323) (lf 1925323)) (node (lf 16846282987) (lf 1556575) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 3408249) (lf 6789149506826970382372) (lf 46730922074131)) (node (lf 32439284424723) (lf 1080943083728535568) (lf 32439284424723) (lf 32439284424723)) (node (lf 679955) (lf 105561169854510) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 8560027915313891016712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 1080971123556745246) (lf 8707691958588081111082) (lf 1302559)) (node (lf 103916399648939) (lf 8855274908481676066840) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007699) (lf 13825441870) (lf 1007699) (lf 1007699)) (node (lf 17114816755) (lf 792724797103849484) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 6936768483318561112078) (lf 13355786375)) (node (lf 128105521160357) (lf 1144021520219095098) (lf 140753327603820) (lf 128105521160357)) (node (lf 15369674949) (lf 864777997927317534) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 8855392031758801862734) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723237347941498886) (lf 3424597) (lf 130853695766576) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 774698308798349328) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 109962706092076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1004406082808283184) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893319) (lf 3383707) (lf 8560081973902582349860) (lf 10268893319)) (node (lf 11437512781245968695318) (lf 711652312329994264) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1098995421161226388) (lf 1080987063388209198) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 11543085091) (lf 1153049059365027882) (lf 1400995)) (node (lf 1423172670715281452) (lf 9371846792941266337816) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321749) (lf 17046683772) (lf 6510321749) (lf 6510321749)) (node (lf 1720444884832141406) (lf 1062946276330831884) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 79791760605869320014209030) (lf 3359023) (lf 9002947934765865107470) (lf 79791760605869320014209030)) (node (lf 58827831894059) (lf 116561319755860) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874311) (lf 9371900839435329765406) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 1080987064193646688) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 26939175854093) (lf 3514795) (lf 114361826410556) (lf 26939175854093)) (node (lf 26941189333009) (lf 123154966773776) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523123217) (lf 9371846803936382615596) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 140753462091886) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573028832560971784) (lf 900827137522073616) (lf 1153029267752779812) (lf 10330573028832560971784)) (node (lf 9076626847213796245654) (lf 864774695634190360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 131953610063926) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 738668406630367244) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 30239724216359) (lf 123158389325870) (lf 1153024870511509552) (lf 30239724216359)) (node (lf 140200551866551) (lf 1080947481506611224) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457315920) (lf 9372026953419035902006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904001) (lf 140750642249740) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 548871) (lf 141304291655872) (lf 1062977062656868364) (lf 548871)) (node (lf 88859811120682653817520134) (lf 12215148598) (lf 140750240481328) (lf 88859811120682653817520134)) (node (lf 9371810785588751548574) (lf 1143997876692549656) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140752589668560) (lf 7600923351756606799930) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 92919001325703) (lf 3195187) (lf 1153049057485979662) (lf 92919001325703)) (node (lf 1053944578930204834) (lf 123158389555296) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 1080950780041494558) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 131949717815408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 3260771) (lf 13154893892) (lf 26939175837705)) (node (lf 35737416605737) (lf 7084369458605781860368) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 1080958476622889004) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788341966) (lf 140746615259144) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 119307280490633) (lf 107212048400400) (lf 9003056033251550101540) (lf 119307280490633)) (node (lf 35737953558553) (lf 1080947480969199640) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 109963645616186) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 1062927584632881164) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 114358739402766) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 15033172035) (lf 1153029269094957112) (lf 57727649128487)) (node (lf 141300197744817) (lf 927828389891784734) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 9372026955618059157562) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 17181212708) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 7379382255796850196496) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 131952670539816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 129757338238988) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114361021636744) (lf 3441009) (lf 130857453863016) (lf 114361021636744)) (node (lf 132503030833297) (lf 9371810759746200797200) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027399313) (lf 900819985864507438) (lf 14027399313) (lf 14027399313)) (node (lf 13577312605488242360368) (lf 12751798280) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671579283) (lf 878296495940796446) (lf 140750240399398) (lf 10671579283)) (node (lf 101717040758936) (lf 7379517368183718068248) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368585) (lf 113263120072776) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 2097164) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 855775198195269646) (lf 13221798021)) (node (lf 92919941079177) (lf 954870335600754742) (lf 8560226102284798001212) (lf 92919941079177)) (node (lf 1663171) (lf 7822239229252087496734) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1144019866925072448) (lf 15906709733) (lf 15906709733))) (node (node (lf 1206988890464952330) (lf 3457353) (lf 114360618450986) (lf 1206988890464952330)) (node (lf 130304007577765) (lf 711647914283483152) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513099) (lf 954855488301465640) (lf 15906513099) (lf 15906513099)) (node (lf 9224444023324234301610) (lf 950362886474530852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876933) (lf 3539321) (lf 6789167521225479897124) (lf 10268876933)) (node (lf 133603213631667) (lf 711652307095502872) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 109959216431150) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 8560036922513145774088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 999886538786652302) (lf 11274616867) (lf 8707709972986590625834) (lf 999886538786652302)) (node (lf 7010609527555859234970) (lf 7600923333064909127704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608356753915930) (lf 14228095060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144052310303654074) (lf 846770192460890124) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1153022669206519822) (lf 13356032135)) (node (lf 128105521160329) (lf 107215269625920) (lf 8781695128555888640080) (lf 128105521160329)) (node (lf 5302198343) (lf 8855337962174994251806) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 1080977168588996686) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 3424599) (lf 17181327410) (lf 113810124972175)) (node (lf 61026049810447) (lf 900799095143514128) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 11543740460) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856929871) (lf 1004410481660166204) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282224791) (lf 3539327) (lf 855785095276462116) (lf 12282224791)) (node (lf 105015777091751) (lf 756688308603781144) (lf 105015777091751) (lf 105015777091751)) (node (lf 778263) (lf 131949717749806) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 7231970428395444469768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274378863047984037892) (lf 837764099630121004) (lf 855785096081768496) (lf 88255274378863047984037892)) (node (lf 12953559227) (lf 927825094444171288) (lf 12953559227) (lf 12953559227)) (node (lf 1040479) (lf 7379562420672666271798) (lf 1040479) (lf 1040479)) (node (lf 141304358985967) (lf 1062950674377408524) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 140753326931980) (lf 1204357)) (node (lf 819747502366670982) (lf 12886237248) (lf 1153049059767681072) (lf 819747502366670982)) (node (lf 35738222010417) (lf 7822176178857304195102) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 8265042167208377647162) (lf 876647) (lf 876647))) (node (node (lf 92918464454789) (lf 3359031) (lf 12751896596) (lf 92918464454789)) (node (lf 1417261) (lf 131954482577520) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 1144001175227432990) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 950362884595482632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 82209907429028706310520840) (lf 3211625) (lf 15973466222) (lf 82209907429028706310520840)) (node (lf 62125695672337) (lf 819734305072136208) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078722576) (lf 12482723886) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946257) (lf 6493893499862860808200) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878684850667668) (lf 10939990040) (lf 1153055656032239652) (lf 972878684850667668)) (node (lf 66524279136281) (lf 100065759117336) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 131953878499386) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 11140382732) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 134149948997646) (lf 2483101701)) (node (lf 31339370061861) (lf 983075) (lf 9003056044246666379320) (lf 31339370061861)) (node (lf 141300197695665) (lf 1144001175226794014) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 7822320312737077985344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3506497) (lf 12752044070) (lf 2885787659)) (node (lf 59926672416781) (lf 8855121781696298680336) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 8264961092519480180776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 140751649488910) (lf 7315742763) (lf 7315742763))) (node (node (lf 82814444134824463330082835) (lf 3539313) (lf 134156257230956) (lf 82814444134824463330082835)) (node (lf 132504104607889) (lf 900799098633388048) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 100063880069166) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 129751499767816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550627467) (lf 10603749406) (lf 6789194546121779052586) (lf 12550627467)) (node (lf 33539064487979) (lf 819738703387082776) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 13422755912) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543862660726840) (lf 846766893925957644) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 6936741461720796839950) (lf 4764803079)) (node (lf 128104984289447) (lf 864793393975787578) (lf 9003056046445689634876) (lf 128104984289447)) (node (lf 97926681115941660810297348) (lf 9371765731446508404766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 9371900862525073948744) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270731) (lf 3440975) (lf 17181261866) (lf 43431850270731)) (node (lf 1062946280693907620) (lf 7084306408210998558736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13960298692) (lf 92367299215400) (lf 13960298692) (lf 13960298692)) (node (lf 68727060930605) (lf 1062972118612672548) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3391869) (lf 8560054952304818077732) (lf 1237015)) (node (lf 1089971177395601554) (lf 7084261376612771282968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1008919572671741998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 1153014972222357512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8191210140077751713934) (lf 864783491928686632) (lf 1098982774092496938) (lf 8191210140077751713934)) (node (lf 9224218816401005428890) (lf 9371810764144247308312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 15033401440) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1062942977795899404) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13745036271621) (lf 3227943) (lf 8707709957593427836942) (lf 13745036271621)) (node (lf 8560118005452542083208) (lf 1080973874818842696) (lf 8781713156148537688168) (lf 8560118005452542083208)) (node (lf 13893181639) (lf 7822347315643144585246) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 8855446078252865290324) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 127555697705016) (lf 7600770206283894702214)) (node (lf 11142328842871013425166) (lf 1143993478645399568) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8191291231262545068174) (lf 819749698234925100) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 129757338910828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759301641) (lf 878296495001272336) (lf 7674692301558441803812) (lf 31337759301641)) (node (lf 105015642841239) (lf 7600833261072361553944) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 139646433460270) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415253) (lf 140750240153608) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125905692598437) (lf 1335342) (lf 8781478938181588418608) (lf 125905692598437)) (node (lf 106115691405495) (lf 954846691940007960) (lf 106115691405495) (lf 106115691405495)) (node (lf 2089183) (lf 9371846809433940754486) (lf 2089183) (lf 2089183)) (node (lf 140204578824383) (lf 882808885621522444) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 90169483231246) (lf 1204359)) (node (lf 1035927981061849222) (lf 13825761358) (lf 1153055656837546032) (lf 1035927981061849222)) (node (lf 175926223011888) (lf 9371702681051725103134) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990885) (lf 927843785873408058) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3359035) (lf 96768029491236) (lf 110512261111941)) (node (lf 59926672416811) (lf 139651063988348) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 864783491727212584) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 122606552645644) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114908697059465) (lf 3178861) (lf 129755526299716) (lf 114908697059465)) (node (lf 62126769446929) (lf 7379535378184181071888) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448465) (lf 14227767342) (lf 14027448465) (lf 14027448465)) (node (lf 62129856716849) (lf 8781289765007005958152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595987) (lf 900827138058944536) (lf 1153018272770555942) (lf 2080595987)) (node (lf 66524279021593) (lf 113259898847256) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 109964048269376) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 12616957964) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483200005) (lf 3293455) (lf 6789140487533087719438) (lf 2483200005)) (node (lf 57728185999397) (lf 1015843) (lf 1153055657374416952) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 109961766567966) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 8265069192104676802624) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3195205) (lf 130853024677926) (lf 11476787339)) (node (lf 59927477723149) (lf 6198817656675055681552) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302214667) (lf 7600923341861002149928) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 11811938352) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 3309941) (lf 17181868148) (lf 12013756563)) (node (lf 1080969475564863632) (lf 1008885489422041104) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906933904) (lf 900825483422728238) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419363537) (lf 6125057697579801018376) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1540250) (lf 900827138461597726) (lf 1153018273038991402) (lf 1540250)) (node (lf 11585104750433446215706) (lf 7600896311467144855576) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1007709) (lf 123159127523406) (lf 1007709) (lf 1007709)) (node (lf 8389615723) (lf 1062939679260966924) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 8781415869095107444750) (lf 9597689991)) (node (lf 97318121808009) (lf 1008913531397734458) (lf 140750643249220) (lf 97318121808009)) (node (lf 13490495621) (lf 7379562407478526738462) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 109959485259848) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 3342673) (lf 114361021104176) (lf 25840603750411)) (node (lf 26941189349415) (lf 9371702673355143708688) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 100067101294636) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 1004406082405629994) (lf 16175177963) (lf 16175177963))) (node (node (lf 3691241495) (lf 3506557) (lf 6789194542823244169252) (lf 3691241495)) (node (lf 31339772796967) (lf 8264852997332330070040) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 1080980466318344238) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1990771) (lf 8707655911099364409352) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 107213659013160) (lf 8781587021274110623786) (lf 417827)) (node (lf 68723839311931) (lf 8855337958876459368472) (lf 68723839311931) (lf 68723839311931)) (node (lf 1663131) (lf 139654083887216) (lf 1663131) (lf 1663131)) (node (lf 14020088509751603462204) (lf 846773490995822604) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 8560226076996030562318) (lf 40134926082057)) (node (lf 32438747504683) (lf 1144024269602144328) (lf 1153055660864077932) (lf 32438747504683)) (node (lf 15503777927) (lf 9371873817837565493278) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 9372026969911710318676) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394254614662) (lf 3440993) (lf 17181376568) (lf 927828394254614662)) (node (lf 26941189365777) (lf 109960827043856) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 9371783753541599313964) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 1071986467847127148) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028832560988180) (lf 13087408144) (lf 1153024869706203172) (lf 10330573028832560988180)) (node (lf 7010591510958326464662) (lf 10200924184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 113261912113206) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 1153049057083326472) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1026913085091496068) (lf 109964249595950) (lf 7674692308155511570480) (lf 1026913085091496068)) (node (lf 140200686117047) (lf 1008889887468552216) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 1008906380142968886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881518900173848766) (lf 1071960072789655564) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 97866064740366) (lf 1335435)) (node (lf 22542605918217) (lf 14227767363) (lf 1062953978012991544) (lf 22542605918217)) (node (lf 106115691421873) (lf 10603577374) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 8855446063959214129210) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3178813) (lf 114360215797796) (lf 110512261243017)) (node (lf 33538124898317) (lf 83572547584016) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595131529) (lf 105564391079976) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 116011093688332) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114358941237384) (lf 3285391) (lf 130855843250256) (lf 114358941237384)) (node (lf 97318390276241) (lf 7379562399781945344016) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 1015854) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 96766150443016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302683) (lf 107212585238552) (lf 9002839861568947552294) (lf 1302683)) (node (lf 106115288604825) (lf 10201530392) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901705) (lf 131954281152576) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 15570108428) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 8560027918612425900046) (lf 11074084997)) (node (lf 57727649128457) (lf 17046683683) (lf 7674728343549600366652) (lf 57727649128457)) (node (lf 565315) (lf 131951999451166) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9371873836529263165504) (lf 7315693605) (lf 7315693605))) (node (node (lf 909820593553129611) (lf 3162439) (lf 101166478721066) (lf 909820593553129611)) (node (lf 130304007577771) (lf 6862900443329807499280) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663115) (lf 9371810772940340330536) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 13959323728) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074117) (lf 3424633) (lf 8560036937906308562980) (lf 46730922074117)) (node (lf 63225610002451) (lf 9372026932528314974224) (lf 63225610002451) (lf 63225610002451)) (node (lf 1745107) (lf 105561438289966) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 8781388844198808289288) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960965571011592206) (lf 107212987891742) (lf 9002839863767970807850) (lf 10551960965571011592206)) (node (lf 103916399583387) (lf 837753101628162072) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 139651802185806) (lf 679963) (lf 679963)) (node (lf 17114816747) (lf 846767993437601804) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 1153018271159943182) (lf 10134610055)) (node (lf 128104447385737) (lf 900827140743299136) (lf 1099009163713740910) (lf 128104447385737)) (node (lf 14295801989) (lf 864777998195752990) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 954876378753957966) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3473749) (lf 134152230699056) (lf 87420906365067)) (node (lf 61026184060967) (lf 9371720687753653223440) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 116559775957036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 1062965522482430002) (lf 16175177901) (lf 16175177901))) (node (node (lf 12282175639) (lf 3408255) (lf 8707655926492527198244) (lf 12282175639)) (node (lf 93696104703966975552176150) (lf 9371657641756916432920) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729159) (lf 123153356161070) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 8781478916191355863048) (lf 16846332147) (lf 16846332147))) (node (node (lf 1466531) (lf 11544059948) (lf 8781713122063677227050) (lf 1466531)) (node (lf 11658900736126696767532) (lf 7822347312344609701912) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8389402717) (lf 7379535399074901999670) (lf 8389402717) (lf 8389402717)) (node (lf 1720444884832075870) (lf 1098975073886666764) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 79791760605869320014209028) (lf 3457327) (lf 1153035863346249742) (lf 79791760605869320014209028)) (node (lf 90067113590792198824411146) (lf 116561319788628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 8855446048566051340318) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243913) (lf 9372026976508780085344) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 44531361898509) (lf 3539297) (lf 127555966140476) (lf 44531361898509)) (node (lf 62125695688745) (lf 131951059927056) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 927836089292013612) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 9126903816) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84122774184073) (lf 1008913528579162128) (lf 8781587017975575740452) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 900803493190025240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 12214796342) (lf 1728663) (lf 1728663)) (node (lf 16443654372) (lf 765690004797243404) (lf 16443654372) (lf 16443654372))) (node (node (lf 30239724199943) (lf 131954482479150) (lf 882809992380973104) (lf 30239724199943)) (node (lf 140200551866527) (lf 1080947481775046680) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345441489) (lf 100063880609846) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358772929) (lf 1044949469739221004) (lf 141304358772929) (lf 141304358772929)))))))
set_option maxRecDepth 524288 in
private def p38835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ac20790d4a7b712cc26953d982ce4a229ebc13b02ed4f5629f8556a7a723f447d53d1826a0d2a9e7d29d02ed4f360a8938c815711c42c640a98152002c05553cb8f820fb29e4c38708314f1e2b185f8a78b0c0c20c53c38f720f5c3e953c18dea1be431753bf8dda1f7a9bec5e726f94ef64ae88f2a77717c41fa816703914df62fc88f312ba21544ad937ca773020404692bea733179c9cc4c8782ca321a9dbc1a901be071a9c0c5970a724e0244ac8b311294ed694593b3882a4ec647d93af91fa22ba9c1d38311b54eb647993ab92ba256a9d4c13b03694e9e0a481b4a74b179c3ca87dca7470fec0b39292a74316742fc539f8fba4e764ad939b92ba229c20a53998bbe4d9c9c3894f0ac2254447a85f8a72f051c0a18026a72b17ac302539388de12ba9c8d2b70fa54e3e4a8894ea71b17a40cd81c0a717238447e89570fa523764a088dca71314e42c8854f25764a2a9c3c5e70f6a4d9c3ee9385929e4e0e4a8895ea703153c0bb937f91b62544425537d838215b43ee537b82b6063a9bcc6670fe14dde3e985f9256f4adc4a7537581a6044a9b9c8fd10b94dc647d88fd12894dbe20a936d90aa4dae4ae88a6a6d3057c3ce837aa6cf1ed43e952f78bd64bda9b2c1a90391079e01d81e6a6c7169c2ac536188a61562435c3950b4605ea33bc07910d6252441246758cee19d42c6535f8f824d763ce87f2826f1894314813706a14d6e4a2935991fa21429abc6470d454ce63369338a6ab19cc38040bb8176176a987c6730d824c3c10b53538d760a1a9a5c42d07d924760ef891c90eb1ac417380b105011836336824f2649182e02882e303a21834102860b0c1e07949a5934e8c1b0744435886d1292252c430887503ca18349a7535181da247e02f858c87bf21941ef88a3923e228a9a7c0b105c60a029a6c0b705114d2e4398860a693077c3b0834ea68f077c3b2834e917723c445d5345a64621820f5c1d103d54d0e334862ea68311c4013533f815e0322227c43f0a92113a431c863127222841ee533d8b4e163299dc6b50dc506b60d781ad004d4ce60308216a66f257449d533590ee204c97a53338c4a1c02407c80f001120464088008a663194c3714935926a252c487527f83b249fa264c4c90bb522164a4888490a705ec411c82310a524de2ea84d090331dec0a08819126d4cbe444893910ed07de0ec864d03ed4cb6329932b83b207da994c0630b194c9e033858c913f227c1ef532580c2084a981c65703e707640f9491d826a4c0a40ec81d12394c8e4a4886a922f0764023865903ed242e33386a290df245c3694813902621ba338c611103a242a275c44500c613ac3388478a6431adc35c85da910321ac4a4888083f3076432b876103f2003c1a7531f8ec21dfa98ec86d2637252c43a53118486076498d81f50c261854988531b80160034109861d05114c664228140a62f1aec144488b83b200340fc4815902a222a13fc0af053e0f7413f889f90e6227a98ac1d903f1211e22180470cb2118a40cc819108d4c4e0ec864d03e521ce4a48872910f21b44a58886a623084c987c01505114c362218027261712fc2685309a57e06e236ac6d501924c1e48d883391e220ca982c5a70ab522e6418893911714c0e3b0835083e307640f8530183b2011c32c81f49233246497fc93910c54bf636280bd0515241640989050c214bee05b92f98d820a2297bc5a50c054bd60ea805105c60812979c83925e3257442a52ef8cce1a82976c5d7099d03d62b788591282239a079c0f3002a03d2975c1df034206941a852e996022e7c0398daea5cf013433082049927324c3448cfaa5cb09c4134864d0d414b8e35082590c8e0b4a970c0bd0bb54b7e2b98571016a02e42ed52dd816e1aec14652db8f161ebc633c419182324fc4a088aa981b0c9c091482198223034634868718cd207e4a18945103e20844638851092215ac0bc52d99256231a298c5eb0b5614c430152d7986e31043428c3e990f038c9664c11990e304c3428c10990f1a243458c868d571d1c354c6ab0c261aa296ac74b06714b4e2f5853f0b4a1632968c22704363cf2967c5eb0a2612ec27752cd833e071a956c5ed255944e60e981d103aa44e2752c6c10e053a8e7518ea50b194b2e3618288a5934b0c37f47c38f8a1f0c31744b18352009a255c4b10aea12aa963c1d90cb207e2962c0d125814b0e35f86bd0bb54b065a380d516a54afe0d081a3004d4af62d78190a57723d434ac95111b51a4e34a860b0d254ae60d480bea56f254447a52b5898613d2959c1d903b609ba958c5ef0b1a1f942ed48d39042234a2b3c56d0ace1f72957c5ed08de12ec28884eea55b11bc27952ab8f821fd2954c5eb0a461802953c4bb09993c867918f1b06ae3c82952c7c10eca0d42951cf431ea208ac7aa52a18d820a32383c61f0c4a1d9438187f88e0b1c1c30e8704a53f05ec94ec85512ba212294dc79d08114a662f4819b0f76070c94bc7dd0793217447e896483270a1414481a50d861b142ed418b832615e40c543bf877e02ec14543c7879217641e352958c921a82949c1ab03914a4604f84aca51f28d4518862ea51b168c1c787aca517178c2c885dd0bf14a260cf81c8a50f2e7c6d083871afd4a160ab81c0a507178c285859d0bf94a062ce85f4a4ff010c0fc527d826a0d3a93dc1d103cd) (ReplayFast.packedGroup 6 0xa32143c1dd050d0a2e0ee828a8513077414444f18bda13c2276c5ed09d913ce2f684f289eb17b427a47f98bde1fe23f8c5ef0fe11fd62f787f486a3077c1a8435383be0d4a1a7c1df069d0d2e0ef834a869b077c1a6527d83be49f20e6c5f10399071e2f881c6839317c40e441cb8be2072a3f9c5ef0fe51fde2f787f6918f16ac46341cf87f6073a306c1db0c194bf60ee92fca6230aec98852a98b564aa2a72c027272e05640c654e381521aa47aa52eda5da06caa70c041099d537e1e981b6a51317c494454dd827606caa6dc1bf0b861372a6cc01702994a062ce85e302f6500494054d78b3a214c94554d589761342429c85311fd534ea1987aca7b317bc20093d8a9a319243be94cf8c3e1a8aa66c15306c14de63cd9378a97f052c0d9448f8d16123aa46c6a92461503644c8856a76f17c49db48c78bd6148c30148c5a91a2312428c8e112ad155e2f5940c891f14fc03b85a3072e52fc2b6856902f6213c428892b11fa231c4a2848f0f6211243b48556a99724ac2b488c70921532606f80e3004d52562d1839700ee1a2ca4a54c782b64a4a2fcc5e30bf153162c484aea973166ca5c54c38f724ddaa60c3790fa551a60a89468a97f14fc2d183970d1652f43d7856b1286251449588fd118e21442478173089204ec2ac54bd8b460e5c03b868b297705ec9ad87aea973253c3e954b7927a1ea2a5ac5e902a20702a59cc11082552c69b58418a95f04ec2ad48558ac62152a56d36b082552ae4538416a953250446254a7a8ee05ea426c84d128222ac20a5495a92a05eaa52c15b01360632a26c5e70f765132a51c7af1276256e4ae85e712b61f72444c939111152869b887aea93f1eec9d2537da6fa158c2b09296a7b71c8426d86c927b552762cd87bb26f9526e1c694998f1e1eba9aec5f108024d722a6c5390a99525ea3c841aa89717a4a2548558bd2106445388ab12ba250442a893f038252562b687aea9270e4c20c4cf98d0e1a2c67c549188ce1242a47c8cb107152364a08926a8db21544ae893b0f5d51763c583930bd205442d1946d28b9205e00488f1102d4e862f493a0a5f3077497c548b82a205daa44c4bf0bb5521e038817aa6bf17bc9af548584823d02a41c18b031a057c1d152858bd24a129fac46f27e952062548589031951be3d786eb28de250a470c8fd11c151fe354912a908322cc4204f4980c603c279fcf731e7e08847a448cb92ba232a98bc5e70f1651fa0bec1dd262d05ce0be856302e551fe37687270fc251f69d58922a8f7223c453547982ee51de9ff88aaa7cf14fc9f353618a7e4d82a3ac8ff28e722c420d547188aa1352a37c727125324ac49452fb8f3a4bec9f452a3a32a0904951546d92ba229c49d884908321ebc11f817aa8d707f41b052ad8a364ab243fc92b10fd51a63dc878b252d4dbe2f4936e929f1eb41bcc379129d4db60a8841526da4e329f0c5e9060203449f08416a8cf4e3c45452fb8f820ff40d592fb039d4a5e2f39296a8b7168ca2d5465a87e1eb29cfc5e7273d073e2f881670356073aa31c685092151862c4858706f5517e25d85daa847178c2ef87b52845517642a895b038217143ee47db8bc21f6aa2dc17728b34d6c3d6437992a224f21bbc3770b160de23edc7b50f1614e42ca87730fb5515e0a89380a8ab1ff421a5411a8221ea294bd2970381514e0a4815f0b52063aa28c5390ee6153a9d1c5f12745513e1eb8414a6bf0ff49af544d8f164e7aa25c1c128934db420c544789ce03caa22d36b082d508604d92bc91b717ac40094208fb7153c46d88e112a223f449e895f12ae1ea43ed94438e1a1f3aa20d2bf036550fe34a893ca87b02340408026a8770cbc21d54398f164e1a9bbc5e30b36177c9bb53058a7e4c1244cc9511131223e4ae888ea86f24f43d64605833e17c40ad85ad2512181421081b6a86b178c49d893f128a25744a088fd10aa23dc42881c50bfa040c0bd5337a66e223a9dcd3b9031550ce9d5893a91cb2574472856ea8631e5c3cd862ea85f17bc9f883f90b161fca9cdd39b27c550b69d88418a85717149d253af8ed21eb2300c5eb0a5e16ac300539b90aa0f5c9cd48b1916622c29d4c8a7109210540bb83d3275123ee47d83d7275d50a64b188d192562342a13c07302f54ff62f493fca84b178c3c787bb28471f749d685f8a84314d430352fba5f60f32949c5f107fe4a4aa0fc59f283b1a143d753bf8bce4efaa0dc3ef07ce10c29ddc19f277517d62cc85050be94abe07392aea833150c2ed5417807a0204a0ad2bf036d504e0398f1ea82315a4248540f8f6a4e92a06c5290c01502e0398174a80f17c4a0353fd8f6a4ff494254098b06162ca03c3f125254f1e45388af12ba23f442a88fb278e07029d0d3a102a223fc0e0885f9166217aa02c52b0c05500e1ae889192822242a00c8f727ff250442653fd87924e929fdc145004d4dbe9b781c0a75f4ebc20a53f992a2253c3ea53f7914e22bc4ae88fd10aa23ec0e085b90bf14e769ce93a4a6d74dac4ad53f58dfa13b29f9c5ef07f207242ec87f2a7df054c9f753f18bde0fe494453bda77a21529f7c59d0bc6066c9e781c0a7db139c38153eb8f7e1ef4317485d90ba4ebc20b53e98bde1f041ff87f88ab714fc2ad53e788a6155a9f2c5170976133a9f1c15727194f86457937303854f7e32386e2a7bb)) (q (ReplayFast.packedGroup 6 0x11bc27655db810e57660ae818cabaf4f4c2fd55d58136062aae9c52d09a157462eb84d0ab9f034c0e155cd81ca009aae5c4bb028e4f9426886db08c5548ea91854eab934f9425d95c788c6194426855c580c2085aae1c7a721e15706345949aa54f1454953486f91d621baa08c0750d165042adfc099031556f60ad93b7190e4e5aaddc4e102021c9aadcc3470ecd54d6a5488c32a6956de2249524ab6b446c8588221213d56ce2c58190ab63056c0c855af8ad61372ad6c0d9037d53960ae94e4ab571bac27084df0ad656a62e181beab4f016c13555a588921da49ea55a388020722ad0c4532695567e46889630fc14a660699298ab3b51942a7559b90a21f3aaccc5e702a61e5445f89650fc5557eaaf8962ab2f136cacad4290fc5564e0a880d302ea56469ff954eab1f03ac966558d8a5e16ac301558b88ce034cac3954ea6ff4dfc2a7558982ce4b32ac3d4a90921552e2d087690aba1124249954b091956162ea84d2ab071e7420087f8a75f4ebc2ad558180ae028aabfc7b52ae31e2cab8557d82a2034c4a4557b87fe55e63e087f2aaef234442d40ab80be02aaabac7b50fc555ce2b687acaae31bac3f1556f897a18baab6c8cb275655ae26d95698b821f8aab3c5c50fb9559697893ab285750ac94246098b4a1822ab1c62f2ac3130437b84ecaabf234426f552d8f161ed446088bf12c2254c4a2952caabb1ed4aadc78b0fc5556606881c507921f72aabd3a528664a32aaad53d26b65262aa9c03d0145554605b92f8aa9f21644678948aa9b209c2ed554b8ad61e9c0bd5549a8621fc2aa3c6c90e4955163dd95438f161f72aa0c769295d52661c79498aa7f12fc267553d82a60e3c0bd553b8f16508aa9cc8e7121d54de2e084dcaa6b1dcca99c685282149b63b9878124d954c632786e2aa5f4bc4a8452d182d24b42a96c7e30f521f3c372867b0d921d3aa95d37303894fee19681270106023c9fd52bb8bba1dcc94592bb0a954fee25d93e5257e134409181b30db603849fd8462aa534eb42fc5527a5e20712a92c54d2a471a5447a85f8aa4307ec136551f89c250a43ef551d8a9a1a5447a85f6aa37067c0d948d391a624b2a31c46728c554660b08026aa2f1e2ca8ac7b50fb9544e2bc92ccaa2301ac0ba550fa87e152aa1bc4bb09d91e1637784e08f031e1430b8780a703165c3b985e10a9e4e0434a856d286d54363dd9296aa17170c26e5509819a06faa83c63924f554162ee87732a0717dc95d854eaa03058409c54ffa5861c0aa7ec3b30b8d53ee40b88e8a9f31e743f9537fa6fe05d2a34d4690f5153de46193db284a1124a7ac7690ab953ce406935ea9e3203c42254db8ee64a32a5cd4b902f54b1e02392c6a9734ffc9fb549da6e217f2a34c5690915509634287b0a7ef23dc2fe53f5a5e223cc2fe53dba952230c342848b0ad21eba9e3c4bb09dd4e2637687e0a6a71b24268534f8f6a4efa413c4bf004d20464338833019504f6016813d00f22044413534b88de129a987c05d09dd4c3601e80410ab14b9e0b492e380ba1632968c163004d25762f293da92a30114986494ba5c61aa24a4c5e529b525062ef94b8927f178c9fb49398bc64f1a40fc5a1103d09fe0ea827e8e0f1d8c383419383ba064a498c19b28d124ae0cd949c92431e54a3549158bba4e22489c59b2849242628d93f483cf19140f3490783ba4d4a481c1d3269d2406164934a91fb077498748f1844a4b42459c22d25cd070e2f481c28bfb178c2fe434383ae0d0a1a2c1d7068908160e982048407074c101428183aa0a02141c1d50505113621f844c88a310fc22841e583a2079226ec5e509b9153e29c854e8a9714e42a545fb8bc617ea3eec5e70fb906fe2f481be838b17a40e247df8bce1f7a3f1c5e70fc5138e2f284e289c3179427044db8bca136a26fc5e509bd07a60e881e883c707440f1489d9166227245fc8fd117d20fe47e883e919323f44644829927220a2473c94b11cd20464a58810916f252c45b483d925620f2460c941118104be4a0812e9187250449f475b92a21d6a452c951118521ee4a8887a8d67257435945c792ba171a44bc95d112d21f64ae887c9037229440d48ef914a2482476c8a51225235e45288d6917b229445e483791e220da415c8f1105523ae4a488ea88db2524236480f9292203a3adc9310eb51ace48a86b28c23241c30848eb92021842474c9090c21239e48186108b8f23b42e348c391de171a2b7c8e90add2306473856e917f23ac2b7446d917e11b2421c8c108d9206e461846c825f210c097400990360022a77c78b29db1eec0cd9296840f074c10345f58bc617d20e0c5e9038117de2f185f6a9d700741a853e78b4e4f9aa74c19f02b607223f0c5e70fc14a363c7928ca6f317bc9bc54058bd65012a52c5af29494d962f89364a7a3077c9e853638a7e4d8a99cc1db267121d60ea8874a69b07749a6532583b64c92643c5f1190d4b362f892cca5bb077496e54e78ce63a92965c1dd25954aae2f792aaa56b17b495a52a583be4a92950c1dd2541118e22184628ecf150c3b343bf83ba0efa09cc545027107d60ec81f4842b076c10a421783b6085a142c1dd0509181e2f586068c0717ac301421383b6084a108c1db0421083e0ed820e8abb14fc2ae45598a7e1562277c5ed09dd18262f5860888f3111423c428d83ba) (q (ReplayFast.packedGroup 6 0x66cb5b84672cea5914b5dc0d91a395916b2281beaceb1bbc68e5673873235fc4899669073259cc6bc5669833e06d42159668ace7244c1cf8399070630c45c793ef1ae259cc95487ff1b0624c46c056738b2a59cc3ff88011b0636046be87b50f161f74a1996baace7500ca2b53ef834a0f9c0da4913922659cc1cc93ef18620e641cf93ef1af204ec1c18d7b171e500cb6253ef873e59d4b3983992d1204ec1c196df27de5b0c6e053ef8f1e0e7c1c196791b9e364c9f78ba0adbf30ecb6d8c42a8af1e0489b491392261ffc1cf93950b1e59ccb44813b07320e0ca2b8c431b2636045d0819b279f055c9e79284a8af244c3ff839f0c0e59ccb3a813b07320e0c29593950b1e4aa4b359456ab27119cac95457adbe17843b9854f0d2a24f43d892d728ae2e543428b9cadbf35e45cc8da91b86587457d56d98bc21dcc9c5d38b0a9d5b5607b851f01d959ce1cf89132daa5a24b6383f9033e072c9f88161029a010cb3982852cea04ec1cc83832d165b6466f96db19ad5b661cc839f2d12244cb3a819f07f2072c9f88161029a010cb3996c7050a5b54b45878102760e0c0b5842b2db15b766e096db8f1e59e2b6cd6d91af21dcc93156d98f1e59e46c58d172daf09dc8e8568b9b265a2c67356d588525b22b45c3f92d16347ab69c28502d55a6e97f8830aceb0e646bf96891b22244c1cf813b07062e7c6e2967502a6165c9f885792d9210ac0bb939527fe59546e6568b84ee452c8d982a71f9159d6b5b8b9f1b8a31040cd93ef1b9a1ffc30392a92cea21640e05675973e165c9ff81790a564ba2b39c31d07d64b7616692dd05a9244eb44813b073e0e641c189132ce559be34f85330955244e48983992d120e7c09d83832cde371c6c996750b2a14e46ee8d811742179ca4f815312c2230c9ff88c10f5e05e424088c71b6159d63c7878b1c0559be09d839f07320e0cb37878b2cf25a2cb3a85a3173159d61c1813b2cde1e2cb3c8d792cea2e62b47c8db0a625a6ab45c38302761e2cb3c968a92270e64b44839f02760e0cb5a89131ae21e3c6c996772d175a246c5491387320e7c09d83832d6a244c6e38dcf0a72178c2ee8d810f1e5a3c0a98ddd0f76527cb53895f12c213dc34a88c327fe23042a687af02f21204224867b00d612ac6d8491387320e7c09d96b5070659bc3c596d30bbe5a2c6bc838302760e641cf96b52cde5b4c2ef8912ada71e2c6bd949f12c2230c3d696d18ee637020b5c16b2da65b448d882b11f855b4e14882a7054a3f1ab68c29905363f5a0b5c16b22b23eac14f914482d705ac7d482ab229105ae14a82931f5d04c6098816aa9b3002ca6c56cf80865b3632b9314ad97346c6c7827719c55b260cf81b6ad8f003400e814cad8b1774a2b56c3973235e461d93ef1b155ad62cd96b4ad8305449e794b4ad7f1f84b5ed4330f5d5aee3d786851ae9564e0399592ad7316dc2fc56b782ae054c5ad56b58b2a168c5f556b38cd619a42c656b18bba153a5f7cbef0b3a39c2b57c511099d5ab61828724ad57177428596a6ad531e54b53d6590bed5a962ee959cad47054c0bb56a1826a0532b4fd0f9084a4412b4ec78b2cf15a6e6e186851b515a663429498ad2f21449b354d38f6a534c3ee5695a7a617dab49c7ad2d234dc42fb568fad162e82b46c78b0f1e37eab45c7732b395a261f39687834a06dab42c5a311864ffc3d7856d02ed4b2e1e592cb078d5a0e0068288ad030544625567f8f2a054c0bb884925e2223c9d581c506c20ba43f1567d8b7216dc94b5673973e36446bf8ddb1b8a054ca4f85972ce559ee2159394912b22544b356798b2a59de3b985e12b3959d60a9949f2ce725849ff8176ace3054ca2d566f9b9216543b985e12b3a59b63c78d82acd714a43035669a72a10742bc81c8accf50cca4f54039afe1dcc6c0531b8f2a500c4b04883a636220ab32cf7b1e12041c80e566388de146c25756618a1617eab2fc157127e1052b2ec09f073a057c95e41218a4e0482b2dc1a52c054d8e22d814b26c559664ad88f2acaf4ef4b14565591ee4a2ab29c7730f5959463368216ac9f1bb4b1194b4ac9b54f494e93e2ac9700340515649860a1bb43935647860a044a998c6bb26615916abb84e0ac871ed4aab56418f761f72a43c397290d58feab288f2ac7b1454278563b888e176ab1cc7b50ee6555ab1bc4bb1211536ea6d9635a6e24a2ab19c449099d58c60688cd2ac5f23fc4208112ac5b1e54a11562b88ce035427056298bba17dab13c6fd09d958969de928aac470f243f05621860a587e0688112ac3b01cc3429554ac3703440e25619a7d61fc2b0bc19b2c2b23cc9789284ac271b1405e8288ac23066c0e1560f912622449b9960d92c250aab05c19b0f764df2b04c78b0f59581e0388397250122ee47488bb089958160069308ac071f041e555fb80e257ec1cb89452c034d640bd55ff8f6a1e2c3e787a90e1a1f8aafed28b11ee230c3d6856d29ad57ee1cb86870f6156a606995a909bd57e606981beabef07d40058212abeb22f443455f388f21632af8c15729d950fea1f87a8abdf1ee42e355e1918652a446087af0922053c1c195e0abdb22fc4a255afab5e06fa94ac649252a57ae30f877e913b22744ac55e9897e134aaf3c85f128d57969e985f88ebf1d7c3bf55e38f821fe2af0c06b0321577e0af8190abbb) (ReplayFast.packedGroup 6 0x216c46887c90b76230423386711b551f2627b84df09ba1bbc2338dcb0a6636aa383d6e50e0d1d4e09282670ea515be26e88d10add1c1ea6484b1adca07340e5816509611b9e0d181a101eb023c0418026801303d40048dc11b9a373c3b98781226e109488840cf8f721f4a004d635073216740048d7f1bb2033c095d62d1bb5033eb1a8399001235fc6e28913019e10ac21787fd1ba604ac2858505160236bc04e8670825717742ce85f711e64bc40954699ac363472095d6e318824f8c9f78d90819f04ac00480cf160237141cc8d7f2c6a1674489951b188258a447992f127c636441f983e72ddd19c62938126825700240678b01065213dc0958dd30a0a04846d7412b89ee0ca45188a35025636bc27c8dbb09731bf425d875309da1a6434e85872c3104ae27b83290243027409340cf8bde0024067850b0a0e14046e98daf2c6e36ea067d635001237141cc8d7f02a61674489962911e64bc40678d1d2c36048462084292dc5048618290e0819f58d40048dc5073235fc0a983830b3a58a41cf88f325e203e42ee928125d201ac5188a351ba60cac34f80cf0df23474b0d8c4127e250bcb7b845527d5033e6e985250ea5013e28d86fd0ea5002606783832c6a00241cc8d8102a61e3c51b8a3b0a723afc2ce85e304325bc494594d70eda1dd447988f700d6232c47288c327fe013ca4c941d02ee19f46d8813f02562c0c03c813d06522094475846d09721b9c27f84df019a0482095c009019e4a2c75f88f325e2244c0958c432dc610ac1f58ce7061e10a4870412bac6a0e646c081532c36347a067c0090bba3afcb1a859d07320e0c3b996f125164aecafe88f311ea23dc224806b25e2232c9d5938f118650943d695ff0f6235d42b48d830cf612acb7b84f727e230c42938af12afa14446bb4009ac6a16746e385df0bf258d41cc8d7902a61e3c6e38a1f14363afc2ce85e30706086447988f711f2223c46193ff1252507494694991b521dac3b8867d02f605dc01680cf096616ec4728465009e00246da846d10861444276882511ce1b9403c86cb1a2e142cb564009809e00b40a98a1f143612d425b8671001204b41ae40cfac6a167475f8a1b143e371c1cc8d790f1e054c47988f5070623dc461941d251a1dac3b894990cfa4ffc489817b02ee00b49d588cb0bbe1c2c2f182192e2a23ac47488e7104a2114b8b88e5009e210c03c84d72afe13fc6e485ef019e04ac3dc8d8b07e6050409483e72cb61c1c1a7412ba71e5c143ea40cf8f921c3445284df0256033c40b5717805a14f40a057159226371c9c785df0f6e1b2c3ea971387a606eab82c3d3114a06540da4ebfac6a16741cc97051af25c4c47b88c31d7e5262b89cdc70bbe58d4b88c59d0bf13afeb828dc30656371c2ef9635073235e40a9878f0b3a0e0c75f8da90bf2508c47b8dc927fe1ff40bd806b21c23e9c083950115f55c3e30b834c9d7f5c146e38dc30bbe58d41cc8d7902a61e3c2ce85e3070617e447988f727fe05ec039848109122bec472852d1d7d5c16b1a859d070608642ee928b11ea23dc34a88c32e0a1dcc3d6854b0a9e1ec42b6878d027e5c3c241848725015c3e31b970d8d1e5c1e48788b708995c1694588f7118623cc9d592f10a7258d42ce85e307320e0c6c08dd50f1e054ca4c88e52e1a5c1c2bb85792e0a310c9f1942b1b263774b85c7c107e61ff43f9570788ca19ec2ee97071b6211f4b85570d9baa1774b8685251b615c3627b970b89024a02b84c0e702455c1e257806b29ad5c16a0393f11b265c0ea4f8ddcae031a3cb7fc8ed10d158d607a839f07320e0c5cf8b9b17322e3c5d096b50f1e1dccb1a87aca55f17d428584ff172a2a7c9578b96adfb1eecb5356fb8356072ab7ccdcb0f1e4e246e856f78af2162425656f5ac4a4a12b79c2a922955bc6b1a928caa43054c9ff889102f60d840359520addf0ca421b566f813a59baa91c5dd2a455bb6afa844caa0314cc09341a7834e5402b75c3f103955ba60b09406adcf1eb41bc87d6adcb058494456e3833e06d2b70c68f122301e44158910adbf069c2ed545b8ed2516ab62c15302a230c2b40c1532d0154660b29518ad8716542cf8bd2ace71ffcb394e619cc21bbc6ad5673a72a4fce2bb857927e557b6af687aeacd30fe43f954658ee65192b1ccdd70d0a36caa86c8c30f5d236e2d180732a7903d61cf89132ce6236ca8696390f0203d421581ba81eb165429c878f2cd20e0c30392a92d8617a40ab91370ee636c42898dbd27c6119c07a56c3a552181c2ca85390f1e310c5a48c370ee6054cb35851325ae30e43d885e508ce57b2a32d4650a9558e69f787811b261dccb1c968f8ffe44dab1ccd93172258e46ca550dace6236c48993ef073e54346c58b992d1e168ca4c893b2756527c6e487ff2c9b14ac303550d922659a461d88db2ce6244c9f7839f2a1a10ac3ff8dc7036a0654b268b9912623722b26d3fd1c3954369548da9272a163c46d967312264fbc1cf8afb1b162e64039964c91b737141cf89132cd259ccb5b93ef1b2231040cd88db2a1a181a46dc91327de0e7cb398d912cd231040cd96b711b654363ff8ddb0f2a543246dc39f122659cc5cf859727de3644b34838325525b1446d851f2d8636eab62cc41173e5adc974929f27c55b0e1cf89132ce6374c9548daf27de364427b96691882)))) (q (q (ReplayFast.packedGroup 6 0x169c5038a090b364d8409d875327fe23dc94084f70bf91a661f0842f084a11b4029812b00120e0c44490d51d6e1e3c34c93e32632055c2cd8db11b0e177c2fc88f727fe3afc3a948a591864ffc45253cf8f1e4c649d7ceb71b614c662cd8505293a507275bc5a727ce4d843b4813b102d0d7e0e981d706bd222609583e1085e10ac212846d00a60e7c1c181570f1e166c86a869927c607045c881950b7217e4479888f27560d74a15833b2c062e8a34cc59b10b24bc446188f30f5e1c7c2fe43e188da014c095859b073e0e641f08d7d0ffa3604a9d8d8287c3166c3c783e1173a1ff45d0942317450f860ab859b07060f846ea85df0bf223cc47b92f127fe4f8c3a98ebf1b1d0f860ab878f0856166c1c1840d0ffa1a646ee960f2be25a7c1ae8d9327de0f8409d88a1102e4f3c4448759032e0d1234cc1570b36177c2fc88f311ee4bc49d593ff27c6503c3a98ebf1b2904ae2368053073e0e645cf8d7f0b3a1a6475b8dd30ffa04ac6ec4eb788da014c1cf8b9f073206f4b40931916023adc941531988da014c1cf8b9f0b3a0e640de96811afe00241c193190bfa23cc47b92f127fe4f8c0bb8ebf1b214c6627b84ff0a0a36ec6d7846f0b4e027422984a88d33444c2368053073e2e7c1c183990d3235fc98c813b083a06ea98cc59d279d3ae62ef85f68d331a642368053073e2e7c2ce83991afe0e0c2e2819b1b220f9cb7793ef07e604ec68e967f1bb51a662368053073e2e7c1cc81bd2d0200241c18b011d721a642d3859d10b24ffc0bb813b26c13ae60de8eb8a5034d8c2d3845326c254fc0a28027011611c425450b789ee142c28385011ba636bc6dd8ebd8d3e169cad04eb79d6e23ca75ccb0118822e7c6d792e90b4205ec4248eb7a5e21a6250fc1df03ba0f1c50548e790b6234442c85e901a6119c46085bb09b91d4e2d1817688db00242d2839f07320e0c9ca87ff1002239c3a98b9d1ba637546eb81530b461ed4a07846d2aad1d4e1c18399073e00242d293950ffe200447387531bb62e8c2d28a1f280a2c1250fc5a32c3a206e4638db28ea70e0c1cc839f001216949ca87ff1002239c21784250f2a287c6ec881b1d6e1d4c68e4eb78b4a59ecb644a1f80124bdc1c1839f0b4a4e543ff88010732239c2898a1e9d67168cb0e4a1fa5ee13dc75988c7143d22962d188a525193ace3ca941f1276232c9d5940f1b7a1bac233956a9477170426d4a1f8f2a16946d88b951b4e054c2d186eb2afe01bc236c9610ed24ffc23648e7971e35fc6c08d7d1b061e2c50f88e71aed287e2d185a525ee13dc28f851915e235d40398685283e207c4a1813b25b21564224849291cf1e2cabf89611186231ca0f8d74914b55040bb481ba80a2c0240bc78f2ce11d4e3a9830521a91f26327877e8ea72e746eb8c3f02a61ed4aac405380a63462236d4af02ed116e3bf86550ab1025e3c785a327c6066c42c93cf118604ec9d7406f8f6a01563d694330fc5014e1cf8b9b073235ec0a98dcd0f1e168c004838300a62bf402a806f1b56025c22d884902ee04ec122445ba5e2223c9d5961b06c230f416f83f907e2374440b87e2812f01542118a3a80df0154211805315fa0e7c5cd83991af6054c6e6878f0b460e0c039953d1092213c978888f275620f4b0d8361187a0fe41f88dd1102e179c3f182df05d23acc78f811311ca099c23e90d880ab014c57e839f17360e646bd81531b9a1e3c2d18eb91d7a01546d580732a7a3c9c424826104a2099c47290d5215e442c23382df05ba11f46db910f204a139c884405580a62bf41cf8b9b073235ec0a98dcd0f1e168c5148a2500120e0c02a96e500de4a240cf951b26c6059409d802702ee02dc42481b72186223c214836105ae4352037c4b1204a073422d80972dee3c9c131810121a9015623d8ebd1d722bf40a98a270a8e30f4068961b204a216407993ff1122230426b817702f60d841ae8055025a01bc100846d263109162d3936080a71f243a988e706520e7c5cd83991af6054c6e6878f0b46289c5148a250706086438390d51d723af461e88a506c242bc449824504a609449b988bf213a442c79381c500a600bc31c81e90cbe120406c881b10d1229616f82dd221e409427388a48f93239c194839f17360e646bd81531b9a1e3c2d1841d0f91205e6c687b91b9d1d4e4738329073e2e6c1cc8d7b1b9a3adc2128a1f187a0fe41f88dd11b1a1eec3a980e3083a28a451294148ea737443c785a30706049412d8267013a54846d58961102e1f8c37287529d6f239c5148a250e0e30f450fca1f073e2e6c1cc8d7b02a637343c785a307063adc0bb884925e2223c0e282dd06c13ade1c1839f17360e646bd8dcd0b460ca475b8ebf82764fba75bc1531b1a4f8c42c93ff02f601ac0934a1f86520e7c5cd8dcd073235ec0938a1f21ad28ee21290e0943f3acc75b81530f1e168c0358267013a54f486c8dab1092244e23e88e491cf023c194839f17360e646bd88e71b9923a616e90b691cf003400581530f1e168c1c1811d024e03344738c3d01ee147429081c51b56372c42c86852a19239e08e80cd024e1e3c2d1838301ce22966db84f70a5a149c6e58dab0dde1a1423384e12a1a233a421c14b0375205eb7c94330b465a646e547c994522894a0a81b7190e020c0ca8c3d023a049c2f480cd01ca06fc6db8d1910b2) (q (ReplayFast.packedGroup 6 0x1b949d5938f293e1f3c5c886c903560f2c3a7869d0ebd12e6072839f090212343fe8ba317421ed423680530bbe0e645c78b9f0f1e166cb5341259322263c27b93e7172a141c27c8a9f172e1c1c073808f024912361cf80e5173a04ac1cf80e516920e645c78b9f0f1e11b402980090706205c5d0448182560e7c0728b491d7a2e8c1fc846d00a62e842ef8b9f07322e3c3c7859b1322263c0048383102e2e74195848d0d3a12e42fb88f311ee232c46187ad0ed21d3432884808e9b1d343aa86e50dfa2e5c5bb852d0a4a2a7cb158b94902f177c2cd881711ee230c3d6941f0ed24f9c5ca4ebd873e03945cf8ba107322e3c3c787b52cb203941cf8ba108da014c2ef8b9f1227166c2fc4817a55e17da2f1c5b50bed1236246856f8fea1fdc3cd93ea891b1bd437c943127d659a2240d3f10af24f52072c46d00a61674095800907320e0c0728443090235fc5038c31102e2bc475e85fd11e623dc9d593ff0ade053c489448181ca1124221846d00a61674095800907320e0c2408c41135a178c55d8329275e23dc46194a92932114c61b92d70a5a4fec0938c3900d6119c27c848ca75f04ac221846d00a6002422993af0bbe310a9d7cc37135a17dc2fa84f709f230fc9fd8c38a16f1a7cb31448182a60024072844308da014c2ce8383090228c440b8b01216e17f447b93ff1227244c0bb4817833e52fc6438816922704eca8d48178e0e1074a0a448180120394240815308da014c2ce8383114a23dc2fc951b027605dc48985df275d12060cf85790aa64a2420e81b481cb11b4029812b00120e641c180e50902178e620942b18611206004846d00a603941c1819f0bc612042bc942f2511178e004846d00a603942ce8399070635fc75e85fd11e623dc9d593ff0ade15e40a793d70ab115be9f894071b0655146b8448182a616742ac93d502761da40bb881727fe42dc9fb40e5825611b4029800907320e0c24093d50ed203945788b0115761e3c0cf81b707a60f9c581856f15e50396004848127aa15640a5846d00a604ac29f839f07320ca4072814f0b0a178cb6481310106017c08e54af8c365276316877e9de31864315877e8bc71da409d838307a610741f383eb03625b3c2f181cb01be064ca4e8ef10f1e28245038706a93b28d451887069de316741c187ad127625149d593d326b205e4035812709ee17dc2ef8d811b265a2cb8140e5801212049ea8769025611b40298399070603941e9841d07ce4a242f1cc4318663104779856f8f722502072c399001204aca648153065212049ea87690ab2052c09d846d00a616741c1856f0f1e4a344a293d326b205e4035949d136226b4a0a80e50ce230da2b7ca35146231046439414890304ac2bc8481293a3102240c399001204ac2bc94c90b4e11b4029859d0bc60e0c2b78abb15ee4a240cf93f1280e107421281b5160a2bcc09d949f090225822b7c78f02a600242d3857908da014c2ce812b0bc60e0c19494af293a26c44d68ef1108650540db8083034a30cc07288f311ee4eac461949f251a5264622876925ae15743fe813b090103962f1811d024e033407284f7187217dc23385b30b6a15ba778c78f0b3a178c1c183d308560f9c6218c330bbe1ee44a087690aba04ec24088f712a617dc3ea84f70d921352240c78f02a6230c9ff949902f2121c2408ef111815326a4e8c30a95f169c2bc8c37293b4a240cf942f883a06da489c78f02a616742f1884927fe208c47b89470bf217f4a4c85b312253af627b850b0a0e14046be8d751d7a35daa15d4251d6e30daa12c59d0a0e01cc2fe94012a795076a9c868ea7b7076c0ec826ca79f010c2ae4ef398821e3c6184a378086011c2ac46998c2a1c0a1f0c2170f3619cc3fc412b88da014c2f180090a8e0e0c095859b0d321e3c0ab8a370bbe0f847798ebf0bf228fca0e4ef387c211b4029812b0d320e7c75f8ba287c30f841cf8ef3173a11b40298a370bbe04ac34c878f0b3600241c185f9263223dc5ca88c30f5a4d863b493e69de700242a3846d00a6178c095859b0d321e3c0ab8383146e177c2fc88f727fe05ec47992f1111e0d7c220875287c311b40298a370bbe04ac34c83e100120e7c1c1832b0b363bcc25c93610bf112e64c7899109722e5c27c8501172a2a7c229966e9de7055c3c7859b0bc617dc47988f71196230c3d6876927ce4d844c78991172a12e45cb8467118216ec77984dd0a5a034c54f53618f1e055c479888f06be23dc9ff92f10b36178c2a393da8973145425c4a3788da014c0958699073e2e8451c8a3d0b36178c0048383279e37549b08db1146e17f427b84f90a0e36f49fd8b02946f28dc0ab878f0a8e507647988f725e24ffc9edc753088205ea9b0c383001204ac34c839f1d6e2e8275fc1570f1e166cb3e8889ac7e17e2220c02d296a07142df8199032e012c4608141088253c234cc12b037a11b40298009073e0e641c18b8f2d8a1a644448d748d3311b4029839f07322e3c0de96c50256166c34c88f70bf2177c6c04699873e0e645c7846d00a6166c004838327fe1d4c0bd813b00d601cc5788329024e166c27b852d29ee35f21f0c46d00a604ac2cd8009073e0e641c183e10d322e3c75f8d752503141434285fd11ee230c9ed9685284a112409d94f49d7f0e640de839f0d322e3cb62846d00a604ac00483831113) (ReplayFast.packedGroup 6 0x10ca9b3c79b0f2e4fac9e087f4a67b14fc99e44db89f2119c26d4565a5e217a43dc938d033615942e3494f8f16253c9b3579b80ba125423c57998356071ab23c0732c8d5e5e221862b0c325e12bcac32305a95dae1f5976a93c75dfc1f581bb2d0e278abc9c0f702455e46510877314795e3e31086190d4e14cc351578d81321a92bbfc6270c325df4371938b8886111c29684ce93c7278c09d84432bfe189c31586210c3228345108a3d07b21ee42f0928f0ee616549c55695ad2a255ab6cc5912db1278e4f1832307d6110c9f296c92efd580e1f381a507e6580abc5c95f271e1f3abc4c95f271e4d9a8a0c5a527a91c062238627088a188428f87009ee71dcc93a4f3f9ee63cfc116823922815e1e221862b0c3216a4bc2c77f27a95e0e29584ceaf031f1c2ed4a7d8b26167c53e559b8ee6566abbfc0130c4e008430c801b051a03dc166811d01324caabbec443088e134abbdc6190c56189c310928e8e031c0427657798a4e133abbbc70109e95dd612b81f4aee7267c3428996aee346a454886f113fd46a637786eb14093dce7b991a9043e4612536ca6d15055d7e2ee96a68a6714ccbb248f18e9a5d7c478913f04623d1ab7bc443088a16bc25655c5adee4af2ad0d5c52b415dbe3ee976d8ada0702bb5c32308755da60f094c9056655f21e1c3c30bb54a462d78443088a1a7c94857678bde1504222975d8f3a5d72affc5a92bfd5d962218445013616bc25457639faa3f9c14b8fc4aec3111c2229626aebf1d347aa915d043e4652aa0c50b2a815d760af858caa7354e40e0575b872a1d4a462c4fb29222314394559b8bc2566c2a7534b8a364d2abacc55508c51f5e18797568fa31f442db87d6aeaf1b3c39255058b36541204bc38f012d5d562db85c52741599e2d196672931280e65d8cb90ee632f2500ca01140618ba67fccff0de2342aafbc66d04861934afb4ec99c8e1bc471d4ea3850a0a1c0068ea29d4f035463a4e979d923a8474b82b31d4d5bfe0ef81dd079d3bbe363862e9167074c459468dadfe1a32765c41926d61f82751c61503e9160ea3a928a8b033b2c2c085830b0a15cc7778ea2aea719b410857518eb20d12ba7c01505113bb6336836704213b3e326825f007e07d2764cec9056a0ac4776482b80f220ac4334ec99d920adc7674eef856a3bba756c0d31d595d363ac812d06855d2e3578280a9770544a5d5749806607aaba3c6eb1aa55d163398210ae87018410757419a72034c572573f8d5a1b4ab9ec05b04255cee02d820eae73016c3368212ae6f03ec06055f18f2a57c2a7ec3b129f95cd62ef960aae67219c41980c0a6fb1ed49be57318bba582ab8ec04d2e395cbe30a828cae5b093402d972b8ce6084a103c04d040d5ca607c80f2ae4f17b42f78704ae4b1974347572380a20ba4b8e5721864a200ab8fc81304095c76331820486331ac418c571b8db218bab8cc7370e095c5e2fd85fd0b6a157c26e57158b2258a2b82c5010bf95c0e3ca85912845220602b80ee8633220418c56f98066078ab78c5ad2729497e0cd967c86b7481492f82db239d0d661ad856d06b15bbe11982391ea15b160bf8130818700d422688b901855ab6017927aad33019c03084eead231aec15f934c923318fc44189190da54fb632e86392e02220a397c6b50ce61cbc9f64883806649ea440c88305010c6e028866105ba0c6c4408204ad1722f4416567f8b5a5012b3ec0d30a024fd40e1567b8de21f7ab38c46709f21372b37c5ad031d1bee37d847309d959a625d85150db61174266566381d24ae224fc49f0c96010423156598b3213e42fb5657826602d4013563f8b323ae2b1bc5990bf955b62cc846709f21bc42fe956d11e558d63dd93beac5701841f0561d92c6259446893d309b6157c2fb5619829206cab07c5990a0a5a9a8accfd722b20ad48fd512da25a437438d912680ab1e2c02a55ff829215628fed1fd22d244fc1148f3ca3fb47f410e82351e8d47f67ae821f233547e649488f89e870cbc21b4f3988f61a8279bcca70d0a32823a6c74d0466089c11f8f368e9b1d3411c82211e85341e68391f923f91d363a68f38a3f3458c1588fe09a0f341c8bb82a71ff1341e15282ab1f7533e667c91711fe60a9c8fc4cf999f23f6c1528fb499f30ac4155915c9927324467c8c931a0d57f601e80a6a9eb53d48aa8fd30562472aa7ad4f5053e0a647dd54f5a9ea45daae2d5c522de0a6c7f855c5853e0a647d955a1a3863f2c158914ca9935684a648fc7053a3ebaa64c2a3299156867fa91730536471aabed57d053e0ac48a8557d9f9e0a647db4a6d950a1a14536556b8032006ca1855578442089c8ad55038b22540aaa0d3e32a731644b2b55219afe326c3438d7caa1b0e3434e54f59ff20a6c8e554f19f220a647c654c9856a4522a17c009074d50ae02983a6a7af0bdc687412b8d6a194c0959314a75f458c7dd82af23154d2613b90cea55f5a443d74ebd9a3209dc6c648178d820a1a3a6c22d22751a762cd8687294217e225cc25703e11236110860a890334341c78b7688db194c93f43cb8ca607ca095c011002650c2092c6732b8903962d2939480df19a43d0405380120e7c1cc838308da014c09580e5173e2e3c5a4859b0f1e1204212842b085e5b9424687fd17422e8c2ef87b5097213dc092876926921eb4037893b127a))) (q (ReplayFast.packedGroup 6 0x63263778d10b18f05446c294ef1b49631607292f70a6a2012970d2e10325630e3c783890f59630632386a0b17f0e5446193ff11221d6c946975b10d60d741b08759025a62fa33bc8b3009a19dac5fc345110e22cac5ec7730fa562ee45485c527f162e63cd87f8b16f0b84bf14441872a05442d185e90f161ed43ee97c512c2259449d884926e61eb443581770ee61102c5ac301289162ce46584e2b163372c1818d18b15f4a8405e81a30bb5609637e9824b15b049c273811c8dbb185436e828d059d62ae03b817aabd7184caf558a9a5a261a2c53cd9d1b9e2e6c6c698a5872a5f42c51cdc91b52362c2cf987ab143188431587a12f695e063158627088e5e02c4fc61b0c461a82c4ec6190c421a82b59d6b30d41626e134933904e562663b98dc8b12f068c2e9815f2f5e5ed49739396aeef18842228627088e5ddac4ac68b1b55624e30d862303b60764350826ab1230e346bd588f8f1e56762ca959cb11b5b4489b588b86fe0ddc3cc8350aa03026ca804aab96ca01d4555588980120c7421d58878d0a61eac42c0f32039620e03a8f76b10301cc79a587f81523cd2c3ec38f1b0161ee3c587bb294561e630a861d0d4561de021932aae934bfcba458758f5a24ec97893ab2ace52d2252c4a50d5161ce30a86170f8d61c609a8350ad7b1e2caa186872d79618e3429862a8b3168ca2c986ab0df0544aac4065841e08440328674b0db108c889586b8b4605440bc40bd817a0a32c34c4712679619e35d828ab0cb07640ee82ccaffb1ffc1f997fd2729618e1829316b0c31a1c660585f887610c41f98802b0bb10ec21883f7100561063859840b0b736340cd97eb1a3161662d181512bf5615e2ca9450b0ab1ee44da5853834a1f041e6585197460e3c6c1584f872e2daac26c6bb0519612e4008325087561262bb857906f5611e30a86250efd611606984dcafef5fdc5ce584380ae0282c20c6871e6d5e2e3da978aa9f31ffc1fb94f8b07b60f48784dfd8f1e37f2c1fc39721ed60f684881711e5d60a6c148b9ab06f60dc5cd416386ee0dfc0b183509c4f0544afc43718f721ed4713436f86e20dbc2c6578baf16545a2b9c5730bb55fee3b097fab0771a14bef583985f23462c1bc38f1af557be2f495eeb06b16542cf8e4a809f1ff40275833833606fac18c653262960be3fe843a9e870f9c3fe83f31e85573607095ccb05b0cbc3fe8438b057195c9955829872e3292c13c7732111609629084f08ccb193c3be407f86ba0d841a2866500fd608eaac8b84ac1b2164b06404f8dfa013ac10c859303f4ffca4344f588ea13d2c0ec32f0861606e3c597d6b03317b4237933cb02f0fdc3fe843688b7116c2ad5549928e1eb2695d5591a55079e9f78d86809f079c02785d509821a6caa4581587e64aaac09c277236d2a8ec0993e31545604ea4c93e316f5569ead38272b0230fac0dd580f87d610c2bcac3eb2f2960366f680731621602e3b98d8ab0131dcc6bc443387ee10caad3d5a70145601e0688d30b00b1ff41f98434a8ab0fdca2a557987e655e2a52d5bd294937f63c58dfcb007039c9665801a77635f2bffc7b52d4d5ff62bb9578814b016c05257fb8cae1dfabfcc5ef0f824b841e657f7872e329abfac7731b855fce1c7948aafe30544a4357ef8ed25eb62d497acafdb168c0bd87af00d619ec13857eb84ee0edabf4cb9d071e35f2bf3d48b2fcb5004b8857e38b8a070abf0c1a507d206dabefc3790f555f7618186ef08261c9cbedc92911595f661ca8b94afaf0544a7657d58d0a1a1c56857d383360f5c9f057d187ae4db2a58d4b12a2d5f3e181878b0dda3b2abe6d467082d4e4e005800d01d914662d5851927255126068944903894b6e4ad856325b521560cd88552f9151ee20c947b06b95f1697893ab2f895f2e9b785c5273d5f260cd944aaf8f05140a5802692b71e2c20c944b114e17144ad57c5aa861714a5a57c3a9625512be0c3d707aa339abdfc151279a4a7443557bda5e24eac0e185c52a855eee2d183950f5d52ee2d194baaf73368c3b98d9aaf6f068c0db57b5888a15042c653db8c36188c35093daaa1f1654a8754e58af253920acc6150c3a1a9a09cc15902715ece2ec81b2af63174c95f858d0c4611e2bd7c1df03b60df22bec57d0a860d441be578f81365e3cb7b546f8b5e06340c7809f0745205699e85af2bfe052424a818c8c231e2ca37407f902a184203ec07d000201fa3d5c7ab0ac21ec2a87d50f0f6157be0cd95eeab37057c04c839d032126d62ca959a936726cc4da8026af5b05242ad57ab8f3a1e5c1a757a98b56146430157a78af2180a428c8510a955e962ba8602af472c44a8b8b128a3f147c30185750af213bc2eb81c696c71a1c3428b6292330ad448c431b844e0c6aa86c78f2a19521e2d19486aaab168caaa56ef8c92242aa9ec2372ddd4e263ca9388aa071774a814befad6a2fbaa4cc1572c354aee2c892ba8eb7168ca4c453d8b4654f2097c53d025d14ee29d875aaeb31954bac56c580b25b12b31c4c32cc512e601f84b8ad87168cb6155a3816e0a12484c1672b45079e2f7890883a307440f34765857e241a3b1c7630c4a187c38187650ff11f6e2f387daaa3b16442ee951caf43056ca0345598b4a1562b37c39b02be59babcfc6eb14761f7abcec85d03854fae2fa850511f224a439444338ffa) (q (ReplayFast.packedGroup 6 0x4ddcc538afd0b52566c652839305f664629e0cec1314a1ee41eb87a51a322ddc9cdd7ef26ed3b060d687a5037a36342cd994b11fe22c476082f127364f0418082f505f62bcc66c8c9d0a5a519e36f84d1024e048c25f84bb010603da9e0c1ad1a1d4e6e6c783031a1d3b06c9c84188f630e249cd47a5835a1e943d887731b1662945cc967f325d1ec60d687a50f02231c89b91110ff61fb48998ec10f620c0c37792e71b6a36242f083d70f725f343e952e78a265e94a1b47b19b1e1ec46e1967f0bc22e741ca94669d83343c68d8d131a2e0f5c3dc859f0d0a1784c7d87d28f4b03943fd92f709ee06b4463852b0a261e944a387b11d82066c1eb97d3326e5e72760cd8715e6362434280d10dde119c46947b19b1e5f4c57f47a59a1e346c5708d1503360f5c32ac31701a65e720d6c5ef0f821ec40d686550ed21dcc3d28389072a649cbd68b8e8f4b19543b487a53012644c973965e8f4b0eb476087a50b36652c47f88b1082a4b9e1e996868f4b14fc0d297ad0bb612ec3d24ec19a1a34643c781572f5a166cca58b77317e23da32ac65527821e0476092e707060e4c1c48395324e326c6bd8b8f0b2a178494588f511fe1a54420854f0276062cadf806b013e2bc46ba85070602587a973d3c1034a176c25d92e71af636dc6e0878f02ae03642ca95e6a7834f041c4839532162e3a9e0c53f034a176c25d96190f4a4b9e2cd94df31fd1e966bd8db71736055c06c85a32a4e4ea232acd0d1a32166ccaa41ad8f6210341fe879d26be578c406872d0e66443488581ad0f0244443e687a50f4e644c20a8551a762652a0d6c3fd26be10343d8880d0f3a578c399910b0e5a443439c90d50df21bf4c8b91090f8217bcca382fb05ea06b43b487cd0f4a1e9cadc8415115e4f4cca58a251452329467093c108ba07bc32d41ada216442488881ad32ba5f8466e41ad9de23aec2418489220e3c9c2a8865508be4b9cbcd877f0b1a18b496881ad2911651e39686fd1a32345427c995d1a251ec63e085ef328e1ec4c9f88c70ee66564bfa98ed301236a4c9383030f1e1064608941eb2b31da429f9962928f0c0c1808afe8f6364fcca387b10f0244dc88887ed2266251c1c483951a1a35f45c786ef0b5a35dcca0c5130c05251e463840d037a43d41d283a30b5a59fc301994109ee144ccaf80f3225240bc131826721be3ccc170810115c11ec6ca388c70f8217bc29f92f70b4a14ac28987b1252a65849ea47b1837a03cc3d883891a1a35f46ba8af10d0a034481447b1a5ee13dc20699410b3e657c3d89959128e0e94458841507a665a60d293a6b283344c6ba994115ed657e3428d7d1b72650c57f59478f8217bc1fe879d31ae578ccaf87690ee6231cca390eb072a1e9c88586670d421854cad87031732659e28999658b5a180aca3c8c70ee66594bfa98ed1b520c0c34290d5328e442acb2c7691d76658e97b914132c313140d285dab2bf0ff43ce95e331ae44443c095eb308e4bdc2898702b2bb114c26a595b88ba4502cacd0f5252a43bacabc8c71a2562a69b198a92f8d654e3c7815706ba224c9e9937332a563fe20a88ab31fe24facaad8c31276251497893d332a74a14ca8c5b90bf1653e1f6994d8dbe1342ca5c5df0bf15a4e2cd9692b22f4d7cc8b880cb2930c5c23380d311a71c9c46984e0b28f098c3545945832a0c0ca25594381a6167c3c7815711ce0712ca0c157316961d60a89874b27f1fecb354bd1b27e140c2848bd0b27f2a9c27d8aa8b27b2f5c5f184fd155d64c638195e2aae7158cab9536fb2624dbac75d5a5062e63aac9dcd8d1b2a54ee2cd953ab2730e0c1ca9453172164de06c8af886371e3c1c4815706c21ebc20c831b038964d64948954b26764cc34298412b362e52c99cdad173a1a2cacd8ca6b26322acc7fc56331fd524e3f08d1f0dda0b8406894931ba95696342859f118656942b4941eb25f2becbe98d16a9272c0ca4990e1065a32aac96c40d26be0ff4c8b9108b2571e2c3da939eb2532e849e68d92b24f0e246bc592587120e545c7592387260c4420c565f8b360e24b2f59218dfa6452c30c68530c1237e34288deb23f0c0468c5919b232158cbe4591d873a3292c8dc3110d164b6ac8cd7c90ada319a657c393071232bac8bc8070e6e64563ce83fd2bc5237e2cf88deb22737043b98dceb2231e3cb73590f87d206eac86c89930b562363c0988cb2170694b0c590981a2034c5c0590781b22a72a34c3c92a85237e2a588df0d2a4b6449e9468b20b1a1c3d54c6798ce1eb2af3c7ad2bce0712a33c3d72786519c20a5903862e106ac80c7c30bb55126180838902ae5122c7fc8c32ae563f60ab8b8ea9630c04a5858fb92a6230c4a692f10f5215b49c658f990a21f42c7bc30315c163d61d290f6b1e71a143ad58f196061dcc57d58ef9a3e63b63b98d16b1d722ac20d58e98f0243d22adc5a50ab5639ebfa8dd4a68311149a058e58616106c1ed8ddcb1c70e540a898b51a4163861ed8ce8b1bf1e04c4c90f4b1bb0e3c6b958db80d64dfac6cc30f066e436ac6bc7fb26bd63563c597caab4b230ca5487b12b4a122ac69c39502a21e3cc5f98d191561062c3ac07301a6119cac8886aaa230e542d1878b30e9532e09d9510a97752eca65884eb19f1e743f858cda5a21e74c3458cba79a36129adc5a300e61a140bd935b0f55) (ReplayFast.packedGroup 6 0x4f340f3838f072e0e0c2ef971111ee4ffc47a938f0b4605445058a0d193a35c419494cb1b1e61741e983eb19b21b3cbaa87d4a99714b4a8794cb024d63ee0d981bb032a06fc066811d31cb10a421690f683cf168c705813b0bbe5c4447b88f325e24f340f354f787b21f520f3c5a302a24ffc0bd806b036609140ca81e7037e53dc0668d8f0a5a047ac71c0d71726035c6ce80d71b0a635e2ef9711318b23cc97893cc923f018c48f5353aa0a26d427b9352b16f06dc0ca93a18bbe4e82c0ec7730bbe166cb6c87d30276255c42893d309ee58fabf3d81d100610d2428c1bb03660f4c4284e0b8bbe5f9a428c5d7099e1f4c2248850949f293c5288cb12a1e382ab29c5952ca5010629898c50a5659340d988050bae574c26786db0e86118c0208126b14f16542f0877331860de49e155c18b3e5702c46c52d024d61d60a88157175d615eb5c9542ab8f571c267582585ea0c2c576544b82ae512a49ac52b25ed24ce47589328ef71dec49a868eaf9b1784be2c77327854dbe29684d4910f4dbc20a4345868a221c10257bd8602044aa87c52d2a1d5d262968122a9870f5ca61561f8976145c26854f78a0a53daaf6c50b2a09579e2948602ab9f066cae755b987b654461858416aa1f0cb40d986e7024d524e32281ea943751dc20d4815827659e2220c85d0381035e06b840d088237743c58a1b100e373c40a8dc7251623cc47f93ab2f7a22c4a4948158882035c6ee8a1b1b9e3afc6c093a9174220541c19452902b110406b8ddd1436373c75f8d8127522e840af840d100e444c7618a3d147243dc1ce836919563b0440a8b03323636c29d4c59b0f160544be2975511e6654494b4a1b8882035c2068a1b2a1e2e8250dc441118e36c42cf80d71bba0e540a897c529de364c0d293a88883035c20695b92a2e25949e98a1b100e5224c46951712ca4f4ca448a2308822e6ca8883830712514c6bd5511aa2e25949e99489144611045cd8967116264aca2783d332d264eaa44c59b3295286eadc80d7081a543c50d53878bc2615a50dd51712be4e3c34a878b01ae1034a448a1b0bc21dccc2b93872786544409d83d3172206940dc4a1b943611045cc55b981ae1034adc8b052bce201c6e895ed0b36652c47b93ff2c3e2e8cba483830712514c6c1574981ae56e4582840d2bce201caf68dd10b36652c47b93ff2c3e2e8c47f88b1289e63946ca8ce9034a0fa49d3561f872a0544435875300e604ec1228db2abcf035cadc8b05081a5224af688050a52180c2d698e3174556e606b8a4114861034af388071ba2166cca588f727fe56e45d18ec12bdb1e04c4c9136ab730e540a897d12b721d4aaf3c0d7081a59fca448ba31b920e54be893812b7356e46ca55d988a657faadcc1a529b909461288380aa4f5364aa9550f8b5a5bc49f0d3e10c05522697b80e527c314a4402539b8ee617843d5950f127a112434a84cf30ae175ca6e4ec1ac3216a40a495ff0346068422f8027287a576242ac4b32bdd11fe2bd85da84cf114c2d39341010a12a20d6d4b30f5504862f093c281af06b406b8d810f1e0e240ab81211b9e166c49f841904ce371c94588f325e2223c0e2836105ba347a133c1ad01ae36041c481211b9e166ccaa876902ae24fc20c878f037a4f9c6d893191baa347cc5a939b160504860d680d71b02055c1c4878f081a17a44638db10b3e048497b86070c06371c3fd85ad0a7237545d083a50d0a5554876847f2bd9048627b852b0a262c0cca18dbc81af06b42f482671b9e166c0908d930336035c6e38539251623cc47b92f132524f349c681c30ad615b40668d1f01a203645818dbd0976145c277846f304a15d46d88dd532661414af040d7835a099c0908d930336373c2cd81bd10aa3b049f08b0301ae4e6cbce80cd01b236f4a33c4bb30494e6e29682f105f60bd4655946719cd035e6c9819b081a20346ea830301ad3b060cd83d3037604ec0a48ba1072a5b0206bd0e1081a4f84882979d07da035c14782c505923e9c06390a7226220c431f974890ab06b468f47a5872a4db2090cdcf0f3a10341fe935f322e578c4068d1f0dfa1ce4c968dbd21aa140427c82fb160636c40908caa84cf06b41338d931a3e1e94c9f8dd48f4b231c6d88685060621541ca8ba10b5a180c28987a50f631bbc6de4267835a231c6d8879d0bde1f041fe98d72bc6375437286850f4a180c2b885ad17420e540a882671b7a12ec2ed99451a3d099e1ca8db11baa1a1427d9875223643b458186a904c6099c09347a589ee14ac2898b03329236f20d6c1ad0f4a3b049cd948907ae1ee43d88d7b30124ddaa44cd8d1b1635c42cd877332a94e6ea4483d70f7262943d88b8f273635eaa44cd8d1ae24f062cd994b2cbe23cc1e992f1250a440e0ca81b69d831e940d6840d1d824f040cd83d70f725224be991032b725b42881c781226e44449bb9103101a1fb457e83ed0a5a1b7c19381270e9e127c26a54898f720f5cc7693771a314f067608781035a1e946c68d8b0b36177cca5877311ea44dc34a854f027644443f691331a1e5c4c2cd994b11fe22c447992f126ee62dc20b4ec1835a1e94760819b07ae1ee49e097d329121da49f395272b73166c2ef994b127223cc20b92f1112e070c16c83b6aa4f1034c538afd1b5616a4acd8ca507260bec3458854a9135f4c3dc83d7081a))))) (q (q (q (ReplayFast.packedGroup 6 0x35c2f48a4f07060e5cbd78e43126229447048e05196214e42f08773065a4feca9684671c0d390ec9f853525ee168c7218cbf008217843b9832d0276636c0934a4f81c2231c0a880d727d624c43c58e091c0a52f49e38a4ea7d7390c02093c782764e029dcc517278d4e6e296817702f604ec03581b3024e175c3a184d0a6a7035c6d1530fa69a048a46fd8c122552156066812281c3038442a9353287a5a2498789e32da228946c68dc127721ee429c85e1027626d49c386c911b257bc25984d12ba6134c27b85271b96112446f8daaa61f5b44b448383073637042ca8d8d1af61ee43c78815261d4d4e06b88551b39227630e86e290ab2154b4480e1287a177c2cd93eb0b5e026c2938671065e0c8c194889d27365754a10813b0b12057c9c39353095e1a5464e8d710cf624f4a4d539b8ee6026c3388329065e149c1c1839b28ca4e6c3c79520913b362c6e18d1719be066c3dc889ca7d7038442a943d28ce52044f193eb2a0a04ec0dd93b907a6284c50587b930394faea4087730b3613dc9f5813b26a6361c27c85051b12572c6c75353a70e236429c85df0f7257bc2599352a7d713dc4f185df27d64ee42828a12a9031dcc2ef859b07060e6c1cf948109ee14b42fb969311ee1e3c46195210f5552061cf839b07061dcc2ef859b273661049f5813b030a5a94093878f065e54829f5c1b3037621442eb83d30f724fac6c7546781c22154a1e85df0b36519c50e8a211b52362c0cd87b9290217dc47988f511ee23e4978938f295224a49dc95c11b861a14c2d94173076617408e8d79019a628e0ab81beb0770bc4191983b0e51616e1e983eb0faa60ee3678cdeab8336a4197852d2b96049c6da806b013252443458ca2a7734ee40d954819b52288450e84f70a0a13e46e18db5065e572c09381b301022572a33c38307360e7ca1e8d8b1b5235e4651819b02ae1a2cae098a31276251497893d3037e59642fa80cd1b6a519c6e154658b5e177c2cd967928ca5a4c09d844909ee5202b19c96111861ea20f3c09903cd52769e988e10bee152c27b9632a87b57fcbd697871d821174a4e485581c2035c42a81a53216283c50881b703665ee46cd83d30276050ca8293872db213dc46e87b512a636943e885ef0d92135426885cf097a12fc25d9397287a36640ae811f09f2018c6cb85af08aa50c42c648558bbe038406b8a0f1422361476087b92f72366c29c983b02764e1c9a9885511b160ee2ef859b037621441e98527303a365a1dfc6bb077d4fae29695d3099e1b2422498f881c303840d293f901ae3674070968927d54e0ea8b9383270d4fae9f5983781ae2e4aa70c95727a652229f5c0e1034a4fac9fcc3e7036d4fae2ef971111e64eac2cd80e101ae4fac4068d9f27f204ec70598dd26be36949a78d10a7f306940d953eb8bbe5c4447b93ff02a2166c0d280d7036614b409d8e0b02ea0e5c0358c9f03cf0cb409340e183ce2e6c0f380e131c525762eb94e1257d03862cd8b910f7203845cc877312ba04ecb6c935307a62d8e2eb81b692bb177cc0881bb10a22dac1e993f881c3177c4ae87b901c22d8a4aec7b903360cbc1918b9d16ee2dac44ec27707b21b3c1db889d0fa903862cd80e109ee145c29685270bee2e5c5ce8b9511e623dc47c84670d0a232ca548929091611244ae86ef16ed03860a2814b0336263c4c89837024e048c0db805707a60fac5bb802716d609dca9f80e1076e114c5cb889b172a4f4cb2c4b63931e26442ef859b302206cc12281bb16d6175c5ca83d327f21344c1b86c905e20cbc1948b9d16c64faa9fcc5df09ee14b42fb8b9d11ea1b3c9fc5837b16e049c02b8122b05318a437155ad8dde5912462c91709a5213e364976305460abc8d741e783ce638c427983730520ca442783831b1a1ee42d181513076145c29685271b6e372cc2e8dab0d0a0fac67086cf2b5a01acc1c88c4ab5b0474c72885710b6226446895acb0770ca45148a25024e048c37398e5036e215c1e983eb1132616c670484f9b1a1ee40cd85a30bd2213cb688dc10a721784987813b270e26d446c86950d92171c49e84b30f56574c2688dcb0a4e1a146d5530f8bc206ec42883d30a5a149c3e98dcb307636aa427cd8d0f7263ec6e5930f0276213c42b885910b622649ff88d110fe61ac03595ad023a047c17883230a2e34646708db704ee036437782ecab5b36343dc990d019a0c8c093867109ee145c6d58db71a321e162338784909f4c3c09d8d8d0f7263ec6e585a302a26394ad6806b30d62124427889725b263fcc86cce107b2616ac7fc06b1452289419183eb024606dc27b85170a4e1b9c6db8dab30825242ad6cd8d0336047c28b8d192b5a36dac72cd8d03365422987cd8d0f7263ec6e585a3302206cc12281bb19c236ac1e986cf0d0a4c3cc72990d10ad4c3e2eb8a29144a01acc7f86e7194a0c244628db70a2e4c3cc5b58ff822e015cc5b58e583760544c728d8d0336542408e58fb94522894296832f024e048c0358057316e06dc0d983d307d604ec670986b30b6225c42458b78bae4afc22f84cea997054494f81be83cf638c0f387810bbe5c4447a938f11e64bc4a658397316e0f4c1f593cd1b16327466c877306521f4486f82af1f49532e2ef971111ee4ffc47992f10b460544705817b027601acc7d41e78bbe5c4447992f131c6) (ReplayFast.packedGroup 6 0x2942c22c501306b542c4799844addf177ca7b53f5a7ea4f32a17d42f07495ac62c896b08e67166cc1a46c58e665bba05ec6c5017957862cf95e0914b0e3c45255bb8a0656eaafdc5a32bf550462cf9410aa6b164ca9a543582a250d2cc6c5df26f93ade1c78eb691cf13f4473598b90865052428c851099d1b1e25e86c6b313177c6d8598781e641facc2c0d31b7d660e0cd93ab25e21eecbb7598182ae35facbfc383083165b606980d11aa15f8e97897e332d96116069850132e617f42dc85b50abe070cabb984494a3158c52857e381a25f8acbec5b90bf529460698a5109bd2b66181830d15b111fe37e847e8bc7119c2f1597b8dbe134acbcc3d3082d65de280950ab2eb141cb1b59738a0217eca8588f2b2e31b7c29284d0929323cc2f188cb129149f63b1927caedb4bc49d587df0fc21714bb64567914e22bc49f93ab27a65ae42b3596f85a24cb4166596da7564bc42b3961a9f5f0abc7d7596b91e617eacb1d499277a17ea660c0250026053256acad500e63302ca3c64d24fd15562aa9946b2c31ed43ea595f9d1622246ff595d8a8a150c1a756a587b65a92a38c52728e165661c28418af3f1f842b4979ead775aec6dd595581b20712ca9d3d3329554aeb3d896501b254aa94bc84927fe4bc447b9296b2a30e2c49044f5897613d273cc5df0bba39e2ca2c071328965269e99373252f5c442dc94b4911316740a8879511125d542dc92969c17167470555d7abae2592ca3d53109a565161c5817a8f8b1f1437b847eaa17232c97880d3038a070c2b5950ab28705440e2593b8b3a652a23fc5ed0976145423f9436b1bb04ec9825227b1ba2e4a34dd227090e48c234bc69b0d2d64e6b058ddc85bb03ec7b7405180a20b72c9bc7692f5a5ee234bc6970c5d64ce1c48418ae3f14b4ca7563b897e02fa450c3d5114151b62a0963aa78305441ca97c891430bd420b4783872664123bdcdbd01a60364576465f8a1617f22d9c13b321d13c695f85da88fb652c6d143e3a2aa462c1518fba868b1864315878286371bf44064307897613c2028c3890b36055c49f84192cbe4f043c793c506260c3402885f90bfa16e438f946d250901463c7815711e623dc978888f11864f8c0e283610f5e0f8c02886612e3e228216ec59b32aa0e24ca9875902ae24fc20c93c10f1e17a416e85f9251617f42dc85b3250a2164461889111821ebc1b0847d0c6a197c113877a85bb0e2420c878f02ae23cc47b92f1111e230c9f19285038a0c6c1b087af032e014416e83070cc20d12c97c7b90bbe652c95bd2b70fa96026c048d80a9ef1ee436794f6aa230f54a88592d89761454268590786160f6c20d4aa9b20e2aa2237c51508de1114a1b44a78d3e129a64cd92d193158f60a2814b25a2622a37dc4bb2c7911be29f85ed0976145437d846ea8bf17b4a2f55af8a02034c46592f10b8a1704ad7592db03e23daa5cc50700e652e2ad5c0d32b5564a613a8b77060a034437682eca8b709149f3813b28b54a062cd9280ab5322dc487556181a656a2a99c0732a65551e25d85112ac213443729546ab5356a42b584e0b2371b3c1878728b2331b8416a865909a5510ea2187a8b2031dcc3d45669833663eaab0c4bb0a225772691c0d11a45506603981128bc7216c97888d111e6178c26e47c38bda1bec3e1446facd2640222ac51509761bec2f6846f2ac21f0c36d8455254d1f0e31787c3283164363ce83f70fed642e06995aeb1ff09dc176562789761454b1358fb81a2070ac7cca0f14224afa702c4fb1c09616ec2d895ea87f50fc2a7531785fe4c5a69dc6f11a7511ce239858cb1cb0f240df58e38292062aad9c5772b65636e343949aac1b0e3c452960cb16f027418f8670a6cf4d9c3f94e0585f23812c2dc899076d4acec4f92b2adff0694b7f585797260e5c64f58378a6260daae5d5cb21ed60ee27b8122b06f14ac0db85d72b8d6076a59941eaeb30114bac57e5841201a2bd7d46508295a961868416abdf0ad486d55e5915e4f4cb1b55d59272105aae5d0e1081e4412ae4c52d03cd570632c8462ab5b0e9487548efad82522c2dc97e490e323bc438444b889653eaaa4c91705a954beaf288aea9471e2ca51552d808607c2a73c3ab21d552f628b95c8a9030e4c1ca8b60a8d73cd4853821f217151962cd9464a8cf055c0e25465914e22bc9d593d330ad51460ef81db070150f68fc8726a7f74bc49c653eba2461fb488453dda7ba43e2070c0433055010606b8da301c20104c1b40e1acfe03829e3c6df064e0b529cdc79d07fa578c1c094e707a14dfe0308214a6a7055ca354e438ca2193c9ea4e09900e43da703c4fb1c0b119c06c88d29963536407b48d38dde234a020c04126a5294646a885f037d293e27d846701b256b24dad8c10c8e2272428c6510dc5010607080d7136a1dcc02080e12c9a2014a0285a50ae214ac46385eb01ae21446c287c1034a176c3c084bb2242367c6cb84fb1b3121463b985e10b4605440cd87b910a204ec9bf945100d62364a97811e936b50142d28d9a8083010406b98dd14a101060a880d701c2293c52883971c861ed4c9f853525ee5f8402087812f72366c64f8cdb02763e9419689b5055e437a528c0e1327e59ac29a92f702a2035c9f5878b0b464e6c41197b92a91293e07094050af215dcc9f88c70a6a4bdc38585a302a2)) (q (ReplayFast.packedGroup 6 0x5ed475a999f2a9901f6cb285232de21fec03e80b5252a5eb205ac0b50f02437a05ad9650a2659fc40898f080fb0d9ccb285230a2659fc10c816d016a051c0a4807d1023520cc42407d8f0263c47ef920d1eb200ac03e92090996118c908865922c20ad440897ea816b5bc41b399650a2659fc3ff85ad2bb606cc05a901d29062bd48468abaa9073e4c07d8f1e917322e40644367ade21fec46386a90b5a0d9c3ff948302921e0486f98e721b21aa479b8ca91b5e1a2486c4367918e0d9abaec5ef2eb9423606b8b00891b1a245964367a11a04ec0d9819f034665941b3901d00ae5b521b3d08d027606cc0d281bb2de21ffc3fd90d533b2659425290d92f360fb43c0828f21be639c3869a2b21b60e8c16182cb06ce42ec84b848d21554236846979bb2ca16b40a497ad08b657ac3ae85132f35423684696f10f02437c3fd98e7118e659425281853457436486887a7195268a63448daeb44f174c2f797b9211a05fc0c281b127ba1fac2c640b5816a067c0775a25b44a425a8a2c2a322892276309889cb44b42ec14d8f92b1e363c458057b9af72368223cc49700ba11e2bcdc5ad2bfe5e5c22d930d2f3618b49699a2382ba5102d10c7731875639ec738dd2b43f68749668402b43b057c0ad8402904f050c0a38185013e021cc498826b4371d2c19b5a19a8ca105ad0bd35f0d86205c3f8529f80e2165c94f93ccb42b05240dd56338f1658ccaa25255a4aa1e9c9285a13884e48dad08c259262557761fb879d26d24a943f946f78dee5772b22c46709fa034cb2259d7ab521a42c21c18530854d160178207268a49eacd4c1a507824b82ca9c2c50971610e01e8261022a610abf5c63f056a220aaafc6f101aa557c3f1557f8dd6675cabf53658b3a508a911c39b283547ceca989568c0320043004f49871e507a499c8012cd522fe3dc83d92fd51de63bc88bf083e10748f948bf8ef2488c21492068ef310ac210842d23cd1dc6a9784168dd324cc3bc46b3a7624f122f4c3890829138e2b484e280ff05442d183950bd21e3cc99944b18ce229c45588af0b7e170c2e28197317e1dc43b592f1111e22fc03f81c506c21ba436582e30d650c1e289830689cb16b40b385eb0f3a100448499a926ca174c301858d09ca3d22d07c06704255a8e2ef859d2a5e5a8ad06c303082d559ece388f29273166ca9495448acf229c2b3893927561584ab35a0bb40e4e5ad04c1672511681e0ae8089257968160a9838f02ed680e1c3939cb4031e2c1ca939eaedb5b1ca6c80f0a66b5db4a554eef8db618ba45dc43f11752ca699a890295ab1fb438245438a82150c2e785d11ddd2aae5558ad500ee01c45944aab95562f4acffc64b08c567f632399fb851e1b8acfcc3af21850a0e3578282b3ef1b7c26a48e988564382170c73f26ad0b7e16f90dd11d240b216fc2df05c20ba485542dfa03a0b7c80c59f581fe3e4aabed0e1206203f47d354c9a99255f415b82a11f511c3e387973e86871d641a140dd816221d406e883710f107a631c81e8800b08140028280b3e74414889841f21c15a8e1c3944eacaf0e1cb5154278b42509a048c5af2682009c04484a8810b049c09181b703760244042965684cf149c9b1824508a654fc0a282672f8d61fe07c807330fd67c61f596c8b06f14acc1b81b70376175c02284ceb06f24d4c1b59ef92ce137acf6c1492a3567ae0a493eea48b10741d24f6d9eda121c92259e981360c8c33859e7995632a46538cad0fb6328acf2c6eb338d4abe2cd92ae80fb18dc243807d2d175a2c22659e38042007c00a998ab3c34cb416881f0b3bf16542cd8dc0acdb1e2cb3645f58b361a142fa93710f5167760ad93f0b08307f46524f37b0823cdc3458dacaebf345c68787bb2ebd676e3b0834cb3b343743f690e0b3af50a427058a38336628aceac4bb0a2a653295cd6890a7e17c40cf8c872d9206ccbe383eb01be12fc95c86c30bb5674e025802b01f601e2ce8c6330cc2122438c868e90db18dc459844d116e21b2ce7d2dd00864cb499582d10c2a456605b828c9f5f45647d745858ac615ac248416f8b4215ac0b7849089e3062c0c881470afe16140ae84f0b39b17c40cf946cb397051c0dd53adb3924eb4aa259c98b3617f2ce3c8cb2756137ace2c5a3072a1eb2ce1c7ff01c967061cd9452b37f53a4b71841d26f566f60fe82eeb37700fc0fb59b9a2ae45a4113913ca2e7067c0e55159a2e6456415282a71fe945668b98fdd056245628b9c2b3056a0aa47eb4fafa2e63ebc7d582b722b13ebe1568faea2e7457c7db82ab22e557ce33a95f2b36f10ac1d559b5881a649494359b38f2a0d82361c6c3050d642e46592f1321566c618b9546ac8f1424b2354198a0e5062cd7c40d00814d4e3c7838d26a550aea1583a4a7f3067c9fc59ad8f3a1fe226fc4e109be15a4ab459aba6be1e7414686c30fe1147e073851eb2fb0e6ca1055618fc250a42714ecb8de20c047654a518a025584479997d14a156560e281c30ad615b42e185c52b2a138acd4c15b0399669e3e087f0b34b00ac31999a3890e1132cd0c2c13061667e02f80630b1a06241d2599d86960d3400b861f042d666e87b90d1085a43a2aebd5d727116666a22940eb32f0c5ca3a9660b32b1aec9a65993a7c64ef4a4459918ffe10d2cc7c16906f5558646592f12ac129462fd85fd0b6a) (q (ReplayFast.packedGroup 6 0x531ca7483f902b64b340748543272e039c92d89411b62347c6d18d811bb22c0c2838301254b0e24af28418928353a41fc94c727b2496c0ad92cd01ce250468e8b011b5e36846c883010b3215461eb8551082d2506a7483f9298e4f6492d85df02b64b34073819f12823614c9b8af51b2e1ee4283963f11ea4e3c3e983d3036925060ad92cd01ce4a945798af107ae1ee43c7838912821da4bd698f0a54b522447f88b12412343c68692718712513a92dc15b259a039c8398dab1a322bf46ce8d8d1af637346e7859f06020f5c3c78389082622ac46187ad0ed25eb4b68524f9b66056c96680e7160a3484927830505ee375ccea8ce8a49f53a40ad92cd20e6374469080e7160a141c6ee963f11fe22c49048da52f4203a4b718d951a420fac210841f050a604c674520986025c4c20b51dba59a006c01080f0a39f1eec6c95187a74635fa839c5ad2bce41ca89cc595211b1dcc3c594d2a0e71814770500bacb21bc447988cb275655a426d4efb8ee6548a77cc3952ae65d6a77bc513099d05beaa5813b02e605d43d3816e9deb00fc0c5495b82a20e544ad4ef1a7fe6342771c0e50f0248da770d6f100fa201276fc56332953b66a0688be84df09bcbd64ed3a362109c8e54ed1a9ca0642766c19f2b7a06ca754c6f10f761f8a692c4e70e0933d65b184d29653195c98f83c68933163424c81909233077c0ed8376920718dccd1482783561f041ff83cc800b198c35882e50009183e991887325ea183c48146cb8de21e2cb5f467f84225d14c5c46118bc21dcca1c45d58f6a0f6ca2295428afb027c95e42fd85fa66f22a1c15d2b1d139697e86bb01760a2a23cd3e70a6d117e281861086df0f5c1ed8cf480fb019cb3f882700fa5bc43ff87fb32ca0dbc51a8a310a46144c22f8daf1b8a164c9528dd90bc22c041788d910a864f0c23c8957188223840cf94dd0a9d0dbeb3f87692f5a63c4033882700fa0bc4b7887ff0ff66594289836f188213940d284791b22150e1eb8dd889cb537c3b497ad31e20bc495284799b763644069819b2f390dbecb285130a4616b403387692f5a28d4b3f96f10ff6639c03e87ff0bde531c0cf94e902b64b3427281b30fda1fac3f49a1b25aa4f440a3900b051e08640db8901057a0b14064847900c601842c691390cf2150c318836e88f3051c3b497ad146a4e5c25f85db09a6118c3098631042e44e41b7c36f211a3bd21b7c36f0eb211e45198daf1bb20794846867f10c23bdc36588ea88f33b343868ed086df3b843868ede8193006400f80f080cf4824033819f04de5eb47ef80c884df16b43c08ef10292117c316845a819316b441392092de265943fd87ff00fa59fc29192a500ce067c0c085d9019206c469292d7225103260dd814701921aa4c4e900a8303310c1eb8c3281934b5c92740678b5a5bc4cb287fb0ffe01f4b3f92090a46144c95281b302921e0413785d10baa1fa4a748fdf29d206cc0a4814734364b54079828f043206dc1628901057a5df426980bf08c667fc0c0861b01924ac49cb806724b611e48d2426f8b5a5bc4cb287fb0ffe01f4b3f8513036605243c0813b104e482429192a505e206dc1e9826f31ce3f7c272980907121e3c20988a911561a54461941f1b624e1c6d4426f8366051c2f7946d25aa402cd0d81b7057a24041628219051e0324137839d06de461a23cd073239e19843578b2886df17bc3f687eb343e0dbc2ed999f01690dbe77c8ea91da63b6477d86af0e1a2462137c1b3028e17bca3692d52016686c0db8901058a050c1378191010e0934771879d06fe0df42be836f06a2187c23c4ee38bde461c3f69a1f01e212fc2ed8ee31df23bec1c4870d1af9461ea7492d684df05740af817f343a0f84137500bb13e098c132819109e212fca7240c9a3b6402c8c39271015e18fc019927b2d360322952d7e1066d4a560ef81dd07a106060a3818102fe4acca7252118f1e2052906c695270d482606b8826a3ff0e246c04de782ae5f22413c07d32ca5bc43ff88270232379c6f4c15b2599379e7ac8da0904f231c4134d258d52098c132818a904f5bc43ff88271b41117e2d6845e960f1da4bd697b8904f16b4b7887fb0ffe65942898a0f00fa209c6cf8a0f09ee17bc583815f0f3a5d9cd0d92d52fc20e740c8818f010e09340a19897272e15f425f91fe960f64dc1789209160e379c6f4868508ce3494469c0d511a54826178878f1b2e366434287a9128624a4c648726904f16b42ca859f14be38bc22fd5ff02925e6c22f9a23031901f6b3f882700fa5bc43ff87fb1b3e2bd41828d10a2c3239c0df4f59808230d2413c07d2cfe209c18b98f6904f01f4b7887fb128e346a1b3c0411a39060e4f580d7134d024e4d880d731f101f603e979b0f023d64b7887fb030601f41b38827013e0614c498093010e4afc8b051ff8bde176c95887e9254a51828b0c5ef21aa1fa475a85daa11b59d46dd41838b5a5bc43fd836700fa5e6c3c0809f0126021c3ff99650bde06cc84694410c36188cc4984630306144c23c97b10fd647fc9029a270a922872846c7810126021c2f79767102242348f881832f6a1fac902508d941228d41c498f89fbf68846214f59a1be2046bc88a34816b02e4078407d86ce5bc43ff87fb0b5a65942f7852327b601f40cf94e902b6071c0d989090fd61fa40c881470286) (ReplayFast.packedGroup 6 0x493c2c885dd1e7e496e92d976512ed3cfe3ec809502b6188c0ed81d90c5225cc5159421013657241c189ef0e1227243788f3f0cf61b2c518525ba49e546c09d815b259a0334ade8ae10de20244224854d11b2232c9d587df0fc2138e2e084e288cb12cc064815b259a0334232924f2e2a23ccce386f115c227bc4f894a51a25493ea8d814914422874ade8afa88cb12cc064951b0292056c96680cd08ca36a468b86f10602369c46a99ee88cb12cc064951b0276056c96680cd0b221774b8a951d11e623fc22488cb338e1bac3788d1308ca0c446d344658b5e346c64a965d0d3e027c68684ad2d521194a9b4da7908222c420c925b022512ce064951b029202540ad92cd019a286450b8da71b6a56f468a8af9251e493c6cc83010965496e1c1806b2579493e947809524b636fca8d81491b6a17742c8924ea51f0254a8d8a19142e05246da85dd0b2203246d3813b251d496e04a951b1432285c0a48db50bba16440648da70276496c947c4f72b6e02460a181472a7e024292dc0951432056c966951b142e3454ade8af929d20fe46cc8301029236d40648da7019a12ceb8a88ff11622104bde806b32fe4af2064d51b012a53a40648a19142e56f468a8af90a0e12cc6df83f927b236646bb8301254a36ea259c0950192546c50c8a172b7a2be42838d15029236d42ee859929d2067c6de87b52d4e1e546bb84b307ea3662927d3bb2f4235dc6c486b38f2a5bf2259d975060223fc45894df082d0326a8d8149216e056c96680cd2cb223cc44b88cb275659c42e185c101925e849f884b31bba59ec68f44b3a776496c6ca8d2133e222fc67440c9aa36052485b965911fe22c40ad92cd019a23cc465846709f21384b3884b30d660324927525ba81e59ec686524f9a3a1bc46ed40c9812a056c966819f298e376492780c913de1bbc0db971f1455493e51a94c72a3656f468e8da11b222c048e7c3d7147b0c0420b46b3aa36052485b965911fe22c427c847b0276056c96680cd29d21acc90483f9298e4f649278da3147228f4ade91cea49f546c0a4813b2a0a366cc93944f1b1548266e495051bb947fe50a8a130a023b3457b50b78bba42da359c59b09f2150cb3888cb11a223cc4b185f70b6e550a2a1c59b0f1617042da96a6812b41cc0ad92cd0a8603a404a8a29144a4e5ca8d43a39b9a677cb6898c2873b0f4cb71418d947228f49cb4095812a0e8c0ad92cd01ce03a42a1818d33da1acc1ce939712ee27c451a813914110e7604a83a302b64b34cf6839d0d66039ca3791ff1afe3714b818dd8a3ff166c3c59423239f47fc58146b3831a02541d1815b259a039c0748543073a35cc5088af51b42366c3ca93970b361774a378d971b46141cbff439d831a02541d1815b259a039c07485430d66473c51a8b011afe37149cb87950b221774b538507073a36ba8e7c18d0d660e8caa1896527a6473c945815b259a039c074854315f628842839397073a36a28e7c3a30d66550c4b293d30b365c542fb90b78bbe371a359d7a107461ed48e7439d8b5e66fa0c6c3a3031a28c21b1c1490b5266fa0c6d53b147104e6180838928ca106204ac3a302b64b340739073033e4e8c1ce80950c36188c314862d144a25cc4f78a0b251e0c04d0c893907a617749d38a1c812b1acc9d183a302b64b34074854320e653a40cf90b7145236349cb87bb26f606346e6838306c66474cf6813933be009ca518095312942de9d183a302b64b340748543033e06cc0a49397141a28844a08a348d674e8c1d1815b259a039c074854320e616bc3599397145225dc50a8a0d146a141c9d646b38b5e0e740ad92cd01ce41cc3598dcd1a3a2c046d7925b32e91ace2d785a927460e8c83986b31b5236ac6c389418bba24e2359c39d27460e8c0ad92cd01ce41cc35987bb1a1e2bcc6c6946524111ace1d1878b0b5215d41ce93a302b64b340739073019a550c4b1896510fe4f4c3598afd15e62bec57085dd2e2a583c27b8aff33aa50dc56d86e505ea63fa359c96527a6258c494887f0aea0e749d194e907ea0e8c0ad92cd20e60334cba8d191b1a0c0435989411b961a14b244941b3aa0fb4b7146b389ee14246e599d5286e338437298fe873b4e8ca7483f50746056c96680e720e6367457a8d850f763684aa1896527a60e742d485af1b36365c2839714873b0e8ca7483f520e636740ad92cd01d2150c5088a0f272e36842cd93a31b0a1eec0cf937b031a0e0c1ce83632946327c09c868b004e02546cb43a3874625046d293d90d6525064a085af02b64b3492780e90a864fc45209397337d1ace1d1894102b64b3492780e90a86283c9cb946e874725040ad92cd249e03a42a19073081a0e8c5128dd1272e4f64a3743a3881a25042d7815b259a493c074854329d2067c1d1939726f6063404a802702720d8ca3743a3881a25042d7815b259a039c520897313de4f6450392b125aa4bd40c68149143a17741d190b714561accb3052f5830a51ba96ac1db0b5e0644856809f03fa2722958c5af07060e140c8809f139125060ad92cd01ce493c83994e9128229045128a1312e627bc1fc93d90a0e283c5038301254a28c2927d07329d2110c5218a292bfe0fe451a94c7147a204450894c3141925060ad92cd01d2150c9cb8941249d496e9d89208a3ff36c468f91ff32ea0c04a164941a7b2)))) (q (q (ReplayFast.packedGroup 6 0xa3c0fc803904aa2c1a01cd0cd0c7a11ec0f881f30016010c01f86130c9a422c78e90c90a9200e445a8885219a3e4411690a9042a0d541b2974d21793e469f38ca2889f42442af8f8b212a0a3c1c1844f03e207cc021803f0c9a422c78e95c5219209040b88b60889f3e2c84a86c903f23e2c84a844f21820ab485d8259219243343e687a71bb1113e10c9091218a18f47c590950d920a3c87281f93422654c12190cd21923c743d3925b1f2100e601c844ea1233e2c84a8631851e4b1a2afcf8b212a0a3c2af92c72189157e7c59095212243942af825504b2432478e84870892445c3188f908abf43947c59095051e157cd0890c88abf3e2c84a828f2a5a424478e8f8b212a0a3c98090c5090e422c0f89303219a15242af8da8a22f422c78e90bf031605c45ca50e58d922c1a848c6c921222c1e5838a20a16b00fc0f850919f16425414784b89f170a7415a8f90825b04b4ba841f9851e4c0cb6796cd043200a4023803f1f162c1c96a9a110486095497a90cb2122445c9279125307a42d40ea80af087e1984026807b104a4c8c4078207025a0d540fc90e4a5eb0a8c84590c5219242fc8548487334a05c402688bd105a01ea7c5c219051e3e2c5108fa11f363bfcd08824304aa18f47cf8f8f1f2a121c02681712d1601ea8ffd1ff1f2e3e441508fa0a5ab3cbc1518f1ca56300fcbba528fb0e24bac0d95209a412425415890c0a4130a7c14d909a8c630a3cb67927f0c62194c1479a110056010c90481f10432090c92d82a3224a445c92790b50cc25c1c348525ba196432486290a9334a121c33099d6a49f44942439116a4130a3c927804324fe193432981f104aa4822927c043051e0a8c866927f0c9a07c486482550f4e42fa904d12f2b8644928ffd1ff21960a7c88051ff856e0a8c8605161a26e44ac3d390f69e7f3cfc7c882911f193cfe153829521291a4ead48692903311ec0514759825a1d6440c4b07960e0abc15190ba960f432c14a90da94433e4c7d082971f21284e188995892a305442d183950d0a142403994bb284d23363c798be914b01ccbde45858b0a509a41cc1531149137e42f896710b6234406986eb09bd1d36c7d83c9277d1b2eafa81d08d6715840bd457daaa606ca2afc047279d12ce86a842d21f112be48485d92b0511a6a8c858c87470e6c3ce837e85fb660c1eb94aa831b5f8c41c962081930ca404c811c812b055c3ca91608123056c96680cd20e60254a8d80c9145228946db95bd1a322bf40488d9d27765e849f88d7b1b1a37443ca87bb0de21f8c4b188d110fe0bf465280530afa36ac087c46709fa1382048c0c920e6546c5148a252b7a056c9668143028e34640a48dc1012a36dc0cf818d1b56043c27b8091074637443788469002a25440db8dcf0d920f4c2f087b50faa4e143ef44698b5e34646db8a2501e24d0402b9a07095e0e0c33d8dcd33be1b2a1d1d51b20e603240a4813b0745043e06490731b9e41cc04a80c91b6e12cc23485690abe0634a8d8a29144a56f457e815b259a346418081491b82288c09d80cd0bc21acc6e886f10f6a671caaf883911b212d42a6854f0c821dbc45d80350062043a359d0732a3605240648dc10ad206346d5815b02764f646bd86b32cf23732359c383070a4af404f8ca489670324839951b02b64b340a48dc1012a36dc09d80cd0d66138446686950966373a359d073019202546db951b1a32052409d86f11ba20e8e9ec8d7b0746373a0c6c0c920e6546c5148a252b7a2bf40ad92cd1a32052404a8db70276033423384fd031a36346e787b908ca37449ec8d7b07471acc49e83a28d67370434a84b3a70e3732232c6f12a3d0636a6393a31ba235ec37887952b3e1382064d51b02920324259874d08ca531c359818d1b2e344c5098da923fe361cade971515ee23fc18088b1082e0f5c6d8418d8d6612cca8d81490276063468b89ef2b7a2b8428095030a8763bc68e418d8d661194a63874d2a36052409d85430032007c5078a1d031a282c1eb87b92db228c2359c46527b21d34a8d81490276006c0108a21142228d4504818d0b221e3c1c496768a871d34259951b0292056c96680cd2b7a150c6cd8afb060214046d388d511fe5c5a2a1d51b027616442ee8543160e13dc04884490a9a1a5449e846527b2546cade8af10e9a1acc0a48b0131e2630a583d51b02765c5447a86952d6256f42a1814931e1150e3a6815b259a033425985012e2a23fc2a1951b027623d434a8b072d61150e1808da688cb1d3423284b30192546c0a4815b259a03346e48db31b4a150c2c885dd0a0234842fb83011b4e23fa3a6c4650966546c0a4813b02b64fc42a185012412376a359d51b141e2844ade8af48a87546c5218a412b7a2c12232c4b32a3605240ad92cd019a11943a685010a86366c68886f12ace5c522a1d7a1277612cc3a685012a3605242a18dc51b2235fc2c885dd0d65150e28087d90b3659b42a1975f0a021bc4aaf87e10b6e58723a6c4650192056ca74924f0b223cfc0ed81d912e6283c509942101365e841c180530846282c51889c90e9a61ea79fc0c92a363cfc50a95bd15ed3cfe23287d91e7e16bca8d815b0be2026cade96f70c562844bda93bb00dd3cfe232924f0bba16442598af527765e845788af30f2a1eecb5384f724b5119625980c908ca13dc27f850123fe) (q (ReplayFast.packedGroup 6 0x2a4c4df830b05f925be3d289c3138a18444dc48a1942a28a49c58a1909f21664508943312de17f447f88b1114254444b8496f943213e42cc89eb12de276c4f6925f06024a947e489a6a9870a547d349ed93d64eb44f654bb8a5a67daa5bc0a10951157e2d183970abd52ae2d397968ab31564b679140949f066c52754a58b4a5e5aa47c7d3271e52da249c5030b3e1a142338492a8ef402c4fa54338886111ccbd44a7888611142d5852f094d507687c99f921c5389e0cd8e26a817110c2239778a2971504bc04fb1a20a433c1d790e695c72b8c8ad914b052a3ec28edc15b23b54d96375910ea0e70e1c0bd4fe78f761bac3ef4fd983365bd27e4d3d913c913362218447099927eed0689fa9f5b17ac7c7c1a528d93d26b298773127a3bee9c781209ad317c40d5946c9acb166c77d4d6180ee3dd26adc0d11e11356612f99ba9a635da4a644d298be2059cbda4ae395c60a9c14d91b295c73f641488fc891b73eb47e2829d1fcd1ea671f86ef1a8118160a88f8e8b274c849ef448ba57a16bca62448184b660aa1b1c6b50dc6184c32893e50e0502761fa83f9013a164c690809126c902763028481013a0fc41fa83f9091634d46b08d6f15da34bca4f896527a64a0c1b18b8a8c0b122c1fc8d210b2602741f883f51a1e343468b8ae10f761e542c896aa8b27120468c448ba816346a240d95707f212046b683f90902122c3028b8c89170fd41fc84811a62502c6b4809d1d662bba240c48b28160fd42408d7d1a5e34b4a8b878b28661ea2240d40b0902359ca058481283a527c4b088c3091635943b9928d0c0a2e1a240d41d293e2584461879509023d2468e4481a83a527c4b094a911861e542458593013a0fd446d8d6b0d0a507c1c184810b5a56c4576806b0a125244ca08d5291b75074a4f896111861e5424587a920e62e223d4c5930d0a6402249d5bb2921122e245941d28160fd41fc8d571a52356c24986051705124e3ca949f12c2230c7a48d588917502c04e83f507f2122c6988aef1ada35a41b18eb31719122e68f941d0f760394212940b013a0fd468e9517091625846be8ae927fe0d8c46d8b8689174bdc27b85a52a2e167c3c5868512c2528c46194a90f521da48a084490916124c233806b2b6251dc5bc807315c551de1c78513170151be07e8efe9fab3f547d682911f89502e499940aa8c35db40d9543987d6612aa05c0911a322ddca058d1f07ea54eca168d2ca6cb34343ca936516ed50761f88d0e8ef3652c2b09514813b027468c964d08425b2204ec09116ee0fe4690859d283a347c2ef87950f6a503cb53896509ee4f4ca1c97091a2a596468999f10ce202743bc543986520c8c3bc542d8b3a58b2a0ec3f51a191b76ae086dd08c527e6b87932a93ef27dc27c89f88ef302443bc8d1ea8170fe46904779833e0fe4a0581b70366108420e80430ef1502e1fc96c9084210740f887799a421e54a8a896111222ddc3ca8153192a0e2c8b6836104361de2965d2cb051218941a753db84d2594413952e5842e4b929e7c3030ee93bc60a98ef0a77f0e1c1c48b72a70b5f6c39248cd919a22aa9bdd477284d3bc603985a1070e3bc40bd53278f1e0e2418b941f182264ca98fd42f336a43da97ac39525b30544c5a4a3b88ce13ec3758a3b2ab5250e03986850a12507c4a1894525b24d642c252f3872a339296ac21d23d5496e1ca97cea49f58bc2fe51178a6a4bda872c5ad10024e52864c1512c1943162bb9394a17b2124a1350b3b30652aa26fc50309bd42a69d588cb0dd6140cbcf5095819a073a849c61115f5137e37584df01a65652848c5950ee664423bad4450fbd1db63ba876d283923064638cdc812b034c04a45bf91ce23042df95f8a1171684a054f9b81a613f423381512b22509a45bc15101a222dc0df4f9189fa562a51bca372d993e3e2d080732b153e2e99395f29a4b1514b6f483b8bc220ea510d0b3046e424a487c15332a1243630f879f06a20dea481c32f087122de9799646916b00c448148b380e6119c06a84fd0226523c27048859436509a436d19b0466464a41dc5930a9d208e29384d08e57174c0db471982a66512348c89326e6628a258c2112e86083c310800b09611a3e41181788abf01c40cd94ca8a935f0466c443f81ca002219fc6470e561b8a03dc6b50e6254c201ccf8b00720a8c7c6807b00720a8c3188f9a83f31974347890d26460b94459407b80720a8c7c58f8d00f600e41518f9f00720a8c364828f3422288203dc1f900720a8c14b8f8b00f6121c7c68f9332a63bfa13cc5a927a9081e3a5880c80f700e415182971f2601ec0fc803908920a8c364828f09aa3e6420f83310a5a0cca03dc03905463e2c03d80311f1a081c15182571dfd081e15182971f2501ee7c58039052e0a8c03d8f931f1a1984103407b80720a8c14b8f9300f600e415182071f1600e41518f8c840f090c7c7407b80f6152401c82a3052e3e2c77f833f1f2501ee10c863d00720a8c357829703aa3e2c13c82e305ca01ec77f970d0e161c64103833f84ae3e32103d01d21ba435486b99d91a4901ee03d890f116e240a03dc04d0c7a10fc34899d1120622ec45a88bd0f124c8c407882d040e01ec03c8153067e0e3c088835d112220ea2a4c487006221b2227c8ed0d1d07e636491fe8073113c85f9091218a157c7c590950d92) (ReplayFast.packedGroup 6 0x286431580210c42186400d80ef12fe034c281908720fe1a8425097970efa609c53c435f887a0ec409e81bd0226286431380210c32006c25384e10d0e12d44e9835f2816034c077977d0dc60c7482f830513f912d650c8113027a0ec421e84e109fe1a1cce488f311ea4bc49c793e3096a27344c98a4b1c4e5bbc4bc80532ed6279225aca19027a0ec421e84a709c2189c31084a90dfe12d2254c113088618ac30c83f70f3a1fcc2ec81b30efe12a466044e1833612de5418a8f27422672253c113094e19ec31586190efe4582253c053087f10fc342868b13a910fe537868713a110f6089813d294a0ec431586190efa10f421f87ff094e1e2cbeb89990ee6268a253ca810ee62a5a249ca7b0ee62a3a21fd4a50c5618643be84430026006c88c92a9313a4584895843f014e3cd4b268aab090e11ae3b98a72887b044c1d8813d1432189c31091370ffe1bfc899843d23522a4221ec78b0dd65f5c4ce43b18226278c09e81bd1432008400d80ef088657fc1a2881112ee034c81743a98736577209ec9b1027a044c1d685410042006c2f8819f09260ea419780f122e60fe4bc043a9833e17c41d685412f024eec9f883f90ffa15e421c9797285d04f64d881132efa189c30c99f10dc5044e09e8113118e28a21afd40b12fd060e18b8418827b060cbbd81131422286400980250042006c2cd83a909c2171c09e91db0bfa23cc47f88b106be26f44d9896b062e64ca1afd2f127c665dc4bc413d8b8e166c2fe88ff116211ec09e835f072a10f45258a1308320c5c1d8443d87ae177cb5199971af90d7e4c99271134504f623d813d2956129a09ec8f5271e10f42ee97c51346292c1ca85dd0a7223fc45888f727fe230c479888f0b3617943c7875b02a614f4b2b88e5276a10641af835d047e11aca7e84b70279129e52389992d4629fa249c09113610ea60c1977b0226284450c83a90b5e5d9c253859b0b8e17f49d688ff1522262c18b8493306a27121d4c3a909c2268cbbd859b142228640c185c70bfa23cc97893ad072a4f3429945c78a0213fc4c045338752060c547977b0b36284450c84ff0bfa23fc45893c513522844bbd859b143213fc2fe88ff11624f149ec8a0489c3502c08944b5a35244d21d4d77b14220ea408944a78b5e566cbc743a981ae177c1eb87b908864ddc49c87690ee612a44dc93d91501060ebbd8113142228642a084450752129c9c581830b5e5d7422195ff096a2bec4a0898a896b4a442cd85010bfa4eb447f898313b1060e50c8a1102265dec1d484a72716166c0c189690a0217f49d688f311ea4bc49c784e10b4e26642ee97c51345060e0c183a9033e17c49ec83ad2295060e508977b01ae129c508977b072a28649c5859b12d614042fe88ff116250cc0c199071385129e08984a707525dec0898a110a8211142d7958d252214ccbae89d312fe2a241c983112f850ea6bbd811314220ea4253958d252214cc5248caf13a625fc18891db1bce26ea253ca29076714c425343a9aef6044c5088a190bf62824385847b27160ea410c83b10a0225a4b51898687630e243c7859b0bca10f42fe88f311ee23fc44788c327fe22c4c6187af24e2105431a89a302a614f4b2b835f06c20d74016866107660ec43ac876d0a72177425a85c68953169c9ea43a9a7160e242218013088a006c1d480a1131a169c25484ad0e8e43da2fdd77b0226284450c84432bfe4a4429985fb131b263445793d3251667242808afa931b0e2420c9271130e0c444eb45fb888657fc52389cd12f2177428085fb11fe260e458992292df0f5c2f085950f7214be3b9948e89c326942f7879d2f6a34a40a7938d1319129e2218013088a006c2d584a70a5e52da249c19f02b6071c0668da685fb1eec3758774822728d431586190226284417e880d09261df4c4e84e114da2a1c7b98a7889c318ac30c81131432284417e880d092613843be989d12de29cc342881124e925be50c8a1105fa044c24984e109fe1ccc1eb85df0bee23d447f938f11624f0c3b989fa89c329bc5458a83151e29ec27c97150ee63bec47a4493945a28642498a8514e22a4c27f963f0f720f5c2ef88f5271e1f54364977c8927124cbc3899089270e5451492811429044e2f583ad0a82044c249819f2f01124e08982fd1432124c4de8a8b152255144b29373279a2674b3f95cf1301124e0898a19092629c454a89bf08ce13ec7f386eb12c62594468937309c24f34069899f2cfe260a249c62705fa188408986ff313a28644b789b7138a13ec34295450dd625844b1926729522344494852b092625aa4b7c62705fa188408986ff313a28644b780411432008400d80ef0d0a449c81486eb01a6262a4b7ca772a8a258c4b288d126e64f344cb967f32ca25f427b95aa8227285417e8a110226228622184472f051f1e8c5900f05364782089c0210036044cce680f1259a45cc2bc87e92729044e03e80130036028cc4e8a190c56008430c80ef294a29f43be87c7022626fc4e1896b137a26e403986850ee63dd2089c113130662944c34113a79a216c41e8151033613f403980d32c8a5efcac581130e2a2a2a3e3c62b0c321df4c4e89691346267c4c6899d1332034cbb9877321090bf650888a1271664fc31583ad0c4e1f1cce694a50a5250cccb2818305fa267c06b898c85fb0f544b78983152a))) (q (ReplayFast.packedGroup 6 0x260679f9a2492e325c453289f5060a25ea4b8c97113fe0c044c0497186060c5c4b840dd85ce03724cdc5a32fe526662d094b8896b00ec25a49978b46681202ac5a100a90e8e0af83a2932b1e74d0b4267a816099a44cc0211131114632284508def0b04998433f8d6a0cfa260c4c10ded094e1298eec93275ddc01247018e020092240c03f09010efe16183be931b5d84012498b86020bdc66d4983a64a18749a649798b3e54ca4b5c591293925a62e6989692831b04c57492b8b2a50fa481c7c1273523be2ce943491cb167447748df97a264f2467c1af2ff1226600f960490db1674a4547e3a902615a228c03b08a11e8680e95a321751db63f18747a852043a2fdc19b1db259a22a0c19b0bbe0f5caea453984ee0bcc85d44b58c8a5bb40e844a189425a6cbf544a1806603fc062449385520abc7c6423b973a2e8c5d08b9f172a2e5c233957e8447088c24992a3047a08ec7a3449384463d148c9823f2335088e1118493044a089c7ae449384463d4411691ea8447088c11582291ea908be11784933372088c115915c845f1284436822f046e4652250d13d227608f489f44938436088496a446b8be2176c2bf81c88397568c0e5443d8c7e5ab21d9d12d07661c4438a91248767436c38690d88397072c0d4828486d3059cc45435f8c2e533a1add2930b164fa21a2d6e50696438a0adc3e72cb5019e1af8a86804b0094b4484b480ab13f4ac94025896a00940de8a35143218ac01086190036019c02a8a6714c63eb4a5287c10efa29843b9804101de25ec0699089100a14a4cb2907d076613f452f40f186161752033c055146a00942f984b5037a2864010801b008203bc4bd80d3206210f44034055804a035c51a4025804a283402a8345145101564d893a3136206ac0338a35143203c42bc815b272a3eb4bcb86030f661f0427b88052dd64fbc066813b00aa268c5258a97151e29fc2d186eb0a72566423388c714e501561ad836900aa26943ed899886d329343ed8a4680ab168c3c7838f2cf22a04375957f00aa119c463846a86b737f46be849314f626741c785e12b39056e07885792bcd03c64d8802100365e6425080f080cf26c42f8815b00ce0d6c1b485ad274662821b4c35b1362019cbd0815b068a17c451a8a6315124e8c52498a10712163c2d48a79211a2a1a1adc9b1298e019e4d88345146a009452b80670c42056c2f885ad2f6a18ac3d08603033e056c2f885ad2f6a008400d81c9038e0da407881172b610d4e467896114750d164d88541068a278c8ed8345946a009450c8747068a2654529835b277629143c7838f13e613e452d85df255e402c3428a5d06a629621adca190e8e00941a28a5309f2119c4ca8a350b36179452a85392e2a23cc2fd878f02a623921a2c3f10042006cb7d80f107e250249d185f3146a189c01086210eda0d14a17979111be226419787fd08621c241f2828906b627c246fc3f11432189c310957b12061c24bb892789133189c310993110051db6a0385792f2d1d1e51a874729565e423a3d4ab096a28d450c83e70e8e26644d184a12dc625a409d85012a091d1e25a93bb146a28643a38a4714fe1e3c1c785df0eda5a4a3a3c4b5146a0f9c2cd952302765b8a2fdd3bb148915064d88025141a28d450c85410bf61d1c534878b14ce177cbcb85a728ee297a3a3c5fb339a1ecc51a97970b4e110caff85410b362864010801b0e8e03e428080f10bfa073c47993ab2a86269453b942514991d1e2fd8a352f2e169c2f98541100e110caff8747134a0e549d198f48e8f67343d98a350b3628643c587470bbe22644fb96a69133402c250897c8e8f189c31586210c3229ccab68a008bf728d42cd8a191ad21ecc2fd878b0e8e29fc2ee96a70a0212844c3476d8a02128457d4747aa7628d22fdc5411485171e37887e088d711ac53545418f8235a2299d93532c1138601c90da896f671ccb544b5804a2832254c0d90385129e344949089435f84bbf443d8f8217bc7c74025804a5dea1d8c3972d090d7e3b98a7886a7110c31586190ffa4fccbc241138f16166cb7e402582260d7c4998024827b054494f4025876200944cd813d03360d7c54394b510ae2264a1989e9117e27f2012c13d0b360d7c1d8819b087a009425085df12564e844d2402582261ff41d680250c560d4c0cd81bd0226286431380210c42006cb3e828d01ee085c8678fb1206242e417183eb2efe25c221ec13d06be0ec40898a19087a129c1fb9112894f12842ef9489125623cc4d292f11c4e4e2c4c5443d8ffa10f447994890943268c9d48a96887b1ff49789983279a26921afc3b1027a066c21e84b71432128427f813d0b360d7c21e83b1033606f408984450042006cce488f311ea23dc9789983271e230c25380ef095212d44b489a501a63ab452895af2bf2642c3ce9027029e15b42da89a30a6e4cf4a218773133112d627f98c5339112a69f189931c4e25e2253d9c911e64bc49f188f91252502cbbe86c9094e1ca417884a9279a264a254d40b313a12a4212910a8953200cbbf83f7301d129e3428a14894310f4514435f887a0ec409e84e106be0ec409e81bd1432008431086190036128427f84a701de40c4ce4912b01a623cc35092f133064f8c4c584a912f1129ea05989d2255128621e835f027a1884250977d2816237a250ca87037a) (q (ReplayFast.packedGroup 6 0x6bc885871b194d06be01083f303ca427416d90d50436324443187fd07ca43e403d910d081a0eb40d7864b0c92441c88881d10f9a0f7a10dc21b046608c411e42db87e6079484e802110c610bc87582db002e324216dc237043a08d411ed10b215e5ce479341e587e601ec8868021081a0eb40f282f110c610b4259823d0576430c5948f99015e444414187cd113d08f60f2886307e60bc4259807b221a008467387cd05b5079601083f321aa0794875843107ca3244989823d221507961f981e50856444a16dd303222107961f984370ffa43e486a807b221a079488884810cae1dfcaf598471e4e06bc1a28703221662b47cc823f020e2b320f2c7cd1956375417f8d1e80f701ec1f29686835f0fcc351890b0f36578a095c40d075a079203dc3f31d761f042f7807b0d7606ba03dc3f300f6427401091130ffa430c09586b5067e27dc371910b0c261944381910705b642bc11084b503a2120c43091090c1e139c81242db87e6442c01091130f820b6c1ab842b06ca0f1a1abc12919c90b6e33f83e10432016c25a84871e4d04ae1f980210f8264548878cd305ca0b9c857962b204901ee1f9802122261ff43e086530dee1b8c86186b5322a443c66982e505b642bc86a82430cfd00861f987c1051e266c886807b03b2194c09586f70d761ff49b38021051104ae03d83f31336443414790c31f320a5414f84b32af204acc0a407b87e6427403d90c305220a64259886280f70fcc84e899b221a0a3c7cc82a70562435425990f9302a4d7c21483bd00f60cfc47e90eb21c6458485783571afd266e1f9899b21aa272c87c82b71f31272e1f989c7885a444a4cdc2af1f31218e1f991128c8719b4b9e864287470fdc1d1422b84562884856422b845643bc10e90a08457088411590988ebb142cb17928283cb218c0f2464382be4af435444b1a7ce1aa21bbc3770ce612c21fac5d133590d163de875d0ff10bae33a973c825343ac88587a7222100de66686851985005e01b8345002e0fcc1f78323064a0c746538acd192a326c6568cab194a0bac2ef95d6806f0d1400b83f3084e0c9418e80e5321e04eccf3401787ea0d1420f8427150e0c8c192831d05e2329c5668c95193a3024b3480d110b2216c9ff887f152232b41fb8c9b006e04a49c9801705d606ec09d834b0c862d844cd8ca88c87302464d8157193a066c6529539342a328a1a5c0e52de20532175c5090a1632844638ca48253407c8109023075e0d5c1754037994e2b3464a8c9d18122a4465683f7193603444e589c715160d2c1a6999d33b600740078129002e18943ab828d203640bc80c901504f609f40ff8201006e27e480b40378c8600dca7d4a9183362a42545cc9d192a066c65393d107ee2a4a1fac345013a0fe41fa83f1084e2a1c192831d195a329c3768c9b21ee44d4ba290b906ae439c1a6861f26650d16bf083449453248c392490d878e4d1c1e648c58bae2312258c21104261e74cc74345921a2a1c1918325063a0d121b4c04330e2185c9954345994e2b3464a89c9193a0da464d8a8b181212c48758a2906892a2e0688a8b314632b442f896727110da664e8c95194e0da4604819b15162a4e6568a918f761d32545c7ff194a32a428581c29513142cb4a41c381a2066c0e193bd3391243654383eb08690da6b728167039a0da44869324950f10bcc364a81811a062a53ec78f2f7529e606a846494ef2014303486f8c7621ba539d615291129c6197988c94d71c1c534c19f297d1c86aba947d0e41299e4e9915f236a0a6c7ee4a618bc21ed41ca878b0ee65304b294a5d882e229c45793ab27a61de252dc30128f5295e1808a55a88a545a0d7c2892c260a1c0d785da89430ad425049fd93fa4efc67742a391b60a8c15a9146919f0a1c46782889437286c0bd4a538e1a5cfa526c63d006a1132525d0d71e56041c7ce4a498ff21ce43f94a478c7208e493d42818d620b941404677845a0b9433b43c5815e087c14d83c48cef00ac33b4a458d7e1342521c0391f42432c14d90a28597194c165927e945b2fbcb5a85910b2e2fda514c357215d2866bfb8dd282e305c45b5455f81a2157a50ac18511e104d609a990c9427526c508d33726a50ea6325864927a904d61cd83a307524da421c81352e5a062a506cd7d0a162c42504c15f32f928166ec8a01872a2e824a3c94715c20c5c68d49ff805a1d62161c2c3120d27f61ca93bf16d927ee135822f192127de35a953093b710844ed49f589ce1cdc56a41eb8c8607aa18cc2db063127ce23d80a893db33943b98cde93d71cc435a87028e7b1cf4c6049e996020c0468e49e58e72276e3f6880490e30d5c50345738ae215ca379c6632e4621c437949d985263fd24ebc9d713b23f0c1508fd693b30adc15191b093af3f748da829f23f5213e4279763052a46f24eac84f23d9274e4e982a7055e0a548a849d393a63edc1488fce93a70a5c1548fa893a35ab42449700939b0e4465449c58a7e176a4dfd1ad24ea08b47bc49bd8036008407649bb98d201cc5ad44e98bda15ec27485da9373230c9ff9494936f10649b587de93674b646a349b18806633c20449a9b226373200bc017003a03b24d3d29b08050f1635882e50789269635882e5015e0f16b8e931d05010f0e1e283c2933f1e649a1499d9faa26748ab8295228d2676153829b235d) (ReplayFast.packedGroup 6 0x406342859f0a121e2c51b835308ce248ca54810109210db63c586eb0bce119c1b645e78f16179c342835308ce57827fac6f12ac13f863c783890f5d3f7614a8f969fb71dcc7de4fd5801a3f1a7e7c5092b4912c63b484b091b71bac46d4fc9864e6232491c6851245319e3c7838918cd1e0e2ca87730a9d0c4e18987829f8f12fcae34fc38a061a142754783872652cc3c14fbd8f1e0e243d64fb78d3e33423d6d4b30f5928ee55f97cd158d248e37587271246232c9d58a3a9823105460899c49f63087c9a24fad9fbe31020c3c185030d3eae206884e913f076444f4a538c66294a474c42911d1128605684a0952b0fdc54a43d18f820f42523c02f148d226600a88988983146c2604f8f8df21bd437e80250c5d3e2e08c944682df167c0b7407fb14a01fa7bac9192c7912662d784989ee711ecc3f49798a1225e24b5c5dd12d53d462f0909083f308b40fc4f4787d266a24b4d38b2a1d061e0c389688c0b13f43024f45afba2b8279fc0d7153100de34380369e0b25447094f03acca520c080946e9e030e545a44efb881a0e94c9290e89de3301ca268bc08de7161c3cc956285d3136417486f29ddf0e2461843a987525aca776c71124b9156696385589dbb65b476bcc2b01aa31ca76ac0d51cc31bc41808a3d1cc21dd445385690b8262ca2f6c52d261511ce2f6879f08e53aee18f811c9d5b01c47914ea98a5a65323b8c77115d93a8609b92c28ac34e7c20a856d0ac251e274ec5a106c135a699086e2933752ec463899a8ee31eec6b444dd8a0213721dec2f50ee10dee1dc83bd06f53a66bf18b8a9cef0ad47cb4e61a88a171a271c6f10b8e138cb3d4e5d86022972713c03d27b51ba61c386e89453140c37590a9145137f628994368ceb163433a9a0e9bcf0b4c26984d10a46211a2a7d6970a9d369e37687b5279d35a637693ce8aaf1fec2ab4d578dfa4ab266ac6e12e350bee17d995895bb2b74180830b19a92b7657582f515b91e1627d87849a9b144ca6a4d2987fe4aaa1e8c3ff03560f42666d0ab21b208b478f4cc3a722652a438c87120b1213630f884c995f158c9fd4ca1b08235ea52dd35d0bb22422426c6250e05129e07393b8889f13ec2534361870e2134b2b412d8602168c1ca81530f1e3bc420c8a5b18ce229c455888f11864ffc1b097bb2cae1c641008635089e04b2446c5293299113e227888c98df0544be54befa52615e4a0248d38a120d4ca5485a300e6518a275c46711a512be20081670f3a17bc2918909095e07342e985d909d64d742ff858c97a313ec6374b6d8ad2561a594c687262d2aae0fe91a4952f05740c8413587ee04d254ac39b26d12a4e38d911a95232a4c5488e5d0dda3532549ce611ced2a4637886eb1aad188e31186290e051c863428720951715b4b0347479d521bc406a874694cf63ec1e49516946f1bac3b648d3860a234a510c6852ccd27e6284986293ef055c52749d9ac2e197a4ebc50b32c52756cc188f30cbe158c2b094ec8c770f5c31d49d381365e32249c2770925273608390d08f0b03643c246d78dae3bba4e5d3713185266e42393c6921702a47b148fd8de2557246dc4ff338d1e463c7838f2fd91ba62ce8415340616dca9745bda526162cabd436d8b7a0db2365c31728e918ee3da9a010bbe16749cc994b284623cc47a87910f264eac9c787df32c218ec35686e88b771bc43b644dd81aa137201bc037199d0dd61ba85bb22e20adc7da45bb85660ad47f94375a00e460c158924c86e70dcc1ba8f8a86db16ecacb436b86da0dac7c5446581b21192253c5a100ee129a274c4e91cda1bbc6b744e98dda5d1a05ac0630af6176c27480b488a31b2c228489f83ba05ac16689de844708bc111803f2659222e6d28b931b3a368ca168d7290c73d84116919e85470a8c8de88db053645aa277c0e73006162425d84ee909f1f8c5cf89cd1b411dfe01285ed28d908c690b918f04623de23b3c39f2b7d1d46ba1973b023913b602686612dc108fe222844709da0092113c7510cce1d52112c23f044e0894782423f9e0208fc7e046579e063ef41168fda8c5b18b476e8e9d053e3b52316c62d1dae0aac74c462d852a0a4c750429793ae0a5c316829513b118b614b91c705563f3a14bc2ad055e0a5c7e343498c5a1e6401383490ecd14860f8803f023913be29084ee843700e4878415b82b6086a324c1f12a5a2a02249c03921951206240849321460a9c7d04481a12e57bc7c942db93a60b6a1efc7bb04ee616cb204365850e0a1430a888a86af60c41a2c84f13a90cfe51b93d485230a441538fd285530aa48b142db94ce0b6c15a914485b73eac14e8fc28437086c8ad42a9a36e0a6c7f0423da4260ad47f0421ba4060a748d941af9f76458c14a915482e3185430b94eb0515056e0ad9179052247320adc2972de504ae30a828682530bc49d782a9054e403a03dd131085a436a010c3f3004201ec886812b213a056c87c83e51396444c86a87fd085643ac09491112d9a5b3c01f908f031605c4793412999ce1da46728ce313da04a4388864d221e4f9c977415b87e606bc10c807b221a00841e9821b07e604ac84e97fb02b508ce3c785f482570fcc09583e721f1086e88887cd00a6339c0f2c017086104ae1f9807b221a18fc0d78219004204aa0d7c3f300f644340f2909d05b6435410d88630ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6594036832d0e861ce417887fb0e160f4c97b84f30c0615e496682e907a63cac784870f1dae161a174c51904323cc47958f2f1e12136435682e91e36092c7918395258a2e02387c3d316021acc6b68c0501a21b4e42e99428d670f4c20b88a72fc63472346d107168e39845a9453b8b460e540a88a1a8943256c52a8ab280db1d2c400806d0a76128231fc39102a2105c45593ff0c7d197672c8e6b09fa2d0a31fc6b32f9514eecb2853a8b0f2cc45a18ac5266a1364784453b87563eac79145199e7e2bec06b8ac914c22b1a279d7a509e5143e7978f19056a3bfa250c801193e1d2c40087fb0e721d24036811f07a65634cb292f70c0615d42bc84f3259a43a478b8f1501b61282172cb25164e2b0455289311629036e34582e5072e2f12058c0db016114360208c15182e184460744d780821a2c5a88c6d18d6298463144a19d9234f221ecc5918c21bc4611406d80da1d2c400811f06610d066a18d471a963524cb28a6116fd0b9e2f0852e85cb38bc71a8e311c660a0e2f087730b2a253a06dccbb192e32fc02086f11816147c65b40b1997a32ec65f8cb9140655742f0978880db1d2c3a487430e721fec400870b0be60a3c19382bd058a036c03682831fe22b3c05891d90472454a141d08320f63e24820810904722b3a036c28f0e1617cc286806d05ce325c572810301f63ecc11c8ffe80db01b457282e5087901b6036907702123e12036c6b103aa197425090791f0640f4319802b015e08e4523868d139e32f465f93ed10c21e2c3da951700da21cc40788eb12be0a0c1a0876b0a75128624481091efa3e1c11c863910d2291a21ec5eb159e2c8c5728b270de22c8428c84f3163e15d42c485870af61a2c33a904881b70b1415e8327051e1d2c3a487430e721c2c2f980db016247648a98239094102c621e80b11fe2135c8bf926711da400a26bc04b09ae3ee4804802f047212244158a4689af00ac88c8835103a235c287926f230a18fc35786d2887b420c83d8f89208202bc08488ec81b71d2c3a487430e721fec2f9850d0e1e012c43a887725fe036c08180fb20023ecc7ff82390879036e43a8879106e02c417380dd15962bac57780db09ae6594a2e8aa88e1f1d2c3a487430e721fec38585f3123627443878f7d1f0a08e42448acb15ae1bc4568470f805602bc0608835103a235c2879081207e18fc387450f8912143a4e8cf83207a41dc05788ec92371d243a1870b123604247be8f851f0e08e4319865d13a1246e3a590268a1b1c2c569891b1efe13642868fa91f9a08e42448ad08a1b00ac88c883511ae14327bfd14d23aa1fbc7e5491ba0aa414c828891b1efd3fc608180fb200512868ef90571fa2475c250915295a72b4c7e581031efd2b4e07d810920a12b4656892ad15a53da635d82bf116a1b8a7b3cf671ed102861cd80a08fdf02b447644978bde1fbc24b4f69a48e3da4243923e9faf3f5c8d48ff0a36b00fc9954fd79fae3e027f8d05d01fe47da7ebcfd7020a3fc28d7c0152c9546b6c0881b7007a456a8d4c10b01fa41aa763cec71db60a9c74f51a58022008c0a65171a2e23fcc14d91c4a04748247cb4ff9856a3fe2752d0231e491a8e33686a2916b184c30a974f04251cd639a8ea48d27121c34988b49d4b199c75250239f2e03ec811519f80b24b8a8cdc00104094656026915e83e307cc0f886152d0545aeb43916aa3075f848b5d7b72541459623493509ecf459492084891ecd459624184851ed53cee8b59248848345c479d824122c945e6a9681baa2eb1fc4cd386c28feb4aac36187f4a2df1dec616468d8c7208e43468a46a2d7470c14e916e8ebf1d7c4e25163851e0a1a44cc899321e0a3224bc3c3128111a62f8846886fb546496640cb892e128c2c640c7a5a20df2001c0c70006032a8a8c0ef22a24ca28afc02b00f145760858f2aa2b706840a65159ade24aa4054515180be03ba002c8730009452e07c80ec94a70a6c5295147ad365ab2893ca532d36220a529c033267d246e3198a53224e246c0018833018d45160c295fc91db00bcb998a4690d321a4476913d8e1a5c9245cc653058e4ac2226c03511721132061c109018544ee1479830a26742bc166512d830a06ea893c0cb260e1c3a88cc0ad2e6d443e7808c40a11b5f646d74f6d97360e1c6bd4ea589ce3a92732cf6d24a1358e6b186ed2119358e73286ef1ac5441e9608a98a1d343a4ba080d101b22c82874cac118b2035461150e782a60e1c9bd8414a1c72c8c7188f9b1c7543360cd8440a1970a6c7fc50af8d7602f405d828ca15b1dccbef44b3861e12ca312c6170c4a1b8a297c78b0f6a14ba850d0cd21be0a547d250159c8a010462f42cf864e52ec46386df111a405442382cf097a456284ec0392201426e153909a9cef440473b909aa1330a3c19b509185ee3462721ce431ad1423e1578f94a11b1bac6a75087a16a07c4021818aa10b12a437896229feb03647fa507da2ea3fdc14d91c8a0bf606c6c95059a6560b5280fd69f21d1406eb908434a02b0c9cba4500b87ca0fbc21850078592353265accb5159e01dc58f4cb580e601c465a4e39928615b49ad4d3b9a761bb43758d389a7734ec71c4a37b2b655ba490c96111222482379c42f2209179e2cf8d1b0dd634522cfc6ed0de236e228dc7b50f7238aa248c2ff33790d4e28d86f33031) (ReplayFast.packedGroup 6 0x11642d29405140201b41e988c725ee650427b876b0ac21e946448ac731d631aa3b5cbff17822d745598be70dbb066c32a45619c4a31547828b1c88b30d4c1e98459033e4f6446381b32d8604ec20683a50f02280487a980906c22e8222cc3d31742364c3d28c4286a71034173c06d10090b960a890cc81b711641a9406d81b620046d080db0ff620046d287b700da1e3406d806d0ff62004172819f2b1a0f4c294851925ee0b9c2b080b90a524bdcac6876a85cb036c4008c350dba67541f4878b01b61fec40082e5318e2ecc94c8bc68dbb14a406d806d10020f4cac692f70da62f345928e331a7e262ca0942e9979a2c947198e3d00e613f479540db81b60ba43fd8dda85d31edc36e80db173e14a428c92f7033e563417487b501b601b440083d3340602e48c383ec8dbb036c03686dc8f1314a497b46dd8f1a2c0462083d309e63472174cdd901b7036c04886dd05d201b43fd852925ee1e04c4c8789024e2c123c4d12121be043479946dd85d20f4c29487b525ee1844d008b9885d31fec6ee80db00da1e34400852914020f4c3c483e905d102e61f4994f0dbe02e426a81b3008a1b723c4d2f714020fb467393a3074a1e22415cab30f4a2c7206dc0db0ff6207606b8c4481b7036c3dbc52932c91e3629a812681b720043fd806d01b60f4c31fc0d71e0264aa06dc78d07a6036c31f8ce68f1b010462140dbab1a0f4c06d878d0616436478f852925ee1e0486f90d71fbe12244ad8bda8f1b02c455947898f02434487a830b31e104fe1ca990711564ffc46188a9271e1a542d187730bc24e04b29870f2ae61f442a5813f0f1a1e243db94270da222ea3d9c395270204fc2f087730b46106c29d87ad115222ac3c687890d2a4e3c461854b0e1e1eac31b84870f6e22ea31fc3e90727280477882e9191e1e9471642e9a89a364a06dc3d30cf6036c1ca80b10616106c45588c327fe5eec2b6878b284e521c7db8e5a81b72acc6038b5d0616280496d40b1872a2b1c5a2815131a901b617488011b420ba4036874b0e861fec40085eb07a6659406d819f25ee180c2b882e707260cb419380df0366336c0c983ab2a5a0a8c1cb80b087270f4ccb292f705ce56341c983210c7d1dae1e983ed2f721e049d183a50da661f471980731ec11b4ea8b87b512be4e3c3878d9a8c7f180c2b892f70bd6336c1f697b90f023d1c01c912e8ac3424c59242e7979e2f343088bc881b71d2ccb282e90ff620041e98561065a14c4301901525ee01042c78c0b18c2316c06d82e68ac301b439c92e701e50e4e65a83ab0fc65ee43c08f6085d301b439c874b0e861fec40085eb32ca0ba41c9958d033e180c2b88561065a0c9c28f80df0366064ca9683ab0c7e3eac1518c9119a633ec67f80771ebd18fe5b98fab05451586ac699650ac22d0c6028e5900e63cac973865c8ac30e4c0cf958d32ca03341e986d30ed61ed431f832103663eac09d85608c7f128436999650c7e0f4c066876b0f6a0bc420988a711564eac9ff940f0fba15b43d9942707da0fec6f547b3914e4eac4658aeb09c64b9c598476b9ad62d0473092e71cd11b4ecb28b9e8c7f0fb4286c3fb33690e4ecb280cd05e20f4c1a0832d0a62180c2c78393180a1b4c6464393819a0bc41e983930a1a1ed420b88a711564bc49d593ff32861f746098c690ada0e44c55450d9916395c66780770c7d0e4e1e98b8918060e4c7d5841287271ed445393ab2cf6587c5f243419a9a03ca174c74b32ca01b43a487430e720bc43fd88010bd60f4c174819f25ee180c2b88341065a0c9c06f81b3032604eca9683ab0ed614341c9839508260a8c454920d1a090e4e5b48b7507260a8a286cce70a1a301a3b5c3d30ed61844a8b89671162104c1c9839516c91dae6738ba10a1b0e541514341b2ca56341a0850d32ca563497b96c309420bc41e9841711524e3c37d83950ed60c841f683fb31321e0492290f48ed70eacc6f46fb97e61dccbe68fbd17860fec5d8450d968a396c60380731e5613f49738e6c86830bc41e98a5505e2659497b958d2d86143438586fb0642339c3c586030ae2128497b819f32ca17ac1e98417114e4eacaa295430f664b8401c9125223a3cbc244834117b6384c7268395182204b41fd94028df70bc41e9833107d23eac20988a72756161eaa28d928a1b0f4c57d861115660e5420988ab118663c4b0442e980da1d0c174832d325a03ca26bd2f5180d0ba63a5996500da1d243fd880107a60ba42c3853125ee01042868b5f18da0e4c26b8077336e3d722c3c0f3200e0cc2174d96505e20f4c3c582e90a62180c97b858f0a1a0e4c26b94b30f5d0ba6cb282f107a60cc41f48fab05d2161ca268c2114ae3152174d96505d11286bd3928885d30f4c2508aba80db1d2c39c87fb100201b419682e90df51c3e2f098bc8df7659428c86fb1a7a39147238c5d17961ed40a8952b060e38ea37dcda515ea1464cb2870f0df61ed461a878b30de344237dc78b1a7e317cc3785c50df6421471e470f8f162f345be8b4f0f6a299caac85c30ad61bec346cff5178d1466a89860289e75f8c4538a3c85d301b4196874b0e720bc43fd83d332ca0ba497b958d09e6180c2bc92cd0a322c0438789ba8a33146406b868d16be01cc636468d8d1a01cc1ca8c25296231aa387c6b31bb5161e4ad841714aa3a6445342e98e96)) (q (ReplayFast.packedGroup 6 0x30dc0808c38898f361c0808d8889670f4c21083eb160212cc67244c580da02d421083e7085a1ffc1f582c507060494463837f2fd20e3cc3e8cd715e235d418786cf00e61a147ab89b51ea90dfe03680b508420f9c21687ff07d60e0c09288c71ba62c0467292e9061e3d4a162c383024a231c1e9824b0b4a65042629a09058a0dfc5ff8ab3180e2f6c5e0894f17cd0dfe97b84f706fe2d646008be317ae0dc42338465170d0dfe1bf82c4898b0b14bf48ba106ff2e545d18a9f172e0ba63da8100858b2ff45588c0516e6300c5f2855b12a1092e46382c534122e7c5d0883d04962e62173c5eb32824b9c2b885770af261241bf8ea126a90b165cf97e917322e84125c24b172a142454f424b972a2e8c54f8b6b0d0a14ca092c8c70bd616b4cb294e931c6062cad98191328206c40a3857f004a049497e84c7097e3b448a881d91e060b6c4b641258bb661cc2318d6909a5040e9139286816b02d449a82e700fa20d40b0810327b20e943af4103816a0b9c03e883500da14ac093846b023d02d60818161106a0b9c03e93d9074a01b409283ed0ebe4bdc2d29797033e17ac05a9141098a27143f490ea820720d40b0806d1b3e058441a8af502c220d412583e919b601b4173807d034a0b1436785eb0206169445298d88207092c0d281b302c220d41f48cdb00da0b9c03e82c50d9e0f4cbdc96c729b21f444aa892901da246c4e883a5322a1b943eb810301fe3bfa162cc5f179a231c46b857305d1092e173807d106a05841258e4518be2c945e688c711ae38cc97b97b91c71092e0b0883515ea231c0b0883505ce01f45c989cd074a0d541d583ed051e273c48082c504c6092c80380f321d219f462e8c5718b23f0c611467da1c640ac80b8f0920524064366867d1f612746bdc8781205d273e78189cf0b4a650407949cfaf721e047998fa5020e437a4e6c161106a2bd441a83ed115a246c80380f2937742b438749518d9e28a24a7c7bb02011ea669d87a8926f43547cc81071e4d246e7918f9501f64082475c7bb30b5235e46385130a5638cc71e8f9b164922b679189cd1f290a8e7a382a28a671b3c2f0853332350b9e41a82e6914b14fc721483d9bae37545ce8c3f1262363a41ac421085643aa415cdd31bae37541418dc2903f37246c598871b5120566e4836d1b691dfe5c988c700e6365a3afd7b931d11c7e284868500e6207ca0f4655aaa25bea287c50f21d9156e558830f16e5143e38e871f21e226d487744518f1e5332220c6cf061a5a9422085b93175113e0b38d7c86a7066cbe98655170106b663682e51c2905861a9840d00da0f4c0b08531100a3b8422894050a5624d42c7811f024e0bc4235819f1212147c5f799b507da0c7c20988ab118606b45c78b6131b62e7a0d6c413115652a4461844f1e6e06b43ad9808889f36bc6dd844f195111ae49a852b107a5012228c40d1dc2374c5ce8041072a30fc0cf89091afa1e3c49a81b3102a370a189cc4105ca36420b0c161081a01b4770880507a60c4c228819f121266d44638573036604ec2358a9f173e2e3c5ca83170f1e6072235d9b508d62c0457b8af90d0a13ec7a2446b881a0e94cda990311563c8c9ff92e900e6265c6ba4451868a231c2288b01188220d46c8445181ae0e5455d8c3725ae1424415433780aa36ea189c40d00da3b8440281a506262424cda81248627103403688050f820fa40d281611dc217ac1e98345118e15cc19b8e8d0bb612fc0d983130f02536479980ef1f5a63c478480d732d90c4e2a392f70ab213142638f1922823ca4287876908a20c4c67243459692035c5cf4337a5d2035c55d8073186d0586206806d100a10347708b9d1ba60e542d183d301ae30fc0cf89091afa1e3c1b08c110276156a05ad2f7033e06cc46385eb295e5d6405a86e1098e1d7a05ac19f0366052c2d2853f0bd657a4ac2951906fa02d494487eb22c904960cf8909074a0fa43e0835b25260ffc3bf929508d6231c1a2816502c25bec25f8125066e009c0d9804304d21aa44fd483d914a0fb448090072ba224dc41e48a5834a1f043f3883d83664b7c658440582ce10123f3c1a50ae712ec289994125ce29dc3f385728ab71da42ad98e68eeb20f404893a31b4e229468643078f6a2bfc61f8ce30616105c3ba88a70dca4bc49d595150ada071406680d3060e36e2452c7b53406666418b8a9e907b067c5ce8aff340635f40b381c71a36033476a8a3d1b7222b4bd4883d114a36b245dcc3f0082374a1a9c353081a01b47704869988242cc6c8485daf521c14274833721b920de14783ec8ee32d143b88b1c86a70d4c6ec457b8af650da41ac31705c903deb6380f690570c5c0398f231e563cb478f82630d551e3649387288b0b0cdc8684561872a1a1403985090b0911664158ac686a70d4c206806d0bd60f4c5008459034a1f041f48ce7068a15842d28559138a501425f88c725ee131c26293d50ed22e842d18a431606143c97c830b00e664547de8dec868b1f040d28bef07fe4f64250917308d60d6c1d284c72aa20cdc1a245618f8206944638ba10ac25014295811f036615c496f94d928be03da2b0cb031baa310c4a88db088b30d4c500840d00da0f4c22c85a5280a15840cf93d9118e4bdcca081b3074a13dc09d878d0b463c8c1b0980c8f1b2ffc5ed8ab317ce1a142758b8a8ac3) (q (ReplayFast.packedGroup 6 0x21ac0b98c372ae604ec1229a2086af376429d8c42854f03dc1538afe859f035c6e942a781ee0a8c141807d00da01ac1e98c3f1baa374c5ce853b314a0c2c6c783e919c50a8e036828300fa0e4a141c08f01ee201209fccaf129903de07b87fb1bb603dc3fd80d7188a0244047813f06e201b414187fb01ee311406b8dda850756340bc413f8ff603dc04782a7027e31140208dda827f1e2415383e905061fec07b806d00d60f4c09f8bf318fa2bec68282a31cf504fe1e98a3f17462c14674813f1bb50a9e1f481a505061fec07b808f00da56349d18179074a66d429a91170a32045415381b31a16341467889ed02761784c4742a3861614ea141c0f70ff6377207bc7d901ee0946047880481ef0b3c1ab82830fb2023c29a996501ee094420392872b59094614183570a6a659497b82cf011e1f6451a806d0a6203dc1f68c0d00ae180c20485790aee5144151803d2d4257f41289848854706cc3738fab29cd03de14183570a6a659404786030ae201b42f583e919ca0a8c07b42a787d206940d9803d04960ee48f38fe3055e0a9c90f82cb22cd0a8e1f4874309720cb47d583ab054503de1ab82cf0a6a659497b86030aea01b425981a5024606cc02b80f6898b06cc2eb895d0022571a167c35700da0b3c252d965022e37a2167c7d906ae023c25283e9100a445c16744a58fb20d5c03684a1033e0a0c047880507da14d49d1850d077214641d28115036600f41258ce486af1f6404788050f6e12941ab828307a627a443444b39a9a1cb46fe44a580da0e4e4638178860f0c1c54f815108822bfa183c7b52b72229c9d587dd0ada1104183435786ae0a0c1f48b0119ca0c2c3598c4086af01b41e981790b5656341ab860309ee1ed43ba435780da05e4ac683e90506023c743847b11820c343ec885c85070a0c2d687d9011e4f82141c08f06ae010414187d9100a3c0429a860325ee163c7d6960912764eaca8b8c4286af0d5c14187d907a618fc1c943578fb2023c402878906ad0ea6a588cd286af023c3ec88052b1a01b40d295270365016602c805d25a50a0e04887d9011e20143ec83570506023c1b8d117059e0fb21abc08f00da05e4ac688048507024404787d9100a56349d183e9033e01b41e983a5336a05e42508535222e0ee428c8115036600f41258ce70506337a125c357133905e60cf8179003615f20bcc19f0afa46bc005801900ae0df20b0c5a3072a5f347a489570ada5802080c5a102f102d62819374811f20040478dd5011e0f9c40087ff07a60dc408080b5126a639c6e98531126a5b0c6e1870f12ae23841d440b58202023c3ff880107ce0fac215842d00da0f4c0b0824b0bd602d2125c83d27765fa441541619002374a080c26f0f02200404798e708424442047c7ff011e377404783eb0ffe0f4c080824b02c214c449a96c3313233a436787d112ae23846e483a98a5617849c3854b02761124976416184960fac400842b085a01b42f580b50496040404783eb07ce1ffc036806b07a60584c4c86cf0fa2254c46189571192231c5d18b0512f236ca0b0c8c115be14240b0424b8202023c1f583e710021ffc036806b07a6659427b826f31321e040b083a90d9e14c404c87d104961294c3091288753659427b8101011e0fac1f387ff00da01ac1e9989902c21b3c3e888c712aa24a41258afb1c9e1a14c8d424b92a654d46d94161918233dc68295350f72254c3874101811e1ffc6ed40b58b4a15644638160811f0f9c216842100da02d4250808f049604041d4852b10a90ea65d08d9318860544aa2819b31c9092e6ec808f87a60f9c1f580b5126a01b421083a9020214c4b61824b0d9e1ffc4008701085610b429594050246015c25996c31732287440f838f072e25746bc8ca30366612404796a0896717843b9978a84971e2c3da88c113da1a14a4785e1049633ca1d4c101016a0fac67286cf075112868b9811709410ea649a83e7085a10841e9852b0942048c0668dc50bc265844a692f1173e31046c8815130650406b3f80b587ce108403680b502020ea46ec446bb0fa2e821d4c8c70752310c82f8ba082030404cb284f7016a16b446399411b7a0db46d841019bb202d61f583e710021ffc215842d084201b41e980b50966040446385eb075211ac6c58c3b12622e62125c8c113da1a14b1941018f6a151c141870f129a4eacaae88c704961b941d492e7020111ae2d2855902c10ea60cf928900b215f205ac3e707a60ea4cb284f70b5a231cca0826f016a20546d443a987d60f9c1e9996509ee53a42d69941075209bc57d8e5f1a060c3c4a843a98b5a65042f08ce50d9e0ea4cb08b1b18a6385c4a680d333c90ea6a7b894d275658d47f38d5082c34c3429f80a90146569c02c83a8816b178405a4125aa6a254a05ac7b50b2a1c3c297894d0d0a4eacab895451c1901b62628125016a0584036852b2cfe0dfc53b811f08d64f6408144c5918e049405a816100da131477088050206367c9ec8b930b4630d457a8d970efe054428486851e563e442898d98898b04940b08da0824b10b4092837f8a56049a162c5ad2bbd04961f587ff085a0f9c21080b5070601b44638125058a1314d0482e706fe20f40808b051b6631146df96390c0904060808dbd1b62234c58141018f16040456d8af915ee1b3c37584fb0e4104063da84c71262) (ReplayFast.packedGroup 6 0x3dc3038529024a4e542d28afb0b1e067c1e981b1038e1784c788b05036604ec2a741c787a61dc20d8c05d272a15e40cf81c90b4a4e8c28698f1074a3b8a092c05d272a169457d83d3167e2cec5308b3c81ef03dc0928b92821f1e14abb961081ef04945cf805d255204940d881c7021e03dc5ca870b07a61a14128876b05460b941a98bb685cb3f0c36e8b7a8547043c5a682a304962d52151c7b907a6443c4dd425180ba4d7c1258781336a0e9491b93273011043e02e92a90c0e4e5425785bd0a2615e42c785a5259a0944066831707a6043c5d48be517ce3f6c5ef410f862e0f4c1518b890dde043c46a88b1336a104a151c6851f862dec5c58b8316f21e3c4b7425197b62f645d38bb5314e2f4a0e3c1b1062e04941e981c704a203dc5f28be714aa2fa2128c3170a060174954825105462d7c4918b5a8547137c5d1425197ba137c5a841c78362049402e83d30c0e4e540cf85130af2163c2d281c904a20f4c18b8417062e229c45490a9271e301c37d8c04836306c40928307173a0f4c02e82a301ee4aa41728313063214a40e38bb72fa62e0218cc2e517ce2ffc29481c686272f6c5da97d316fd0c1e02e81b126be092c98f42e580ba4aa45ae8b5b16a22d645a9852909fa18249368b548547181c9ca84af0b7a14a42d28d7d17fe2ff45de8bed0f1e0e240d6425197ca2f9c5f4861117bd06c609281b0838f13f4069805d330d06c61e9805d0c0e4e5429485a517fe30045f6861117f904960e3812500ba4aa40d8807301ee092c3c097b91ef246bc44090e9211106c602e81b0838f01749ca85a5072604940e380730f025ee47bc41c780ba04940d8d2a91b2d06b63b985e12ca60de40674125835a071c0d8805d07a601b415180f704a231cc0928c2a84a301b418b815105ca0944943935f1b210a8e1e9806d062e1c2c620815105ca37641288ddb05460fa46c842a3860e4bca128c0730b42529cc81406d80e616841ca806c8497017407241ad87a606c402e92a9038e0c5c0d683e9186e0b946c341ad80ba4aa40d8908d035a0c5c38583ed26be0e942c241ad838e06c418b805d25520f4c61b81ad07d2092a0d6c2e5035a256c708424b80ba4aa46d883d301ca092c12841c780ba4e542bc819f038e1694303851328c10a0e1d299b5246d094667e8c6d1c9e396453a830b0f65092e3da9a011b5d06c602e86070a524e542d28175b1ce515a092c3050dde22ca07bc05d0a26181a05eca4f15d902e623384fd0bca168c0a880d31f361814aa787a30b7d028e1c381531109023e3c5874680db1424c8189430d0a2db4455405d80ba023c07b806d00fa2e4a036c28304a1017605187fb00ba14c40ba816d01ee023c036806b280a24d429588a10af2163c153813b007a06c4b5094bd1f8e02e40de804102a238c472097b929b220ec053837111c6040c34740b981ee023c61a816d00da017429589350a622284153803d29b2029c04780b907da0c7c147821901461e0407b97b92b8e1fec07c84a127b2276c05e8103074a3fa48df91f1246602bc18c40b980ba023c07b80a3280a15e49498c348147017407b808f014602d60208da0814701742958531126a01b445082a7007a3f1c0d8808f14ee50142b8816d01ee17aca6c8c35014e146419680b90326336c1f693a302060e94125405d850605b407b808f00da01ac2f58805054602d42d2930d2f2e231c05195810032017402c92cf0f0e1f943ce879b0f2e040c22d90e3027606c4a2c89c50ed228da05ac0f7011e2bd407b808f1b4201b4035808f01ee05d414182a31b3e5ee41e980b5118e36146cd8d970f721424092870e816b05d407b808f00da01ac1e983e90fce336c367830f0fa2255c41f80b51b310a8e036816d072603dc0478c3485071fec0ba80f7011e1e246d28da107a61b4a0bac08f1b4603de0ba80f7011e3b841a2808f01ee0c4c4028ee100da0a8c0ba84b30a620f4c0cf84a1190e4f644ed83ff074a0fb40d995fd063e66d4a02852b126a163c3c08b9f050647a4915830331d90a0e141841323de47c445587133012230c7f04313811e03dc151817506263b841dc4313854601b4252831289673b845ce43b996ba66bc601437192060fb418f979286270a8c28f806d094214c407b808f126a14ac28c811515aa20143c093d9074a66d46ea83131cae39a46b584fb060647a2189c31306060a0cc77922a862747c48f787b131dd0a0e181871731de48ca0bac08f06e203dc4028283062605b4151853100da01aca02852b114224d42bc858f054e1e0409d803d03625a84a5e83b909660fa4620815102ea212497893cd1b2112ce0b683d307da240cb4083a5336a143ca4b43b98a6201041ca8fdf270244845e88c62854f06cc26285d70016571a141c16d00da01ac1e9819f05064f64cda82a6862703dc6e983d300da03dc151808f100a0c4c0208c3e862714c40cf831327b2394c6be85a129ba0d821b8cdd900da023c15183d30082310c189c39500d6067c153c41511564ffc0b9d4dd02e50a8e141807d06262a7c151831316010a8e1e98313054e0a8c1abc7a515e50a8e151831315750a9e1e9806d00d60a8c153831307d22aec56c853a86270a8c141807d068a0a9c18b82a300da01ac1e9835706e20c4c62083e902a211046724371862e0e5429d99031156230ca5493ff0ac2)))) (q (q (ReplayFast.packedGroup 6 0x158c61e838307d60e642b18151194a2bf46e584b18d0e0c5425984b12bf5158e2ef875d1576302461f87910a162a2a22dc0f707362e6c1c197e101ee0e6c1cc8b910bbe1d4c1f597b716c2263c4c88a9f173a158c34383150d3a2e8c25987870bde0d7e1af86a90b4e62a422d475381ee0e641cd83830ea62e843bf8b393226320c73e985919951dfe62181510efe535c655807116051dfe57d8cc71cea1d7ea43940125051d4e07b839907060fac3a9875f322630f40a88ca515fa57ec6e5475f8eba3f7c55d8c09187e1dfc2b695fa8ebb1e8c705475387320e6c1c1875307362e6a3a9cb9d16c22e6434387730ea64a2a1d3d2831d6623dc2628c6a81ef014c07b83a6810b149c04247479eee10bc7aa4729966e2fdc7388cc91c4204f464043af8d2a24f4c8241858276483207bc3eb342a0e7c1f597e1030a03dc1cf97e107060ebc6bd8d712a4235fc6bc807d0b2a61ec6c143af81ee1e041cf83eb2fc20e0c3ae8b011b2232a46e68c411ba6376418a996500fa5bc40ab84f71bb610942179205293e1d1c8fa896112c60ebc3e68891125246cc90199b30e521bdcaab475d81ee1e041f597e107061d743af8423085e5bc4c8992628ebf1e041cf83830ebe01f4b7884250f1237546e191391bad1e263c48cab1b8e3774343859530f51e263c487ab194644e465647ab862a1a1c90087a9918e1aa23c4cafb22722c123afc39f194a372c57e9913062a1d7a3aecd8b0f52364c03e91391b2903de1cf83eb2fc2061485b838301ee2bc46be875d193503de85b87ab01ee2c046e28c412a82374a07bd0b70f560e0c2cd878f0efe2a1c07b8dd513b22c0a3bfd0b715763f7c3c48c3e81ef1e3c2cd90b7070603dcb4998f113b25fd207bc7810f6603dc2858afb159a1ec43bf47b38f0210943d998e722211ece3c0850b159a63c490287b185fe2b823d5cd91193a35c4a868d8e830b0c8cc0881850c091ea67118e211bc2386cb6d87a3827606ea3cdcb610736326a3cbc68f1e59158e3dd8b9d16921a1ca51856329dd1e462cd86872942197a3c4c50b2d251e169e6815130411dfe10c87730d0e485ca68920e8cab142c32a4717956a2acc38b8aa08eeb35f45578ae9167a1c8459f47718f0263c45708aab15e11dae9d48b448e2f2a7438b8a988ebf481421292168ebb142c6bf859b30121a1c2fb8753a6e21eaa3a3c1572636503a38cc59d29324a7438c4721921e2254a07471782ae2484a0745a181a2168237dc4f7024d08c6118864d137d1b9e50898da896712cc89546ddb2be300a369ce8b1ad63a1c6ff87952c9d1b364de89928d67057c2f7879d0cea0e8a347cf37195268a46e9467d8b3a054442997108caf635c60244a58bf223cc25299832aca378a252cc53094a312a32ad43d0bf1190e5a68b4716be58d45ac404f9382270c283850118d6013c63a463f9ae252646874433864a10ca319cbc32cd22e32308cac5157a2b1c55b838d2ca5182641086a92462109c90e455b8dda55d225bc0d5096d1266474855a80df1aa41af806f09311236bea848c8c0b673c08e45e59e6a43840838fa68b7f2bfcc798eb715ed16f66c894251b0d153ea2d8dac83f7153c0fd84508b4301c418a875c8b0b14fca2f44b78a021bc425b457f83da4f6a2bec5050d0a4aba2b9d2cb1219159e8068feb0f4e404a2b0d2552435156e37990d28a9f054c3c8448586b6195441342838bbe0a0a0cec70b0f51030e24280c2825f06740974451871e1142081d9b50205152e319913c8a7705a4bf2450d80ba1432299c05d037514be0a988cc8a3f01746f344ed845a13b228cc6432ea5143e0b68f728a1b24d44cd44eb8a1213aa1a4c62b0691089611286568447086411144c7858e231223cd95b08f113162d38838896710bc86c410f81b2043a257c0392219129e3a9853d251627fa252d529293d1286147898130ce120222cc42d13010aa614781af120e08f6094823d275d06be1548291035d0cf67e982b522a904be19e812e882f229c2b392f1275616e42db976e880b4b34202917287db177c66143718bbe0dc21dcd71523f25d5a1c9c19b117d0de6c018589094d0dc68f980ce86af01cc0b74353a9124ec4c8343198ed263720e3c19b01a2071c45f43138bbe2a24b77430780e6141c0b742e583363b649e642a382ea430a141d2b72911094601c91308497142403988c329524ffc0b7897883935384b7741c7a81a628a0d8c377321905d640b87f4824b4e1420d40bd84423d2a058d21520220a548f1405d80ba5bc402e964d00ba4aa4058893307d6181c07285130f020494c7880bd15622a9c5578ab303622a6a05ec05d07d60f9c0ba80bd16020394c78878115fe2bdc56d81b18d0a1b3c93a89b524ed02f65638b2f163a2ccc59e8151017905d602e80e531e21e049ca8579033e59cc0e4809d0e0a2c142cf9278824b02c4499805d01ca0fac0ba805d01ca1e041e99137036204944f641b199ce049618799f281ef639c89b40b1816203dc57a40b181ee2a7c0d880b101ee017495483d3024a071c1258afb1602165c1ab8773072a17845618abf14761ee40b0895713762384243854a838f11645a0412581ee01749af824b024906c602e93950b4a181c05884af01ee04963c098f1050502c607b812507a602c41e9824b15f62c045308b04816302c45a0412580ba) (q (ReplayFast.packedGroup 6 0x11495f46ddafc2102a274c6dd19150f960c283eb010a0f9418e80170fa210d41f983f909d21ec43b8872889d30fac04287d1086a0fe427447d1b3e20f942138017010a1f443d890ea8fa30fac274c1bb02760f9400b831d064a0fac04281b7032a176426384e88cff218c91743e5830a0fac04283e5036e06ec0d094d9029a07b471343e587d60214218843b0fd20f942f7872b0f6606ec07bc04301ed06162f183eb010a19fc18e843b0fa2061440187d7836e1b7ca199865257e33d416a9a07108d1f461f59a14830b5f843e88afd1b9a373ccee83eb1b1a30f468c8d7b1b82066c0ab80d1037e215c0c281ba8fa3677404283eb0cfe0c7421d87fd0fae39e45808c410fa235fa3ebc67f063a677404283eb08761ff42f181b7037661940ca813b0fae1f746e396f518851f766f9980912291f5e2ef87d70fba359468b8d7913ae370a3eecc3b2bda30fa3ebcafb15fe25dca828505257e681c57b467fafc20fac04287dd064a19fc40187d708691dc63d887813226684c910467f8fba005c19283eb010a67c40db81bb032a1764263813b029213a43d88dcf1af65b746e644e989d231046bf96f51b8913a63c084e9084e19fc3b887e51b0113a63c084e92ea645823b8c7810cfe1dc43f28d7d2bda35e23f2c38d244246640fe98ee8fbb0facbf085e30f651f5e048840a8fa334744eb8dd28f6706dcbdb996f0bae0a3435d991920b11ec6c488dcc8f572b1c6478c6b191230b44fc8c8a8f5338b458e8e251c5234d44fc8e128f23021c54b47178e2e2a823c4d189246208d47bb47858dda5924a3e95748eff0174cc847178e2e0e3455843e5810a0f94c02985e8ebf34cc58c80d118a11d7680d84308d67142c4ea81c31a4119562cd85df0ca90fd61d19a070b5e5cac1fa86b28ea71a1c90e448d80ba10c421d87ff08150bfe59d8aeb165a2cc424682ff1c0d1d1e21384e88e3f418c823821d207513a685c90a7043a43da04ac38d2db500de07993830b2a00dc6168b29191100de3bd80371caa35f47338095167900de38286a9006e13a484147199882374c6ed89d516011a466ca8d911d7e35c22f1c3eb339516c657587211685158e7148c551782388c70c8e130b36178ca5a408580a60212259d8750966066c5d08071296a21649ff817b0b3a373a259cbc11c46379438c8d34891f2004072445f82a2521c94e81c088b7177cb058656875f4d4c068869086bf177cb058ba2862b24cc5dd4085810a0c941f586df2a9233d209ecbf917822d7455989d5180d03de89982d4810b021404893bb2855021604280f7073232a41af808501ee0e641cd97e1027a0facbdb8323302224d4298845a827b374c1cd8b9f027a0394212842f16020c5486a413d870636446208b01027a37121afc08501ee0e641cd835f19163a047438c03199e1674bf08e29033605441c183af16820c8cc08813b10da21249ff92f111ee06fc2fe80cd30750ebe2ce807110a64a0a1afc0850706604409d835f1b9a382c620435f81ee0e6c5cf808588be0ebc07b839919560d7cc08832307d603dc39583992fc2123c042845f86be604419180f707320e6c22f43af875e604409d80f707320e0c2598c091c163292259c35f30220c8c1f580f70e560e64bf08085091f210ccf181b732de17342ec848f07325cbcc3b448fa15e5e52042c35f01ee0e6cc0894d919820c8c1f598650e560e640db91ad010a173495f81270b621aa4021851706d70dac47843af86be604419180f707320e6c1d7845f926a14c4b63845ba9b2451408e96d5024d0ebe07b839907362d841af981102760c8c1f580f707320e6cbf08383075e210ccb78b9d0d0e2e440db85d90b9a1cac5cd859b30f62e8c1fb894133590ebe1cd8383173a2e643b983af270d0d7e07b835f08b6123c1cc97e10966670c22f8c151966606c668445f86be12cc072842f338603dc22d848f0b460e641cd97e107062c0c0388d930f0a32246478687062a117c63a97a929c512ce07b845b073212cc65544b18e3e31aa247c39907362d9c5598bff062a1a1c4638bdb01521aa403a874688b7116c1af80f707325f841c184b133864bdc2b1848f181224c4656448f8b461a742478c3f188a1a1c18a845f0a2630e2247c5a51262123c40d469d8b461a2cc3d8b048d171a1c34588c71655158e64e85a5091e231c6c344b188b60d7c07b83992fc21e0425884b3181224c46518cad0ee65a3a259d7e101ee0e6422d878106be0e6c1f585630966639c89b87ff107912ce07b83150d0e0e643d484b28ac71e04c788aff118e1a1c0dd95270d52358457b44b19866363c64e8151301657ec579445b86be03dc1cc839b08b60394212842f153e231c054893688b70d7c07b839b2fc22e445ce839907362d841cd83eb07061a1c5cc8595036e61ec2ec94f917450d7e1af845b0ea603dc1cc83eb2fc20e0c2b18b39190639f466581510961158e2b18ac719123054941879111ee15b4c0f456382a25edc2b194ef0d3a2cf45468a8f1d1226642f7879d1caa62a40dd469d82a253bc940869d0a164a0c0e18c988d3b261c4c28b2f168a4d8c2f7879d25a262a4c3493088ac72c74659875f1c490d7e22d875301ee0e641cd83eb2fc22acc5b38bf9178226845ae8bff134627543438315180e12ccbdb85ef0f3a0d7a22dc75301ee116c1c183eb0732) (ReplayFast.packedGroup 6 0x61e1f597b703760214d038a39272d061603283eb037604ec0db85d90b9a174cbf08037010a1e741fb8095086207943fc82f1063a1a1c372837712820da448e82d327ce1b245168723125a249c9e983b100df2fe45598bf10a1658a2032c3eb036e1734bdb870b006e02149dd806510061b3404b817f307e01ba0bfc1bb27ce114ca578cf531521e643e4406f810a00dc1f597b70376019438593bb0d9a200c04b806f027606dcbf0817f0fb606145aa8beb13aa2ee20c2c3eb03765edc0429a07143a4e5a0bfc6870e1605fc7398e1d0d6631f20bfc13b0bc21dcc9c3892b11b21e1c97893ab012a18cc321409582be16bc0c3819080df04ec03787db15f6514c54f406f956a2624d05406587d606ec09d81b70bb217342e997e1006e02149dd879d07ee10c40f287f905e20c7434386e506ee25041fa8369123a0b4c9f386c90e462494496869527a64d649c38afb009e4a0c1cb807130d631e2027c65517d500decf88065010a013ca1c80371afa01bc5878c4b012a38044638deb00e614240c68d2c812b0facce187ff255262242878dea80df0194042804f287200dc6be806f012a380c626981b2fc2379204ac04f006e01940bf8085287235f403783eb2fc206ec09d81850f6a02520c2cc4f162637bc0a880b9211637c442585130d2a4bdc9c38df482ff231c02740958b460bfc205839703c901be042943907d6670c3ff92a9012e62241cb86872919019601b8d7f009e00dc04294391afa019403783eb118e5f84042840b091a079418e86870d52442a037c085287235f41f5807d33861ffc5d692a9012e62248ac8ba70d0e1aa4c414065961e2a842d6807d32ca231c2898b1309ee2c241b68b0a806f67c401b405b97a627e45c14037806e0214027943900b6054c0328b41191605fc3ff8e8b0f2a35ac36985c52ab1019602d8037010a013ca1c83eb00ca231c2d1838f0f1e06dc0dd819502765b042588c8880cb016c01b8085009e50e459e88c72fc202545978b1d14422d1202dc037009e2c0c0328c0300fa016a032c04f00de1f64032406f806e2c0c027838b00b6301a01bc04f006e0614037417f82da0fac04292a902fd06161f581bb027606dc0ca97e1118e06143ff83af07ca4ff462043e582a632347158e5927c64a7484543af87d6231c0c287ff00c906160b6808502ff061404b406f809e00dc1c5805b173e0196bf08085091a102c00b838d21d5016e1f5804f036e174c0dd97e1118e5edc04294390bd6178c2d696f1029265043c0802500b60c7400b842701e60ebc03284c71dba1c7a02dc1bb029206dc09d85d70ba66464c3284631da24afc67a817f0f22016c996806f045e679a1d7c5eb010a1234205831d002e01943f2438b87d65f8403e87ff012e2e7c5bb8b49075e2e4217fc085091a5af400b4037809e0214a1c97e1006e02540b688c7091a102c18e80170d520e2c3ba87530b6102561f5804f036e17642eb88c7010a50e4ce187ff091a181c9ca809731124564289857707161aa43f8974522d6147c4f595eb31e219fa01bc04f2fc20fac0dd813b012a2c143ca8085287206dc0ca88c7091a0c7400b940f0e2e25842d6996504de230cca084f715f6184401b82fe812b0fac03e99c30ffe2ac457d8095012d079604281e4830b08641c580711215025e04280170875013ecf8804f030a025c1f28097030a013c27485df2fc2116c2ce84a5191a195c715445b96b6116c5df43e5966e37dcb5b8e811d061ed43ca87f4874f1f740dc4097809e37340278dd9030a013c0108b9f1b22635c620404fb3e2013c04b968d030a1fa404b8c3d074e054c1c7804f012e5a341f284c516723a14a2d9565217a3942262c3a7012e013c0c28afd02a60e3cb4683eb203e1ca46e88d190f9655621d3c04f012e5a340c28bf9155a2d5c5fd81570f6a608a04bc0971862025c1d3859b009e1f9c9d48e02896702143ae409787ca151c3d88097098a2b1ca128eb718d5025e0a9838f0f1e0fac94b994911ca14f44a28893027600b43ad928d06ba06d431a819527421d62027c04f1af6013c61e804f030a2e6c1c78085012e1ff457e8d1901a2419ccea80f2812f06141f2804f1736054c1c7878f09662bf42de93e3012e372c42c85a7049636aa2dece1f28b6250c70744b3834a580c1f986dc809f013c618804f09660fac2df85bd1622283469797e1038637922dfc085064a60ba2dec59b329623dc9ff88f325e205441f5808515e2521c00b985f0fa112ce02783a78b3606141f58b4b15422ebcca58b7911e64bc4b3496871749013e1f287b1096613142cd8ac7074e50946448c6b064a169c027883927ed131655d859b284a652c47b84c5186d12ce1f2838f010a43dc3fe85bd07d6061458197e10966005c86884310fda23bc879875b0e2a37522dec38f0b36635cca58e0b11ee04ec461883927de16fc2d385bc8f6306145a481851742166cca593bd0f611fd664095591abd1fa65868df91bf631245d587b502a234aa3afd3cd0ebe07123f3d94b11e64bc49d597a32a76313cc0399428fbb1b7cae847d1b2864f3469147b1afc22a8a394cdcf1af62e6cb218dd08dbb65743e0990f28be49f21f2c3eb010a0f943948325100610d4cf886dc8e530f940c283eb010a10ec39488028ee337746c0888918851ca60db86df286606ecc328cf529b2))) (q (ReplayFast.packedGroup 6 0x10c421d880307ee5f8409d87730bc24e1c46c869511ba4bc447a8953006e025404c812709ee3ae461e4037802e60440a48733010a0c8c04a80990192049c066989b09ee211c75c81b719ea065436481bf0f9e055c3dc8de0802f016401b93bb18860fac02781b7032a231c0429439006e019402c8b0300de0c7400b805b015201dc6ec845f17b62e2c4fc8bfe80ef301c74583971d5901be1f5804f036e06540dd97e1118e0214a1c803700ca016458193bb0d9a031c3d4806f00ee3a1cc0d8bfe80ef01dc6018d6b116e395a03bc7bb0f1601dcbeb8b8a80ef1e2c4fc986f17b501be6038e891ade22dc72d405980b2021401b804f00ca50e49dd88c7157631046228c3f183e27e461b406587ee1dfa02cc04f00ca005c18e805902da0214a1c803707d6231cbf081b70d5202a42ec94f900de01c43cb406f960205b405486a90d160e5c34e8f5d00ee2c5a032c059006e0fac042804f2872402c21883f702a2231c0db81bb032a04ec03281c110b2217c9ff8967211601bc28d8d471cb21d34729406faa2e36ca032cb010276231c0a880650b4a65045798ae115f22bdc5278afe80b3016407b803707d602140279439118e5f840db85d929f2016c037851305ce109c303406f91be2ddc068823a80b70fac02781b703425f84463831d006e0214052405981ee00dc1f58085009e50e49dd900b08620fdc36697b7012a61940dd806f173e06dc2eb9919037604ecbdb809530ca01bc2e988c717464e0c02c8bbd17da2e1c5eb85a5011e65045f14059aa2e258c43f813b270661942f5805b0b4a5f1c0b482092d6609c402c879f0f323354c9482d081ef03dc18e8085009e00dc1f588c72fc206dc0d08a9f014b178c0af96f1058a0294213988a81ef0fac0278037010a50e49dd900b08620fdc3668a9f2cde031ebdb809530ca01be2d68791272d013e027803727763104037804f1b9901be027806f1bb102560db81bb0f66174c2e685d901ed01be04a806f009e031c2ef83eb33aa06dc0ca937d308a39aa063c03727765f8438c8d90812b013c580406f812a013c0b683eb006e01bc1fb85df010a10c40f2831d160201c433e8a190b42347204ac3eb006e0fdc0428431063a01bc3ce804f036e06ec5cf809507461464347910a812f119c27e846480df0214219406595f64e0c582404f809e00dc1f5808527765f840db97b70376174c2e685d700ca01bc0bf8097064a605c36f99d5286610c421d986505aa33d426882d12e32010c423855309ee0a341b98137018e1e1c0c28c831c462fe4beb8e84830b03cc2cd81850bfa0b7c4798c2d2a16354a0c2cac70ed62aca04bce7d167a3954283809682ff0fac01b93bb010a013c032806f036e175cbf085e33382571c27b8187012f39f46448b3d1ace070c712406f836e175c2e697b72fc265c473e8c89167a2a3c6b38e2502fe59a4b128e7480cb0fac0db85d70b9a174c0ca81bb2f6e5f840278037010a4eec03284b300de061404b83250dbe6754a19843b30ca0b5467a84d105a25c6402188470aa613dc1468373026e031c3c3818d0322168c57e82eb190a31946148c51011e31c2175c0f302a20b7c3af8d4511ce353a0c8cbd517f60c545f08b85011e2ab20c6c59b1d7223cc97893ab2a2e06349d08c44831b2ad43198b5e812f00dc027806500de06141f581bb027606dc0ca97e1010a4eec401843b012e0c740c68d191cfe2cd45338c7e831b177c0c68c01177a582c5ac418d872e382c304418587d606ec09d81b70bae02142f199c12b8e13dc0c28187864a1f5a0c2c13d1b9501be1f58065096606dc2eb85cd2f6e013c01b8085277601bccb88803012e06ec09d88030d9a05fcc1f8c0127062fb2037c3eb036e17342e997e1006e02142f1815f2cba16bc95e82eb0f66131c3a3801680cb0fac0dd813b036e17642eb97e1009e00dc04293bb0f3a0fdca2a843103ca1fe418e8377230624741b482d30d9201940c2806f1aba387c59a8c7f0abe2fd2037c06f155e2ef45c38b5917ae141c0e141858bc66704ae384f7027a387cc2a8e6e827b54146e14065a8aa0fdc1fa93e700ca01be1cb90ea80cb2ef4c2a8bec809f1c2c01b93bb2fc20194027806f0f561ea46ee8b0313aa373a037c0650e1600dc1f5808507ee10c40f2831d0d0e1aa40378397243901be1f58085006e0fdc21882f1036e17643ce87f90dca079434381bb063a5f841bb83690ba617344a082d30d921c8c49693d3009e01bca298bf91566166c32f406f87d6021401b83f708620bc40db85d90f3a1fe437281e50d0e06ec18e97e106ee0da42e985cd12820b4c3648723125a4f4c48e870b00ca1aa402785d70e6601bc2f195c709ee17f4c899128809f01941f5870b010a013c401843b012e0c74343947e809f0fac0dd813b036e17642e685d32fc200dc042879d07ee10c40f287f905e20c7434386e506ee25041b482d30d921c8c49383b107d606ec09d8085006e0fdc21882f1036e17643ce87f90dca0794343831d2fc20ddc1b485d30b9a250416986c90e46249434a9387124e230c49688c927a6247438580651232175cbdb804f28a6052c975862b06921d8c7ba92d12d3219d427b858f1d722e6a027c6870e662bec02785e32b8e13dc75c99132822392a032d7e10e1600dc1f58085277601940c288030d9a025c0c3983f0279) (q (ReplayFast.packedGroup 6 0x502010c2a70bde074c0d287c100420ff4c8a98530d8233940eb8ce7005a2d8c0dd8289032f2714b63402d849601b2010c02119de30640e9802d16e6069403693a719be4a2c47992f1032d008660c81d3054e0a440108cda8523335ca248cd283a7306403681d319b2339c67294892c2e335a0e9c14103a63362125c1bb338204ec6b28cde83a701b4125850b03a63392125c2a719ce338c09a8cdb01ae092a09ac7fd0269092e07c806d15ba15020e9c1c319a5065ea4c8cd282832dac016c23b19d2065c0e981a5075a00b41fe99150282614caa886c125f6092c29f88ce8497339c3c089ed205e58c460c41d7844a336a0cbcce503a600b411d81d7049601049d18c1d03ae092c02081970059092e0eb8cdb03a600b411d896d15be4bec06b8ab883af5a240e9ccd9005a01b467398d703330a9c0cbd3d9183105ee47d994a805b00b466b417783a6075c1ac402d80da339c01694db19c905060ef81dd13ce1f041e7402d8522336c1c3815300da1674016819f036a04ec1258176805b30641488cdb070e054c036859d252e23940bd802d19ce652c9d088f30332065c978814128ce211402589dd13c2203a16fc7a32cad092e9ff88f704950a4611d8ce90522339466b82b5983201b42ce93f10af2339cca594db11ee20e466f4291852201b466c98d719cd0a9e11d8ce88523339c672806d0b3a652c47b93ff27de04ec4cb8cd684df0caca0d424bb296339a11dcce719ca54ec0364233abfe110c76042098bae25aa0e0c52d14e23f540409397054d01b66708ce719ca01b4104813b27060702104c53319c107066748ce10382336c104822599ca035c60c420980fa339c02e81bf033e4f6446081b513fa04ec1048cef06de3a745b9420999ce01b49c396db11ba33ac4a997cc8383338467399c30ffe07020f2c85b10be23444b384e283831e044f6913682f323acaa2414b8636201a0a2d67b01530f24aca40758a0212dc2db85b514f215a4aaf406f990e662a036ccdf00da4bdc2958ada80db09bc460807533862dac66d85a519ce0e5403786850a1201b418b8e391f9e1f343c6406f8b4a336c039807508f601bc07c80a90aae306a054c05d02f206fc2a48f2480eb11ec03780f919ce017403a8b6b00e602a46848c1d091e336c0bc98e11e4902a603a8b6b19c6339c2478cdb072a0ea203acce70d0a142403a8b750f161e14669407599ce1694ca080751a021e2c12589610ab6334a03ac68509d6334a037c5a519ce035c66d99c3118201bc137994100ea1a1405480730172555467640a996ea0ba45b7407581ae336c137806f091e670c2d28b711a1243246be406f81ae336c460847b0ab24bdc24785a5272a03e42f5853f338265040a28c9101521aac649806f00ea3d74217836a828b035c66d83993382230423d855925ee123c2d293952f2e03e402e85eb0a7e6504299814502965a1c0db8b630346070423c81e50032554c95941e58732009c96882092d66622c21395a68383611c2aa41bf80ba0ffc242419181be15ca0c6c8a7115e232c9e99716830f0174c1b418588ce13e42cc8151129258da0bfc495093a16320b4cf77043e46aa09ecddb082e310209bcf071f7608e4806413382660acc1588fa082673e3415b90a28263107c24040f79f523f1411b8fcc81eb12f426840cba986433a063d0a7052267ca055d0b507964c4c14b811d1306333411282ab055e4402052c3cb160d02567c98f97054a3e32047c89d0c8e274a042d2c726dd01de963833e80df613c672406388b2408a02fd20929e2408a02dd0a722620ad47d340378f6a0fb200bc017006e0fac5b18ea880b3376c6208d7f11122e7a01bc3eb2d9200da027c59d1d7100de027803700b206dc0ca8dcd188237649d08b9e80b3005cc088323010a10c421d880307ee5f840a489e3339600dcc3287b3036e5edca0b80c9032a3b4437d80cd0b1e37346208e790bee23cc9789981037d00de01b804f810a005cc08832330ca10ec3ff8701036e175c2ec804f026624d40a6803d06fd013e2d6941709e100de01b801706460214218843b10061fac1fb85ef2fc26044c32872b00b2678c0a2809500ca013cbe380f5023a049c02f806100c613dc2c682710b1e19ec6218c3d1d7223dc4618c310eb62d22027c0170646604404284312fc210ec401803700b2210ccf198650bde0fdc3f5872b00b602540db8195028a0194be380f5023a049c06695cd00be018403184f704e2163433d858f00de013c2b1406f802e0c8cc32806501ea049c27b811d019a021421883f700de2e6c0a881bf10b2230c3ad8d7a80df4e8475c88f325e263f40df406588864f94012405b828a169c9a09797267a5f1cb6280ab0239016600b80370e560c8c04284310876200c3f583f70bde5f84c0894d90262016400b981129b233041919865010a06dc8d6857f257d0166ce786050246032cafe4037b022052401b8dc7002e0214191843b2fc210c440183f73022052401b8dc133d2177c02c8c7b1f5a311c1198c3680b3005cc0881490e660c8c09d8da9012a02640648127019a13dc88185df027a17dc47992f1037e15b40ab98090be900de00b9811028602144f199e933960c8c218843b10060fdcbf09865006e025406495cd1b26310c027cdbd1baa347c6d889f71b0100de00b9811029267a43998323010a) (ReplayFast.packedGroup 6 0xbcc61f4267802606146dc81411b3e0b9c6e1853f145629ac5348c873006039ccc5858902ce546495a83d31afa598c26186e9092e375a0c2c0130282367c1738dc31a3628ac164894705ea00841198b9d030a30fc0cf8c8703665f846ea97c71b1e5a8c22793b6830b28ac0a08d9f05ce370c164894704662e7468d80d9030a099c6d642c980260b9c6e18a2b05922bfc17482eb9d822e72174c01305922bfc1748d7d05ce370c0a08d9f145616749e482f3115630fc9ff8a69190e595c09d944085930ba46be8d1b0282367c06a8501059206349e48b9c85d3004c1738dc314560ba45ce8091187e3b04c228afe85d3004c1738dc30282367c51582eb05e630fc1748c87114e65e4cc542f385a2363cc6b8dd485d7167457f85010bfa0bacc228c3e85cf4a2c47992f11a360b9c6dc82f3187e0b44254819b1b1d0bce0a08d9f05ce36e494588f727fe23cc2c88091173a0ba46be83872cae4ed409d839c85d34eac4658d1b02ce4f649668dd7019a138a173d28b11e64bc468d82e705d22bfc1798c3f05a259a46c742f3a5160b9c175c8ff116205046cf809105ca2e72174c8ff116205046cf82e90122600c5ce8167279235f2174c1411b3e30fc1688d8f0a823752173c1411b3e251c45d81411b3e251c178928b11ee4ffc2c880913006039c5ce811d029e059c03590731af90b9620c83951ba50b4e3098698841314041888071249d050610482d3002e0b9461f93bb033e050400982e5187e0b4c68d819f002e00845158d8f05ce1c1c0e596d7002e00840db81b3085a010c57142e785ca30fc1698d1b3002363c00b96cb033e37542ef8b9d0b3a0fe46eb87952dfa1c8427b8ca70652048cb8495a30b3e1c140db842123c50b966ea8b9d002e00841688d8f05ca346a169cdd505a630fcc008aff173a374c0a9838f29b61e3ca12854f1b850b4e1688d8f15fe005c0108dd50bf6346a104c0170042082457f8091187e0b446c782c91afa67046e198e71baa164403342c9812230fc1688d8f03364f8cb7a92f11b8623cccba82c88413004c51582091d82370a104c017004237540488c3f05a2363c1ec87b90a8e37546e998e72db21c3c09d8957041206ca168c2cf2d12367a162cdd50bbe0b140a8971111e64bc4b0d8d1a859357646d642c5973a024415ac2cf187d071645388af25e24f4c76f81c4852f0f2c1254273802616bc04d8ed0847f0ac48a742178026017414881bb028e4afa049c0931b46024462199af1bb1044e1f48020813314d4cb2409381260e6c6c082972d12364a049c099195628e40488c431a3e024c6c081131baa08cc6e38dd90b2a1b9a089d0e51b9e0cbc68f80991956024c6c081fd0122310c00b802105e6421c51c82331b8e16446ec8a13071a455c8c9973b2a79024e0098a391412514c0e081130126062a089c099195628246d88dd50d12514c68f80911886005c01081471b623814a5e8dbc8193004c00b81c11139026600b802106521d9c04c823b022609cc11f866d2446282409380c92b461cf416d41138132005c1948767047649fc30b861302920ad410b812724460b1427b8d9330e2373c6ec8a95216e044c6ee42b58ece005c194809904760184064423f81320ca411f4297802628e47608dc70122310cb3f8fd91b9d08fec4d80c8847709c4ca382688127004c51c8081011a5102032c7bb2f5a005c01083d92a2e257c9c7870f1af257c461d402582a60e3c253401b872a52c2009c013056a0194221802527ca0b4c4b890e080270b44bbe82d3146a004c00d82c9036e067c049406580ca52941698025088a2034b13880680cf0f641b84065847601944f882d3004a110c9f299d50042019c17b82f512f5019e01280650a2a1334408823e80cb189c30c977d0dc600942218013088e4f9414b95c709ee204451a862b0c321df431086a105a6203493a901300ca019c2cd843f0bee086447a8695271e0b9c5328a8f14f629bcbe6883b0b662962173c44324ca18dc147868514be25f422684b5062e02bc8c7921705764792033c5dd0bbe29fa032d77d05a601944bf8a6305ce2a0c18b8a8500ce18ac30c877d101a485c31386210dc60afc1648297129629b493a42e785a62a140338a63004a110ccea92a7004227c417a823f85a618ac30c877d05ce08fc90b42e7900e1d044c642d3802e0b4615a86270c321b8cbbe42b5804a110c2238515099d0a9e0cf8290852f009422184472d5d08fe3a28731047d0a4602e81b684970a5c16880208477009422184471ded089620388092225075e2c8831283a70f6cccc4199a1823f74869419185a634c4010414187ce5ba41f881912df501b62f798cc80433394010819919ae05040488c1907a601b4b2f8cdb07ce339ccc98cd88333339c010814101220f4c036822519ca336c2cd83e7338233644f68370828305040368b6b19b233942ce819919b6339cca588f325e2074c66b93bb279a30620e9cce7047633a403698d705690666036802116d61674672814119b20f4c3d292f30332335c2f4878f276a0d8445588af1822337c09d88c327fe4f4c3b493050eb614f42fe848919b9050601083e700da339c2ef8cdb07a62dacb8888ff11624bcc20a402199ce074c66f81412bfe110c0108adb13be3b020e9c1d300da1e8c48a41d38a8e27b2016c59b13965222010c0210122))))) (q (q (q (ReplayFast.packedGroup 6 0x5640528017011d03de10c8ff31f6a3f9414c821d01ee3da47e04159802e00840558133011a005c25c40cb8f12032c11b82391ec5032ea42916c81570b3c046c017011a08640ac83cb014a0e6c055842b019600840d786bb077e1b8c1f381b3042a28520acc08d015610ac00b8021047a0294046839b0156005c21580cb0432008498093030a4242d40f982790c264dfc11898e706123d6c8cb822d241d032e10c80ca8157029410c80ab01971aa404d8670815702ac10c801703e202ac0468219002e44b44788983023902ae10c8017052e0652046c219002e421c046801700423ebc04680a50432005c44e967f015608bcc2e8210815722749ab408d802602ac210801f0432005c32480a500425a2476080cb05b64bf4ad184d310460474046849f08c622d411740ab8026007c10c80170c92029402e80210872013c055822f2d123b0416d92fd1306134c411811d011a118c10a8171152a200a055c0a5009e10e410c80170c92005c010968905b64bf426888230d5502961748159014a02ac1978017032b05ac01040a581560cbc10c8017014a0082055c32f0432005c010815901560564143832f002e00841688195086d0b46212832f002e341c0104287865e086400b9087050d05661f3832f002e00840ac82d108560bac15442158c261854145801504290bae00b832f0432008475180a485a30cbc10c801705a23a8c14b42d1865e005c01082d1120e05aa168c0171f5e0082143d43b05a210c20acc15904320cbc3a84159802e0864843832f045e540400b8219210e007c0ac828705d6191c35395eb2f5a0322175c32f002e0b6c01042e98026007c50499c103810b462108017004205ac0cacfaf0d761d04987406388f61a92027c3e7002e013c9ef86bb019600841e981950596018a0cac0170196013c9ef86bb084200841e981b3032a067c03180a12186017475e82d11866364c9d08b9085a309dc68f8c1f31ae2dda027c2d1002e008402784590195013e17480170c4a032c1f382cf258e60c41e586530596028415a800b007e09c437181b32f661ad435c819f099e13dc00b80210d92050485b82eb009e364cc9c8c42809f0bcc4ab93d3009e5c545cc42f387a66584b778d9485d71084cd683e085d3005c31282eb258e0b2c15a82e885d7005c06582d108420b3c571802085d3005c312866500420b4416790a105cf01744d442e5adca4e8c1a783d085a30f9c16140cb87ce005c06582cf05520082065c2cf0dee005c01080cb21c107a6322803b046e120cb7681e8859f107c4e342c5a01a462414d91dc856b1f242ae42b3884e107c1788017004207f413387651da50946213841f002e0944010426ba2a60ac47e8425184a2099e13382992195099e8bb829f1f7507f60fe91771f760adc8c541fd83fa3fe492941fd856607f2128c427083e0bc400b80211fa645541588ed28447429c14c90ce83fb0ac48074133826639da0efd0fd056e3e720e5d08f21a106661f38017039502861658ef53061008e1288020803f007c50780230142282c0cc8a4103be26b40cd998d1471077e0508a0b004602444c7859d03be05ec51c41df8122263c1ca8a3083330284505802303be26b40638091140e263cb518a388143066405041df81ae28c20ccca39004607740ef83d1012229044c787b50b3a652c47993ab274a4e8c5034197afc200820adc303295a4d3a076c6cb0cbd008e0118a24818f1e740ed81df0802059c1c0402380460174076807d018e263c51c8a0b14620f5cc5289ad27b23bea076c7c12dfd008e00f8023141d031e00f8a0e8047031c5128a4100460bc400f89ad146201044ad8973131e16b4cb299410a52285c26f814080470b2404891a525ee008c008834b0e9605044c789ef24b628c2063ca2500ba227a050ca3101ae26b200fc629003e0284215861b085a005c0ec81db018e1b8c39d826b04462722063c01f014210842168017004207740ec815a8143005c00f81d907a600840ee80c6803f007c00b80210c5207740ec861b0dc634c200fc017004207740ec8a39003e0cbc0b5401f802e008400f81df003225cc4f782f70142282c50f83ef07e2281c4d680ed01a2065c0fe89c900a60cac438905a832f07740ec81db2086411414c9032814325cc00b802113de0bdc0ee81d90022076c00c83d904ee46448a491b1065627240fe821d043e281c8dc80a11e99061697e86c3032e0a120a0c141058a30fa0a0c141030a2e720a0c2671bae05046e58dd30f1616b46ea87b5030e231cca08aff1b5a36e406985e70ed906160a08dcb030a05046e58199255236b430382cf1ba5099e0a08dcb056a367c3ff82c5187e099c57f8dd300fa4aa43038b9d1b5a0b3e05c85131b710ad615a82c582820a9c6e541998282372c02e8dd5058a05046e5805d03320b3c6cf801700420f6487c4199833605046e5805d059e367c00b80210ffe109c1ec8dd31bae066413a817885930174b7142c5ad0e363a133c141030e372a0c2c18715fd05060a08d9f04ce251c1648b9d05ca06146eb88a7115e4eac9e987791ba906161628c3f033e06146dc82e71b8614fc1688d8f0f82517a168c1411b3e0b245ce859d04ce251c2a88dd4858b05046cf8267058a2bfa164c26715fe346c0a08d9f012230fc1688d8f2fa63752133c01305ce370c51582eb04ce) (q (ReplayFast.packedGroup 6 0x1352042c17f065a14b4042874f0c9a097c00782b506d50216296817f065a021409b82270df2005c1b28806826f05fc296808503da0cb409b87551ab20daa09bc1d90a5a04dc073870901be062c3f69288826f037c07186bf0d7a04da0bfc23d065a14b489d803f024d04de2f88d2503b2009c02384ce819718dc24384ec817f067c643801f0be214b40d980cb00da050c06f84bf017e27141e0994e8197067c0d9801f032614b427785f12d8e032c093803d026e05340c5854503821354ae9849f097a1d3c3aa87ed0e12184c337817f08c507060cf81b3003e064c29680cb024e00f4b63823d227605f44c040cb803e064c0cf81b32d8e321c07c870b065e099c1968331073a0e5c0be873f0e6220dc9d183a1041e070401e80450195070600f8193106e4e8c1d0819f03660cc4b6385f101f204dc0a681c10776151408a84c901970b1406587e3246a3fac8d091c11ec61a6c33b40cb858a032c1cf86931e0e3d0414d8f4e873f474c7fe829b22f90e5e133832d072d0e76133832d0e860e5eae98311033e06cc1988a42871b01747b68d9c851f1dc45d0416387ee058c21a41c581a2071451e4215851e08520f8c28f03e10616147818487170a3c99d408f851e023a050c28f01410e0614796d2810b0a3c04241bf851e06fa03bc28f00ed00861d3802086ff4b74010437d851e421a00bc01700410a8e14782a282eb0a3c0ba4377851e22721bac28f22e90dce8c1802086df2264010436d851e15621b5cfc900410da675d802086cb1434010417d851e05f21b1c88d00410d66147836486a30a3c467434f851e13921a4c28f10a10cfe14787a0867b0a3cc334335851e262a199c28f0b250cc6147952c864f0a3ccca4325a9760082191c28f34210c861478994863f0a3c9e5431d851e686a18dc28f0d850c56cea80208627673c0104311851e584a184d90f00410bfec5b802085e70a3c97042eb851e11b2174c28f120d0b9614795f685b70a3c76742d5851e205a168c28f2aa10b3e14783ca859b0a3cad142cb851e4bea163c28f24fd0b061479300857f0a3c97e42bd8db2008215dc2c7004107b60f68020856b0a3c98a42ad8582008214bc2bb00410a2e15f802085130af401041f5851e07d2143c28f06610a16147833284f30a3c19a4273851e0a12133c327004109061908020847b1b7c010423b851e0a2a118c2d5004108be370802083df07bc010422b859a0082105c31f004106c6a3498fa82c74d7c1fb879d0fe61ef494785d90ba264342f7804f02c606c4b0f820b29fd08a642682e4842b587c28b84bb042a1adc4284215ac3e145ca2f83630af508467c982ad1f41008e00b8022800b4c8c00241f183e20a5a0b8c017302a1bd4144406d803e05c2009c01300d901be009806e81b7004c06d41f3802615ba0edc01308d10706009837c835f004c36b41958026267a0c9c0131d99062e009951882f3004c34b417180264ae20acc01308a9051e00987c28287004cbe3413780261c1a095c013272d03de00994308193004c95f40b1802618ba013c013004d029675e81788103005c010808d014a020416781af08422b8a055c7c707c60a7419e4081811a02040c3801700424b1c9f280ab09a64dbc2e785c90bae200c0d9952d24fe0ca430992c90bce02c2055c017258e007c16583cb12d2013c31282b500110296b44801725fa029496384d3099e14b437b40a5811a0294b44808d030e005c010828505860aa42f68802814b004c00b968925fa007c0348021083e0a1416186c3002a003400e81a3288205342c089c4811b005c39581b70b9a068c0508193030e005c010816b04a20234bf340a1837611b49638cf4811b005c010816b085e53d2040cddd030e3744040806917450206040968931ae3652040c0132d1201a400b8021003e31142f892b9033e4eecb648781285e62640d99851030a48dc7f491bf085a0a548f8406981020e7c0344081810202346544081810202340b68017004201a41c1801f0f36024c65382330d9e328c7a896db07a61e8a040c01f00260cbc76080f680d3004c0528147003e0284a0a80a100d2005405281472d12005c142824b002e0084c1896d280d302940a48081340e0054050801f028604ecb44808d002e0ca41978285210e0644064862500d20d441088a9533cd028616780ab010200540529689002e008408e828500c208eca9682db002e02840108907130102ae00982cf014a007c9cb8149097e02ac07bd501038102ae052814702925a2400b8021009e208c269884708c604ac16d40a580262a0400f818b01025102034c01333963b0400b8021036e5a245b185d903464afcb6984f104e653942ba95c7023201a2047c61b30510236055808d01ee1bcc07b808f0156086400b908702b209040529219046a3daa052c219014a065207bc15901ee023c055808d014a086400b802102e204dc21781958d1e023c293848a82e3086400b9178826f086409b826703fa0ac47a09155045a3da48a14159814a08643549879011a005cd08808f015600840ac8d31269a149c08f4159802e02949ef40f7811e02ac04680a50432005c0108159085e421c1ba80f7053e0ac48a78f3d22d23da4114913e82b3005c010900d056e0ac493983cb2311023e055912d00260234055811b02b2023c45c80810456076c4ae81b6811f) (ReplayFast.packedGroup 6 0x141c0a080bf15e905be0488b93033e007c0b7835700d62bd41058c870366047406f814282f702445c985a710724f646b9415981c636840208af51b0a61146cc815901c636840a0850b038634420acc837062905562ce93f481db09dc68f40e381c6044c0768dd90bbe0f4c0aa8dc50b2205620aac0ed1bb2038c08983d30bbe056409fc5990b3a36bcaec8b9e81c703b46ec85df01c600dc20683d3106e36443dc98d7173e02cc6e297ad0ed20fb409f87d281671ee42a0819b0bbe16449458fd9325e0dc447992f1112e15949c69611076a0edc059815505b20d0c997974a82eb376c6e297311b2105661de8d1c81c7038c048840d02b24f6405f81032856089c87b415981da2c040768091173e1674071840d07a6347418093d90206104445793d332963762071c0e3012203b420683d302b220dc0bd8175145e28cc5cf8d911bb6146c6e2993b14ba4e64c97942311e61dbc3c993ab0fbe1c44356886e82f70564071809101da151c5178a33173e364431d8dda82b303b46ec40e381220564071415f87f64a220acc113012205645d1993b11fe22c49d18d831a420bd49e44159812203b41e98b9f0dd2461a071cddd2746038a076c18f02be0f4c0bd80ed276664ea076c19f02b2103441b83d302be166c0c580ed0282064c47f88b1147a347a0c9d9c90a0208f4c968dbc82b305ec1e9815f0b36062c0768141003e044c185841b115e4f4cc9d9975339236c428081591b7905ee0c5815f031e02440bd8b9102260d4c5d0417b831e02440af859b02f62e820c5c15f081a0f4c0c9818b006e0104579936d03364ed454f88872fde2bea0c5c1cb0122062c0af81d72856079a113c05d1019079e87b840d00ba02fc40641d782be0f4c0b393d9259a600c0668dbf082a063427f80bf0281072e0c58b0501222a7c0e593d915e1072e0c98af302be166c1e981532d461e3c1b085e918224ed409d88a7115622bc3b48afb260a223c46193ff27a62bdc1ae8a7d0d0600920c9c0d7006e0244089815f081a01749d1942b1c1243dc1ff835b101a1cb48b982d10435062e0af83d32f5d057e206801f072a063c0cf80910206059c0c58a9f2746321c9ec9803276e2e445d1815f1732050c0d9418b872a063c0488193174603e40c58ba08327063c206809127b2040a0c7c0d7006d062e1e98b771cba2a7a0bac5910b3a2e620afc7bb251623cc9d587df017e179a033c3ff00cd038e1e98ba10dd23602033d6fb05a2039c1144037831e15a4067805d00ce062c41b83d3187a310c61a8c4102ea070401b8c4526be64540a58c3901c6307c372815f29124ddc47988ff0b82232c45884db09ba106c61b8abb070650820c7c0cf00ba019c0c5883707a630f46218c35188205d40e08037188a4d7cc8a80e3101a1cb439c879d0b36057c3d6838306f6138201bc59b006d062e0898c4318661ee40ba805d187a0f4c62081c126ed05d6067805d031630f2067c05d187a033c622817502fe31020bac0cf188a310c033805d187a0f9c61987b90bbe0f4cce0839b02be01a461d8abb0b223104387878312ae04ec9e9818f1d7216bc2838c36819f019c02e8c3d07ce30cc00b8c43019e670409a8069187605040eb8aba819f017461e8b490b3a019c1fb83e71866005c62183d3325e1b3c0a087fd183e05d49a4406780ba30f403380cf0317062c62040cf9886019c5a48c3100ba30f46208ef3019e05040c98abb284a536c61b8eb71875033e618806716920e3c02e8c3d0bbe167406783d30d9e15f47a896e7186e4d8461d406780ba30f400f83d300ce30d40e582332bb22aec61b997511fe22c451e8c1e8397019c61a80cf00ba30f461d928b11fe22c462181cb1576641c7778c408397072c033c0cf1886017461e81e7187616441f38c331f5a019a0f3c1e707ce30ca0f3cc4300ba30f41e987b92f5a31043b49376839730d4067805d187a30ec0e58141061a310c41b81a5042a30e427f83b90dde307a0e5cc3b186a30c40e581a5188614b40d981e7027630241c296db1881072e41b80cf9862017461e83d3002e30d40898c431866177cb518b49019e017461e801f039630ec11995d9157665d461b41cb80ba4a2c61e40cf91ea4e3c06781c18ed25eb47d64193865e30c41f38c330f7201a45a4805d187a0f4c00b8c4128560e3c0e582828317062c6d18c4317420e540208151160662d468f418b83160d145c9418b82fe062ca4488f325e2177c02e8193186a010457a98cb1a2206a6a4c8d7326be6454cb9814b1b31064ea4488ff11620f4c1ca8414831720746d2417f8fb254ec08bcc431bba2e849d48dd881c7044c1f380e31b42344419a8af527463d62071c11305ea34749d180d7183d021617c830d1a2101b632999fa801f003c00b968906b1003e007808502fe038c00b818b033e01b49dd96c90366002402782c70c6213543099471022e4b920c5c0170582062c16784d28317005c2eb8331036505fe00b832902320b0426a84cf0ca612f4cfd408583b205fc966818b0086546a007c085001e14b41338122810b021419682c1001e14b426a88b9023d05fe0d4963a810b14b4091800f810a003c48b8324801f02140bf800f032614b416084d48327194c0fa823c82ff021406f80e30a5a07640138047064a04de16784d4810b037c071852d03b205fc0428027008e))) (q (ReplayFast.packedGroup 6 0x229c6ab888f1b6e03541aa800f00ba2e6c01b8dcd074a114482d82411941019602c8037106d0166007805d006e367401c8afd07a6044c0e78dcf061635ecccc8dd107fe45ca027c3d3001e017401b8d9d01222e6c01c8afd02820c5c9668167071a104445593ff033e013c0358172809f003c02e803915fa3c0c02e800f00722bf401b8d9d259a02445cd8167071a0f4c0a08317082222ac9ff8d7b02ca067c00f81b30276595c2cb8dc12132050c144963a807302fc02e800f006e367464380911736067c1e9814100723464c58804f121235ec1c68153082622ac9ff8379036636dc09d86ef00b245cc03283a1041e32848d087ed23390196007805d05fe0da46d5806b02010166007805d006e367401c81131b1a02445cd819f009e24246bd815331620f4c68c838d082622ac0a08dcf11524e3c0d9813b025e0de46db86ef0d2a229c43e8c87144e288c00f80cd01be124417682ef0286329413e827b040207fc6e082ff0b2e1784090876f0eee15342258daa809f017400780371b3a62c468c80391b9e044c0a0809117360f4c6e88809080a056c37680e707221c14652820b242900e60a0805d001e00dc6ce809107a6373c41b93a3071a34640ad80671ba100de007805d002e373c01b81410d9e0164215804f085a60e486d403780b210b4210800f00ba00e45cd80171b9e0f4c3fe8dcd1ba21ed41f395431b1a257c9c7870f1b8224c401b819925122b8c2bc807680b3444c007805d002e373c20f806522621b3c02c814080cb107c20e804f00b34384007805d00b230f400b806521222bf2032c00f00ba3464007805d07ce36340cd80391736054420f80171b9e0e4c44d93732a125d2202cc017001e017404e82f7017e2bf201cc05d001e01a457e803900ca373a01cc05d001e00e46e88091187a0f9c6c6819b002e0f4c0528dcc8073003c02e8091187a0f9c6c6806915fa005c6e781351af6071c68c400f80b2038c6d080e300b200e46d2800f003e0f4c6d194890f6a23cc141937727565ee4aae86e500f600dc0d581130d9e34440a088fd08de366203dc05901c6368c1e980391b4a1ed49bb81bd326e05fa01cc0e300b200e457a800f00ba344403d80371b42368c2ef948911e64bc40d44085b2e6366203dc0e300b23444071805900722bd40078113066a017403d957b27d220340a587370e72366428090d680f7003c1ff858b251100e602c80e300f600e40718059001e01749d18091111500e60718059007201ee05a8036807302fc0078113007200dc033c06706b500e602c80e3001e368c2ef81a500725c449458b932c32366a01cc14100b2003c07181131b460214367831f0bbe06941e988f311ea23e4978938f12521f542e292851ae6645437280392eae366c27f85851b3101661f3800e807305046d183b909fe08546cc400f80b236440ac8d93001e522447b93ff007200dc9dd809107f24fc4a158d71172206640a7838f015603b4579403982b2005c02c8d931b220f4c03d8b91007205043679755050500e60ac80591b22003c3fe80171b26522447b93ff00f62e440a880ab15e60cbc87083d32eaa0a0c364803906b204a2055c0171b26521c0328c9d0ffa0cac9eb90e080f7056402c8d911b26522447992f1001e01a45798065026a18fa032c01707a601ea02cc159002e01646ec8065160202ac06785fb1a3901ee0a0830f0d9e1264027807a815701640ac80171bb2003c1e9809107f22e7c0cc859d0155019602c815900d22e7c2ce80171bb20f4cc9786c90d9e00e40a082bf2ba501660078159002e0f4c2cd806500b264bc01b803907f20662032c15900ca01a4007801701a20afc0b1942b1b0211ac3c7817b305a0b0c1ac813082f705640a0804f2632208c6d84163802e0afc0b1842b0641058e1fb8017305a013c0b1842d090205be31884d281a301a400b80d107ee05bcc16804f02c610b4583416f802e10a40298cab0a72347a076c017305a013c10d40d1802e50ac23580ed217d0196007815900ca00dc9dd809107f250ac068846b21d503460ac8065006e003c1fc81990b36005c1e980ab807264ba032c059001e056400b8b031a3e09dc17b80d1067e107c21682a280b305640cd859b002e0f4c3dc9489325e23cc01c889704ea0eda007c15907a6003c0678059015601946ed8ddd0b360204582948906e223dc3b4989929524ffc9f399c11b660c1c1af40658156056400780cf00ca02ac02c8159001e55140bf896533824f4c85b8912815701640ac800f07a636446c98d9502fe1ed4ce0980b26ed01660ac800f019e1a440ac800f019e02ac02c8065ae6a376202cc159002e003c06780ab03360f4cb3683df1a3e056400780cf00b202acaa2895f271e0f4c3dd85df0fa61da403240ab8336376c6ee8a731b0501660ac800f019e0a3c02c817f1b2a635c5d1400f82b2005c02e85f12776067c048942b02de02fc401804f001e06cc0c280aa82df056404893bb02de37646ed8d7f285a2e7a0b7c1592776166cb36816f1b26508c6ca416f82b202449dd942b002e0f4c0b79851160a666c17b8d2082df05649dd966d1272056400b83d30b72177c1ef8d1e82b3038c6c28159006e20dc0718da11b46177c0b789391b4905be0718da11b4602445c9859b07a652241b888f72f7252a49ff817b1b2e26e464f816f0a0a) (q (ReplayFast.packedGroup 6 0x55c00788af127e65242c88b7732d2345a071c157127e64ca06fc0b31a42347c20b95b881b3611468a841713aa544418a81408167347c2f981bd005a050418b840d01ae1504a798d90805b00b406f80b3081a036401680e30806035c0078d9107ae43e2071c0d70bbe065c1ed83bd0b2204fc6e240b381b200b405983d707b6065c06b8d908167036401680b301bf035c68e40b381ae177c00f800f038a037c5cf8b01046643e46e283fd0b2236441de80b281bf035cc6b993b11e64bc4ca18d9132425aea016c02d1881036e0079104805b0364a4488f50d2a007c007840d01b6307c01683fd322a645cb2d83471f1e037c61d87a3270d037ec2987c1034a17bc29f82f308ba029a016d48911fe22c447b93ff118623cc4478c31326600b417d82f103823024a1581fb1691036e06c948911fe22c447a938f0bbe30cc9e181c11e02513a06ccc4301ae3762068c4c10a7e169cc0c84730f32036c0bc934a81970a6c89340c7b3c2029205fc42713c902e601880ca81570c4400b40a9818e0b2a01dc03b292502960b5822a81470f6c220409d81b21bc40a240379f5e08c200dc933006e006c0c38af4806f061c00d8b01013a00dc00d80a5072a1e2c05180a918de64ac56340a987b62b1cc12895a8147027400d852905924bdc09d8afb27062c0a04ec01b327e2c1201bc1870f6e2a7c00dc2a7003659ac29494d50e5a4b9a010c453006e091200dc0210036027407c80f30a5202a40518d3f1aa62004300907f09fa3522054d93f0a52392473688010c0241fc27e8e5a8147008400d809d1266317c7228e3d0f161bc405487e0804314a4c9f801b00420274cb280a31806322c6b58e6902a20794b0d40a3813a028c68f878b0de2171c7658965072a4dccaca8b5c8147354c63a92f517cd027607c80d122dd00866b78c8f1d16659426b401b814a00842949965014659ac40080f901e664fc02e809d01c602ac00d8b5f18c231dc6178073072a0c2c06a80de803702ac07c80f30f6a1e2c05c830b07b6006c27e906b23ee02fc3a180731e76095c795401b96a6006c61340b981f243a421e876d18b102ae23d80f901e602e43da878b01e243a4073986f015502e623d998501d202e427e80e707b641aa074ce3f17d24bd46aa40e381f2027401080a32cd603ccc9f805d01c603a418580ed0baa661482e874901d503b6074830b01c603e404e80a32cd603ccc9f805d01da31dc6368c2f0d3e035407540ed81d20c2c0718a55004103a607180f9013a0084051966b100203ccc9f805d21d203f40748c5701da308a07ecd411c6a03b617b869f01d503a602e809d0a5265940518801327e03a434f80eb05e23f5a074c78b0f6a039cc378d3681c759ac40083db004214a4cb2993f1b4a30d468887b50f16299caac986f0b8615ac34640218a526594051966b100203e4079993f00ba3b7401080a5013a03a434f80ed01d60f6c7238e3b179631740718d3c81d71c2c827906d20ba1ce43a1907120de1b4414e903904ae090c07581f9208903b618583351a7903ae78982a11e19025e12582eb02d5008604b80eb07b6008409d8b9f066e3102075c47b1dba03e4079906b0cba13f46a884f318e5025e7238e3b18ba34f43da809681d338c46a38e5918d20f6c27940e7979e2df45e38bc50f6a1e2c2dd40e38f6a0544a9540ab8156308a06fc0df01c63c3c82d904b04b60a6481a40e381c64134788829904ae40da071c25504c23c2c14c8f0c81bf4174789826120c103463bd8ea6819f1ee41ca870f02c225640869472817f4b14c848b46815734e457280b91a6d029e11e84d48147579c2d581870b4a24cc294805d014a0a1cb438fd501460e02052c05d16c60d8a051c2c1026d0276188852909a205f4af385ab0b4a3f52013c027013a3dec085901c813b0414cfa407baaa606e203bcc9d16c232a46558c9f314a3022035c4bb0db6051a033c067012a0aac84d4067812a434c158909680cb0cf41564059a1fa3e74158909e809f4a84cd5403988f6029a01bd53f0285009e86b8f9d01fa409a007c00f00ba3734007805d006e367401380d71879009e02e800f006e36740488b9b00722bf402c838d1af6054c1e9804f00ca36dc68c8301082222ac9ff94271b5603a4075801f1b9a265c09d88a7111e1e3c1ae833b034e009c9b185a305ce3ef2032c05d001e373c02e800f00722bf401b8d9d00ce050418b806b1b1a0f4c17e8dd11b9a203452d806480d7019c0a0805d001e00dc6ce81131b9e1b3c01c8afd0a060c5c0488b9b07a637344068395024a1b943758d291ba1019e007805d006e36740488b9b00722bf438580591af6019c1d68dcd025a3462033c03700ba003c6ce803915fa647c007805d1b1a01646e78dcd00cb0f4c007805d006e36740488b9b00722bf46bd838d082222ac9ff80a31b56168c3c781ad132e319c18c8dc080b3003c02e80371b3a02445cd83d302ce37341ca93d91ba251340af8d8c809f003c01b8091009e56241c6404f801e017402c8d8d009e00dc6ce8091173600e457e83d300ca35ec0b381cd0802374468c87bb0602104445593ff136e3b549cf86e51b6e15b495694271b55019602e800f00b236346e787b900ca003c02e80371b3a0f4c9ce8dd080cb0194007805d006e36740488b9b009e00e457e83d31a320c0405184111b56) (ReplayFast.packedGroup 6 0x1d60488093002a0c0403a8b970b3a106445793d3329636f203ac01506020244049801300ea140406a818d1746026420d859d0bfa23fc4209419002636cc20680930be6201c6ee83db048214949054099974636fc656859d041100960128d7f0026360c049953b1b01009604c809d0616004c0498025019e034ca32813c81a70c2c0e9841907123762067cddb188a166c071402581320274185840d0026024c0488103014e033c6ed8ba32cda054c20c8c67114e22ac457888f11864ffc9e9835d0f5e652c31a8024819f106445388af27564f4cb5c93a4813b02640098093005a2c145788b010712519420c82f5002902660098093005a0274580859b0131027600a8013012602746c18075062a35da04ec015060210340098093013a024408180a70832229c45793ab27a617e42fe85b70a024e9418a8dbe813b004c049809d00ea04e4059c3151b7502766ed9449188902665828af12c5a2c0a049c013003637446e787b5013a30f404c8092813b00b400d80131b9e373457e8dd101222e6c1ca94b100290266009801b1b9a00b457e8dd1062a03c46e740939b6e027400a407b801e06d2016c02d00df0694034c00f036d00b60768013003e01a404c8233005a31040ba8dcc805b03b40098069003e01bc119802d335e551461d895f271e5f34049406f988a66bc6ed4069802601a4037801b1ba101be016806900262e8c0768c4531ae3772034c0ed003600b40348b9b187a606c6e64069805a03b40348b4900de30ec2ee8939188101be07689ab135e151c31d8c4280d300b407680130336663408b402d881a03b461980411b21004e00780d3002600b49d1942b00d100b600d802d00261f040d28dcd01a62e6c0078c3d02a211fc0dc8db702765d6c42492f132aa0052009c02d003637340698b9b072a373c059800f003e004c9ec806f2dc635ec9088dc0802700b400d8dcd01a62e6c1ca8dcf016636341eb8afd002636ac8738d7b17362bf46d58073033e003c0b38401039a008402b807a8043003c7b24013805a006c0698b9b1b1a373400f8525019e3adc2299363004235eca9f8012819f373c1eb8dcd001e1e046e09913019e492a069c01b005a024461e80d71b9902ce5cd8c3d2fa23632054c3db07aa364a053c59d0b362e7a040c301002901a63e083ff25264f742c58a48805b03b42f9802c802b0054570808116ee01a46888091014d02060408d19002a061c57040a7983e66bc68e408181024bc447980f28103003cb648c1f2d0e03a200ac015002e34440408d190152343c0538d0d01665a8c68f40b3814e34340548d0f010234645bb8091183e039c9f18d1725e2576447999751a25029e0548d0f002a005c68880811a32029c5bb8091183e03640598d20814f029c6898d1f002a005c68880811a3264ec47b93ff295202a4687859d07ae0dc42838d1d06ae150a053c0811a32005407c80a68153034c68680a92746307a069c0811a3203f400a80171a2216740078d1f327623dc9ff82de8153020406f8d188103003cb438015002e34441538c1f01f2006c4a381411a1e02a40408b7732ca659c03e97191a2a348420493648153005400b8d11054e307c07c801b128e5bc45bb8081a7823472038c00f00bd005600a800f0142017a035c0970375005607c800f0622005468c807100d60ba41ac84d1006e0c740fe406b802a346403580ea802b003cb438273034600541ac82e91d2e007c10b8185037101ae0358d19274606fc00d93f91a1a34840a08d11061e074c68f406b81222ddc0d585f1001e01c4688830b00d634843e080a9104e34341888387138a345c68f83db0b0501ae0488b7700e234440698769061616740d580f9001e04040a0806b1a2a14042fe88ff116221040408d0d039e0334a0c8d1327ce5db40dd406b803e14543e2806b29a904060388d110616142c94188f311fe23e445888411252020468681cf019a506446d8d133362345207ecb77012203ae06f8c1e81a703ac0698d1281d701c4688997511ee4ffc461800f037604ec08040d381f205b407580d301f903ae07581051a2d03ae94588f325e203ac0768c1e820b01c468893e7048a1da409d80fd11864ffc080cef91a3903f647b80f3b276347a053c0f31a2e114caec80a681e7039cb2a80d380e2003c0dd813b16ee167468893ff11ba595c68680a70892114c68b85dd0a99029e0698525014d034e0388b7715c234440a089470a164a0c47988f91252551c68a80d311b6348405993d9183d034e5708b77250623cc9d580cd01a6307c0b381cf039a343c2008fe71a4103b600796c881cf01c40488c1f251623cc97880df1a1e660c9f18d211a1a039c059c0710166344206fc07101be065a075c07101be03a69e68d0e810334441c3841b07b6347a038c00f00e25b2460f407180e2347404096891a1d020600b81410392347a038c0711a421ff400b800f1a3e44141ec8d0f302a3d0c37286fd15c2294468a40719a3a3afc6868d1d0fb201c40408ae080e334740388d0f2c16606c2ee8b773382345a038c0e9192a03ac1c1839b16ee01c433e85df1a3d03ae68e80e9192a0fbc00b800f283610d43a4874b1a3e522447b93ff2fe22ddccf5837d0f0263b468b90a521ea44a489081e9257503a61cc826e81bf037c073c36715c1037e68880df1a1a039cadc8d1e81cf)))) (q (q (ReplayFast.packedGroup 6 0x48220b3c00f19e905960078312806f003c01b4163801e4f720b0c00f1f7d057e0078ff282b7003c7754159801e3ba20a9c00f247505460078fec829f003c773414d801e3fba0a5c00f20d1051e0079238828b003c87d4143801e49020a0c00f234504fe0078ee4827b003c9214139801e3fda09bc00f032104d60078e8e8267003c7484131801e3e5a073c00f208902560078f248127003c8364065801e3e0202fc00f078d005e032805f001e005c07e86cf2262441404a82e90445017e032800f0e563b0c6c9801701260054249800f012a017a036c00f00da1bdc35b86b90c5a039c2ed412f856e49aa033c5cd00cd04b66b1814081ff003c87e40a5801e0292075c00f29e9037639c8ad481b3198497f88132336541a067c00f1a0d02860328804800321d443c8833015a136407f80c10002037204ec47b2eb1021600791008103003cad04077801e43fa033c5d3034a024a02ec25b2369014e07582ba8013002408b402d8376456c0db400980ba1cac00480170bd606ec0db9687058e0202011c6bb33f5002602e80090142005a004c6150046007c3098617001206bc327864700ca181c28986ff002e4aa40a0818700ba00b406c80530d1e09e467c402d802e376c6dd86eb005a0272004c06500ce039402e872b0f02196c009800880cf118403b400980ca0394954801700ba17ac3548009010a019c698406b9b0a0f646d14067814e005a032c0cf002e003c035800f002e033c0948067036e5a1c0d18064825304a488090db05563e82094c129056e0842094d0d3055e3e5a092c8c7108d0486814902d0e1a40aa011c7ff004500d601a863d0da903f6009814081874984776920680ef017407e81ba801701742f58197036e174c2ec800b0052010c0904029845642bc01b400b8242017415397b7032e14cc2988117001600a4021803d008a099c10586a90d1e082c42783ab1fca489406191bb051a187410991fd00ed030e8b486451eba082c07c80af0182030c418882f24524bfc4398119110641948fe88752e5648b2090c05d036e06842998117126a053208bc0131dc1044ece580b2820b185411d4101a06203fc7d340b581ee1fc2055d189228608b47a0409da31a478c14d901080474aa4080805d004600dc125809d108e02ac26940238202008c00b805d084602d407293952ffa0b54004857703221fcc16095848203006c00b802300ba4e54bfe85710aee040432981050fee0b5402f4105802e17bc21180a70149008e862802281fb0d2c0d08290804703f40828615004655e48b18016820b55e400b82e901fa194c02e843b04a2021207ec01b01f9040e14f90ce81fb4aa407e801702020174072884719e903f607e8017020201740c84101b3f60e2c3df87f081fb55e400b82d506e903ce1eb8d8681bf037c76382ab05623b12078c5d3233e0322075c259050903a62e9806881cf3ac40738e9f05263a6a073c29f052a3b6a06fc0df1d8d038e13182e081bf3a6c1528e9481b315842b382b122da463c3d3918881ab41f4135829f05323ee2042c085019e10d2069c00f00d5033e00b80d3085a033c02f40d3884e033c06984af002d034e21680432276005a067c42d005a005a006c311001a05ba021c043037503360dd81b7007a032205dc653008607d205ad0c50fed00768b8801d053e0a647da40b3819206da053c3110786024a04ec36d002d024e188831b017609ca040c5d900be0d3c099401d847e3f32009c013002e0204049800f0039024e009801701260bac04cc00f0375025617581ba812702040098017001e47fa048c00f026500360be800d334102360078066810b003c21840818026005c03ac00f005b5a1c1ac82e9026500766989209012a1d0ca7a4013802600b40098da1010235cc00e8c3527b2004c6d08da5002654ec6d1401d802a0074009808500ea3692042c013002a00746d185df291223cc97896691b0a64840424081802636842cd8015003a020461a949925e223cc23e4081802636840488013003a2e4ca128d971d6e366ca6d8da2805b006c6ce401d802600b40768c35016a0072016c01d065e005c007802d0876014c0f88d06805b003c3fe808c804b03b455d401d9606007400d8afc803b004c57a800f004a2c143fe801d002a005c0078af307b209dc91e91cb06b20acc154401d8ffa06943e083f32c065c2c1e697ab003a05c2012d53b1601004e012802d160200b40098025160a2c0ca9d809280eb5f8c47989130b7216dc0d84025804a024c0098075188204f46ec98452b7202ca03ac0930026009406b8c452a76310a012c025081a024c2f98013012201d40408fab100e026447f88b1140a005406795b907f609049034099819a024404980a700ea00940b3801f25160274ca58098819f23cc47f93ab1162033c8e78d952a2e3642067cddd0b0e3762066c08100ea0244012809300264234cba88f311fe4eac458884101a603340e78015019e473c6ee95451bb1034e049809100ea4234cba88ff108223cc9d580130102034ca0c8ba32a2e2e7a069cba1283236c2068cdbd07ae3622067c091019e2e7c6c890952831033e1ca8b90813b029c2fe8501013a0e545cb409d814e5c146dd4075812601d400a8301002602746ee8ddb291223fc45899070629027620c88a7115e51949d593d30ef2376204cc0d11b8d) (q (ReplayFast.packedGroup 6 0x21c08940d79b22035c61941a1824e02ea0cec1410b19064e035800e82e705a497b860309a2133c0c3822f008a056207cc0f91031056e07c815a81df03e4077417181f227ca093c0f9038100960938024823f047c012412382460092073c0e7004901f603e802482d714b401241698a5600920b2c5170049046608c80248237046c012416184160092041c0830049045608a802481e31734078407f80fe036a068c0d1037d057e037928e809f4d7c02740938b22024a06cc22101b1056e23d853682b311ec231415788f61aa2005c5110015054624d800a829b114c005414988ae002a0a1c4a300150226044800a828311c4005413f87b6003a05ec233004902ae0558169047202f209ec92f0e4d04e6291800a826b3fec16e90748267437479881071f4504c678f8a4b02123e4a08bc1e51e4d031e1ea800e817303e40ad40b38956045a053c5af0015024e2ee9524810b0f5c655407982ee06bc0818155013501960ec80430165016e0c284ce80975744034403185ae005200bc30307b9003e025801700b60564018800f01b614ac0324031802e016c35d803133f9019635d81590a4e002c0998135014e059200bc131002e05aa02dc0170121012e0ab8031802e04fc018804b0e96016a025c017006204fc0ac800f0e92016a018c159006204fa00bc159027e012c00b80318e8a1cfc007401782b204fc0ab80170646003a00bc4f7027e0bc40f0804b0d92005c15c887b124a02540b98161009a05640a6803101f20464032808502be02e4243822d00f2209499197230e49005e09f80950096024c00b8159027e003c063815702320522063c00b0a4e06d2049c09502b203ec0128093001e031c073c5270015031e0ac81448127012c042c017027d012e04a817302b2031c09f8085001e004c06d8145009605340a08143036a08b4026802b001603e428e81ab027a03740a3404b801606d407c81190a3a012c52688bd105a04e404980e7045a465209cca4d117a20b4ce982190359012e018806502be0584025822d035604e406e8150818f04fc0638171027d05ce09f931102e604fc1218159035a0b943a2800e82e309640d6415b802606d20acc1590c6202420acc1590c6201c203bc68500ed0566009813f036a04fc2659691023d055e0da813e829f12b4005413f8252055c069413382b6053c2438132826b04d409f848702b1055e1938104829714940054145812a01dc24381448173053405c815e814f029c0b841498126121c0a540c78e92036a05dc013018e026405d81b70332055c0a48781038644da0abc0c7039e43da013c123004e0092063c0c70326055a0b2c74101e5031e0828099018e01bc1668164818f031c02180a4823b06749304105823a068205dc2910ba602ec0d285eb0bb2041401441a19e0600920b1c0f9038a058c0e49024820b026402180e12656010c0048659228200b205dc1a5034602642508043017607d4082816e815303dc0d0400f8956003c005406b815201aa092d2f70249079681280fb1f31045e243800a8117022c00540259602045c06b802483bf004c0db41d7829202620e9d3a32855061e2d5800a80a7061c1538340802f005c029406b802e01aa0e7c017109d073600b82068397005c112419d802e06720e4c01721d1071e00b89b0838b005c4d341c3802e5ee20e0c017067106fe00b8d988377005c69c41b9802e38da0dbc0171019066e00b8e3c8307005c64f4177802e36120abc0170755045e00b8af48207005c5c940f3802e202a072c0170811028e00b8d3e813f005c62f409b802e30d203fc1031f4d01f604d800a80f7027c0054051918e002a020c6810195002e07e800b01da30da005c0e51aea03cc0dd800b00a236ba005c07b1b5601f40dd80f3022e0e1c02093c50606229c447817700162cb44ba807f165d002e00b81bb02ae002ccd780a31cad045e6d58187154d010607980171a8e010457340f380f606ec0798117030636ac03e8bd928922dfa0c1c1171a2666244eb411781ca35d2079c1bb062e039407981171c2237ac0cd83872895045e0dd831701ca4f0497a98d31bbd03ce0dd80e5075a03cc1ca92f5030614bc69340f3837603946f5838713650396072807b80f636ca072c1bb1b5e035c9ec8c3680f7005c07981a5036e01ec09d8117002636c43ec81bb100a03948468da92d3a36ba0dbcdb11b5606dc07e8b95327623cc9d581b8836f06dc079c0f3054e005c3ec8013100a30dc0dd80d70382036a079cdb1037603cc0df41c18376395c1eb8e10837f005c00987d91012036a0dec13b061106ee00b8d96836f36ac0db8db1251623cc9d580fd03734d3c68941b7834a58646d441b5802e42620d9c017101a036a0d8c04303ed06be00b8d9c835b005c14241ab9222152a0d4c0170805069e2ec80688343004c40140eb80ea03aa00bc06f002d003e0078f668253003c094402d801e00b206ac00f01a9066600795ca8053003c01440df801e037a059c00f01650076007801c819b003c0664059801e01620c9c00f2259025e00780968087003c0214113801e044a0c8c00f1cc9063e00797b6831b003c0ef418b801e227a0c2c00f16c505fe007837e82fb003c1b9417b801e45aa0bcc00f1d4905d6007836e82e7003c84e4171801e0d42063c00f018d05be007824a82db003ca0e416b801e) (ReplayFast.packedGroup 6 0x17401c4033857a03d2018c015006500ae7fd92611ede469c8bd83c523a1005600a8139005600540a6402b802a002c00a806501da01ec0a884492e52052401585ef0b965c9c0168031036e01fc77e402b80f6019400a84cb01da0094023813702a201a42ec81a5128206dc015404782a2002c0db9729008d01ee00a814a80ef3e9c79a80fb2061019600a80e680a702140c1404f81ca45ec7fd907524b21fbc7b740158026005201dc5d9034a067c0e34015802a132c0cb80ed0075011e7558e9301f63aba01dc03b01ca03cc889403b804a04dc0c781b700750056265801502d100ee0ee92a1009e0a340d4861503e50056012803b054e144c004867b01fa00542758dbb172e06fc97a8c38807704dc153851301fa065c0bd8053024201ec03b8edc804b009404c402780ba247a012c01301fa019432c80470076245c07494d90aa60534037806901da06142e680250996009c0b08173010605bc082817d123e07140db80c2804f01a42e681a701da01bc07e81d9004e001c14b809b0142650403d81788143056c23a853b0352045a04dcf8b123e014c363805d838a02a4889402781da076412b805d00ae03c40b780273282058a013c15b02fa13d2012c03b00ca01a4a6c814d01fa245cae882bb004a1424013402581060092049c09301ad01ee06b801501a2043c026c181013500ee01d8659008e013448b81d903ae0564089807b0f220954003403b922e011c32c81d9017a05840ac803a80575ca4015409581ee028203fc1bd00fd00860108487028d023e01e80f0810307640478136803b035400e87130101024e08183d7174101fe5488093025900ce019805a80fb004c02cc1b70001013605385a902b1005e30180170a12061a01dc07d007501260ae819c8077039c012403583760f5c6a940338012026497b8045005900c600481b70057071c09a4007800e006c03f4007809a02ec003802b01fa01640198133007600c4082818b006a05bc09483b3016e07bc0f680491d6a17ac97381391e7219ac33481db011b247c0774049820e1c447d0403581fa194c37b8049020e0c5c01a84cb011a57ac79c8138811b3e948a081c28093034c0bb804880b300ac02c807f8026013202cc5ff0bc901360db85e4809342ec85589a51f2500ce01581050066179201dc10500c201940184035820e1c547cf4031820a02340bf808d032d001e0038031020a02ec00380a5016e00dc78f80951dfe0aac015872f00c204cc0bf914b27464ce4796871501f9001e01a8eff1e3e0254155803b055a3c7405781d5005605dc12e8249115a3c6c20782d70bca012409986630d620a0443b8813040a080c00383551e42132c794804d0eae1d8448286411e65013604a834d075a09fa024c033020900ee797816f1e3e00ac082803b0e6a06bc099403b9e5e3c7c0b68f2c806b3cb478f802b1e6a041407e8715026600ce4fa8936806302ec78d8f1f012a3bfc155802b020a05dc052826d1e321cd407e8133060a198cb7c88612646081402480bb04d23c7c08280a5016e026404a8eff0556062c095914b03a605fa015c017036a04c408680248003005c00090e10056042c7d3402b800200160c580250246015c06640018062004c0008f3500963e9c08f802b2d22433c03f80af02c20aec06090a7106220bc47688292256191c30690b928d60014026915f226a199c03140018062005c0c284d11f4e045481880ad1172429c0758033051603048678831105e000489a972d21720b8c06c860f2256087433380e321ed00c600b80ed1f4e04040c781091e6a015c8a5402f9e720ddc0b04017a246005c0138081218e00d40bb8031005e2184439803b21da0164ada972d223e026443a9843204d016601a82190026055c0e081b6807700bc4308873006200d40bb8017004e020484f90c7046e087488d90b12e5a183488f8875204d00be013909f005e445400b8081007500c601a8027213e00bc7958031043e08d485890ed04a6442201ac03521ae442402c80bf223d0166013909f005e445400b808103a221844398013218e001443a90b1204e1834018824d024e045201ac027002e0bc4052402f804e005c02c80a5006a03f400b802700b219ec040909f218e0bc4059821902c209941278f2b216200bc30581e310c2219c002883314a60444420813c816702cc43c8833004e427c00b90c714a63e72059c027213e3e740198017218e02bc02c864b01021a8c09390b1018a0a04418911f25fe07ac89086c52245016688d801301fa01648918051036d0166013909f0c721a2400b8027213e431c0658f9c804f005c86380ff004e0a7c7ce40358e92448a013c02700b2095c00b90c7057644743578f9d015e03fc04c80e122421f3401a89172229016601382bb223a016488d8031024a448c48b824101fa1c3488f93eb01e501660138259036100c688d8f2b01664452013c1cf21ae02ec00b90c7048e00c485840179f3a03f40c6909f00b2012c145817721ae009c0bf96f910ca228c1d680ff002e00520c6c70b031a0a5c15690d7039e447405d825f039106360c686f72239073e525802483931c7454941c1830e180a0daceff1e3e457401241af8e2203f2098c131004900e68cf803882ef086405d416d8e3603f202fc16d00be035a048c2590121035e0bb80ed01ad06ae00f8112810f))) (q (ReplayFast.packedGroup 5 0x2c0a58127002606a40068141011614ea010c005002a059c037818f3099004e00180ed2e510036076801f002613dc00180cd001a05e2009c01f001e004c00280ed014e052c00a806902ce044c03785d30b9a08bc15e81410092053c0ca956b0395004e04481aa801f000c0098021003e003c04381a08043004c0db800f0006026401e80f900ae55f400780030026056c25d800502e2086400a84d301fa0aec1458265003b44ac85390cf00823e9a007c00303be01dc00981df000a01a40c780ed002a000c0ad84bb09a6139c00382bb0516452c030801c800b000c05c809900ea025a001c00301ce05ac0b280fd00d201bc00280670102003c08d80cd010602ea007c0d701da003c06383d90146027c087819a800b000c00a8167057a08bc03485cd0ba6069c04c806f01da00140b5816909ee008401480bb0316010c0648083020a01840138271031200340d94021800601bc076800502d205ac08c811b0046007c01080f3009d0086001801502ce0af411781a702ca05ac0b4802113d606dc05a4021800600540b3822f057a03dc0118161023601a40d1806f309a069c076800502d2059407384f70c3e057c0108025022600340a2402181ae19cc02f80dd004202ac029402588ee1fe433c820d0351003606b800d00f100860c887ed0042054a006c3d7008a2e840aa8dce800b001400680230c9a03b4001816902ca05ac07380bb032e069c12e81b71e724de40cc86670049008e00180150576059a006c003000a05ac073800d02c2055a00ec03b0055003600280690ba617342ec81a500510016001816b02d2001400680a5019e03cc2f7806701be0ccc01b400d85b6003c002800302d6003403681a500d50036006816e800b0014001816b012206b2002c00302d6039c32383770046018c12c80708007012c0028003007200cc009802f000a004c0d68013030a00c42674003830a000c00984cf00de064c01840038006001400980fd117201a40c2806f0346133cc26801d006100e6328805a8067014403e402581fa03cc072811c8007004c001805100b1000e0028013000612eca6a84cf0d6a19441a4802502c201a404c806f0071000e00280130c460b4c42680250006199c4f58a4501610096009806901320614ae8838b02e5000e0ef805b00260b4c311800300d2026403780cd2ba2020c35a80388007016c00982d301fa036c0198f7124d24014340868900060e2c0974003804a000c8a391808067016c002801301fa13ec2828e63037204fc0198161004a1c0c6628673015501161d6804c806300540188058807317342e9804501da02740ac97ad0aa6007c0648027023e) (q (ReplayFast.packedGroup 3 0xf401f800a801f0034003801b0bfe0254034808f013100360038009054e144c09c801b0bd6001400a8003003e00342ff816700de02640c780e9045e0af406b813b012a02340bc8045012601540398d5b00690036037800700120a9c289813900065ca40bc98810125002e0ba80a4800f001400a8003001e007c0058167057602ec0098006801700140108137057a08bc0068099003e003c0a580690016050c01e80f1012a429a005c003001e002c00680ed2e523c6480b80fb1f19004e04580cc801b001400a816700de063cc2681e1014a00340018005002a003c0a58127043212d40e69256801b000c076806f001e) (ReplayFast.packedGroup 2 0xc0028000800703f40ef8003002e001600280150006001c09c8009001a003c008800b057a12f42694011800a00541178166801f006400880f88017000c0038139001200340b8821901fa003c005825704ca008400e400b801a002c0098007001216940164013800e003c9ca400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38835 : (runProg 6 (evenMask 217) (s38835,get4 s38835 0) p38835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,(R Z7023 u70 70),(R u1 Z3 1)⟩,⟨Z954,(R (R Z4414 u87 87) u126 126),(R Z7662 u31 31),Z954⟩,⟨Z1617,Z5053,Z1617,Z1617⟩,⟨(R Z2482 u110 110),(R Z5706 u124 124),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z172,Z3545,Z7163,Z172⟩,⟨Z1065,Z4692,Z1065,Z1065⟩,⟨Z1847,(R Z5304 u124 124),Z1847,Z1847⟩,⟨Z2640,(R (R Z5866 u124 124) u126 126),Z2640,Z2640⟩⟩,⟨⟨Z359,Z3765,(R (R Z7366 u16 16) u80 80),Z359⟩,⟨Z1209,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1209,Z1209⟩,⟨Z2058,Z5493,Z2058,Z2058⟩,⟨(R Z2835 u87 87),(R Z6717 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z594,Z4036,(R Z7478 u64 64),Z594⟩,⟨Z1412,(R Z4972 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2235 107),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6892 u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R (R Z7058 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z993,(R (R Z4448 u26 26) u90 90),(R Z7746 u31 31),Z993⟩,⟨Z1655,(R Z5224 u87 87),Z1655,Z1655⟩,⟨(R u113 Z2513 113),(R Z5744 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3601,(R (R Z7302 u16 16) u80 80),Z188⟩,⟨Z1104,Z4739,Z1104,Z1104⟩,⟨Z1880,(R (R Z5343 u26 26) u90 90),Z1880,Z1880⟩,⟨(R Z2675 u124 124),(R Z6068 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z402 u70 70),Z3825,(R (R Z7386 u16 16) u80 80),(R Z402 u70 70)⟩,⟨Z1240,Z4861,Z1240,Z1240⟩,⟨Z2085,(R (R (R Z5520 u26 26) u87 87) u90 90),Z2085,Z2085⟩,⟨(R Z2861 u64 64),(R (R Z6768 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4114 u126 126),(R Z7530 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1460 u90 90),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2251 43),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3047 u124 124),(R (R (R Z6928 u16 16) u70 70) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,Z7079,(R u65 Z65 65)⟩,⟨Z1009,(R (R Z4466 u26 26) u90 90),Z7777,Z1009⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5776 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3644,(R (R Z7323 u16 16) u80 80),(R Z268 u14 14)⟩,⟨Z1128,Z4774,Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z5384,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R (R Z6286 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3861,Z7408,(R (R Z484 u14 14) u26 26)⟩,⟨Z1273,(R (R Z4901 u124 124) u126 126),Z1273,Z1273⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5550 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2880,(R Z6792 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4246 u126 126),(R Z7596 u64 64),(R (R Z747 u16 16) u31 31)⟩,⟨Z1501,(R Z5010 u126 126),Z1501,Z1501⟩,⟨(R u45 Z2309 45),(R (R Z5638 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),(R Z6954 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7128,(R u65 Z126 65)⟩,⟨Z1032,Z4568,(R (R Z7816 u31 31) u64 64),Z1032⟩,⟨(R u102 Z1776 102),Z5276,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2579 49),Z5842,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3713,(R (R (R Z7342 u16 16) u64 64) u80 80),Z330⟩,⟨Z1158,(R (R (R Z4813 u26 26) u87 87) u90 90),Z1158,Z1158⟩,⟨Z2021,(R (R Z5438 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u102 Z2779 102),Z6522,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u107 Z551 107),Z3883,Z7432,(R u107 Z551 107)⟩,⟨(R Z1385 u31 31),(R (R Z4939 u26 26) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2213 43),(R (R Z5579 u87 87) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z6846,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,(R (R Z4319 u26 26) u90 90),(R Z7629 u64 64),Z883⟩,⟨(R (R Z1542 u14 14) u26 26),Z5037,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2335 45),Z5658,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3236 u31 31) u64 64),(R (R Z6981 u64 64) u70 70),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u126 126),(R Z7028 u70 70),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4424 u26 26) u90 90),Z7671,Z970⟩,⟨(R Z1622 u87 87),(R (R Z5195 u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2486 u80 80),Z5711,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z176,Z3557,(R Z7172 u64 64),Z176⟩,⟨(R Z1091 u87 87),Z4708,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1856,(R Z5308 u126 126),Z1856,Z1856⟩,⟨Z2647,(R Z5871 u126 126),Z2647,Z2647⟩⟩,⟨⟨Z366,Z3773,(R (R (R Z7371 u16 16) u31 31) u80 80),Z366⟩,⟨Z1214,Z4840,Z1214,Z1214⟩,⟨Z2068,Z5505,Z2068,Z2068⟩,⟨(R Z2839 u87 87),(R (R Z6732 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z607,Z4046,(R Z7482 u64 64),Z607⟩,⟨Z1420,(R (R Z4976 u87 87) u124 124),Z1420,Z1420⟩,⟨(R u107 Z2239 107),(R (R Z5601 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3002 43),(R Z6898 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R (R Z7063 u16 16) u80 80),Z35⟩,⟨Z997,(R (R Z4452 u26 26) u90 90),Z7754,Z997⟩,⟨Z1662,(R Z5230 u87 87),Z1662,Z1662⟩,⟨(R u113 Z2517 113),(R (R Z5750 u124 124) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z192,Z3615,(R (R Z7307 u16 16) u80 80),Z192⟩,⟨Z1108,Z4744,Z1108,Z1108⟩,⟨Z1885,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1885,Z1885⟩,⟨(R Z2679 u124 124),(R Z6094 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z406,Z3829,(R (R Z7390 u16 16) u80 80),Z406⟩,⟨Z1244,Z4870,Z1244,Z1244⟩,⟨(R u102 Z2089 102),(R Z5526 u87 87),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2866 u64 64),(R (R Z6772 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4200 u87 87),Z7558,(R u109 Z659 109)⟩,⟨(R Z1464 u124 124),Z4995,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2272 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3073 u64 64),(R Z6933 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z7090,Z88⟩,⟨Z1019,Z4496,Z7783,Z1019⟩,⟨Z1731,Z5253,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z5788 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3658,(R (R Z7327 u16 16) u80 80),(R (R Z272 u14 14) u38 38)⟩,⟨Z1136,Z4783,Z1136,Z1136⟩,⟨(R u102 Z1975 102),(R Z5409 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2734,Z6316,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z498 78),Z3866,Z7414,(R u78 Z498 78)⟩,⟨Z1296,(R (R Z4924 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2175,(R (R Z5557 u87 87) u126 126),Z2175,Z2175⟩,⟨Z2884,Z6803,Z2884,Z2884⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4262 u26 26) u90 90),Z7602,(R Z773 u80 80)⟩,⟨Z1514,Z5015,Z1514,Z1514⟩,⟨(R u109 Z2319 109),(R (R Z5642 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3163,(R (R Z6963 u31 31) u70 70),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z7138,Z139⟩,⟨Z1036,Z4588,(R Z7836 u64 64),Z1036⟩,⟨(R u43 Z1801 43),(R Z5282 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R (R Z5850 u124 124) u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,Z3721,(R (R Z7353 u16 16) u80 80),Z341⟩,⟨Z1167,(R Z4822 u87 87),Z1167,Z1167⟩,⟨Z2035,(R (R Z5442 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2791,Z6582,Z2791,Z2791⟩⟩,⟨⟨(R u107 Z558 107),Z3976,Z7448,(R u107 Z558 107)⟩,⟨Z1393,Z4951,Z1393,Z1393⟩,⟨(R u43 Z2222 43),(R Z5583 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨(R Z907 u26 26),Z4352,Z7646,(R Z907 u26 26)⟩,⟨(R u78 Z1553 78),Z5041,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5665,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3241,(R Z6999 u70 70),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R (R Z7035 u64 64) u70 70),(R u65 Z22 65)⟩,⟨(R Z984 u87 87),(R (R Z4432 u26 26) u90 90),Z7683,(R Z984 u87 87)⟩,⟨(R (R Z1646 u16 16) u31 31),Z5204,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u49 Z2505 49),(R Z5722 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3575,(R (R Z7184 u16 16) u80 80),Z180⟩,⟨Z1096,Z4720,Z1096,Z1096⟩,⟨Z1862,(R (R Z5314 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2652,Z5996,Z2652,Z2652⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R (R (R Z7375 u16 16) u31 31) u80 80),(R Z377 u16 16)⟩,⟨Z1218,(R Z4847 u126 126),Z1218,Z1218⟩,⟨(R u102 Z2076 102),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2844,Z6738,Z2844,Z2844⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4072 u26 26) u90 90),Z7492,(R Z616 u80 80)⟩,⟨Z1430,(R (R Z4980 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2243 43),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R (R Z7067 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z1001,(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z7762 u64 64),Z1001⟩,⟨(R Z1672 u80 80),(R (R Z5235 u26 26) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2522,(R Z5758 u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3619,(R (R Z7314 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1112,(R Z4748 u124 124),Z1112,Z1112⟩,⟨Z1889,Z5363,Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R (R Z6242 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3835,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R Z1248 u87 87),(R Z4886 u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2093,(R Z5531 u87 87),Z2093,Z2093⟩,⟨Z2870,(R (R Z6776 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4204 u26 26) u90 90),Z7569,(R u78 Z703 78)⟩,⟨Z1472,Z5001,Z1472,Z1472⟩,⟨(R Z2294 u124 124),(R (R (R Z5623 u26 26) u90 90) u126 126),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3078 u64 64),(R (R Z6938 u31 31) u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,Z7101,(R u1 Z100 1)⟩,⟨Z1023,Z4516,(R Z7790 u64 64),Z1023⟩,⟨(R Z1756 u38 38),Z5263,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2554 113),(R Z5809 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3684,(R (R Z7333 u16 16) u80 80),Z308⟩,⟨(R Z1145 u70 70),Z4790,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),(R Z5417 u126 126),(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,⟨Z2752,Z6338,Z2752,Z2752⟩⟩,⟨⟨(R u43 Z519 43),Z3875,Z7419,(R u43 Z519 43)⟩,⟨(R Z1305 u90 90),Z4928,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2195,(R (R Z5569 u87 87) u124 124),Z2195,Z2195⟩,⟨Z2890,Z6819,Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4280,(R (R Z7611 u31 31) u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,Z5022,Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R (R Z5646 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R Z6968 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3506,Z7142,Z158⟩,⟨Z1040,(R Z4612 u124 124),Z7844,Z1040⟩,⟨(R u107 Z1819 107),Z5293,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z5854 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3756,(R (R Z7358 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1201,(R (R Z4826 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2046,Z5453,Z2046,Z2046⟩,⟨Z2807,(R Z6649 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z579,(R Z3996 u87 87),Z7456,Z579⟩,⟨Z1399,Z4962,Z1399,Z1399⟩,⟨(R u107 Z2226 107),(R (R Z5587 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,(R Z6873 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R Z930 u90 90),(R (R (R Z4372 u26 26) u87 87) u90 90),Z7650,(R Z930 u90 90)⟩,⟨Z1601,(R Z5045 u126 126),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5692,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3258,(R Z7003 u70 70),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R (R Z7054 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4444 u26 26) u90 90),Z7736,Z989⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5209 u26 26) u90 90),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2509 113),(R Z5736 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z3591,(R (R Z7297 u16 16) u80 80),Z184⟩,⟨Z1100,Z4734,Z1100,Z1100⟩,⟨Z1873,(R (R Z5338 u87 87) u126 126),Z1873,Z1873⟩,⟨Z2661,(R Z6052 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z389,Z3813,(R (R (R Z7382 u16 16) u64 64) u80 80),Z389⟩,⟨Z1222,Z4854,Z1222,Z1222⟩,⟨Z2080,(R (R (R Z5516 u26 26) u87 87) u90 90),Z2080,Z2080⟩,⟨Z2852,(R (R Z6764 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z633 45),Z4100,(R Z7523 u31 31),(R u45 Z633 45)⟩,⟨Z1444,(R (R Z4985 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2247 43),(R (R Z5610 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,Z7073,(R u1 Z44 1)⟩,⟨Z1005,(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z7769 u31 31),Z1005⟩,⟨(R Z1676 u80 80),(R (R Z5240 u26 26) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2526 49),Z5770,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨Z1121,Z4769,Z1121,Z1121⟩,⟨(R u45 Z1910 45),Z5376,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u113 Z2713 113),(R (R (R Z6261 u16 16) u31 31) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3854,Z7398,Z455⟩,⟨(R Z1252 u87 87),(R Z4896 u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5544 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2875,Z6781,Z2875,Z2875⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4232,Z7588,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1494,Z5006,Z1494,Z1494⟩,⟨(R u45 Z2301 45),(R (R Z5634 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),(R Z6943 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7107,(R u65 Z116 65)⟩,⟨Z1028,Z4540,(R (R Z7811 u31 31) u64 64),Z1028⟩,⟨Z1771,Z5270,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z5815 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3707,(R (R Z7338 u16 16) u80 80),Z320⟩,⟨Z1151,(R Z4799 u87 87),Z1151,Z1151⟩,⟨Z2006,(R (R Z5432 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u102 Z2770 102),Z6442,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u107 Z542 107),Z3879,Z7425,(R u107 Z542 107)⟩,⟨(R Z1381 u31 31),Z4933,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R Z2203 u110 110),(R (R Z5574 u87 87) u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2902 49),Z6827,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4312,Z7624,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1528,(R Z5026 u124 124),Z1528,Z1528⟩,⟨(R u109 Z2327 109),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3211,(R (R Z6974 u31 31) u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z164,Z3524,Z7159,Z164⟩,⟨Z1045,Z4676,(R Z7852 u64 64),Z1045⟩,⟨Z1833,Z5298,Z1833,Z1833⟩,⟨Z2626,(R (R Z5860 u124 124) u126 126),Z2626,Z2626⟩⟩,⟨⟨Z353,Z3761,(R (R (R Z7362 u16 16) u31 31) u80 80),Z353⟩,⟨Z1205,(R (R Z4831 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2054,Z5477,Z2054,Z2054⟩,⟨Z2818,Z6694,Z2818,Z2818⟩⟩,⟨⟨Z589,Z4004,(R Z7464 u31 31),Z589⟩,⟨Z1408,(R Z4967 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2230 107),(R (R Z5592 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2970 u26 26),(R Z6883 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4396 u87 87),Z7655,(R Z934 u90 90)⟩,⟨Z1608,(R Z5049 u126 126),Z1608,Z1608⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5700 u126 126),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7008 u64 64) u70 70),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3311 u124 124) u126 126),(R Z7024 u70 70),(R u1 Z4 1)⟩,⟨Z958,(R (R Z4416 u87 87) u126 126),(R Z7663 u31 31),Z958⟩,⟨(R Z1619 u87 87),(R (R Z5054 u124 124) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5707 u126 126),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z173,Z3546,Z7164,Z173⟩,⟨Z1067,Z4696,Z1067,Z1067⟩,⟨Z1849,(R Z5305 u126 126),Z1849,Z1849⟩,⟨Z2642,(R Z5867 u124 124),Z2642,Z2642⟩⟩,⟨⟨Z360,Z3767,(R (R Z7368 u16 16) u80 80),Z360⟩,⟨Z1210,(R (R (R Z4836 u26 26) u90 90) u126 126),Z1210,Z1210⟩,⟨Z2059,(R Z5496 u124 124),Z2059,Z2059⟩,⟨(R Z2836 u87 87),(R Z6719 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z599,(R Z4040 u124 124),Z7479,Z599⟩,⟨Z1413,(R Z4973 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2236 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6895 u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,(R (R Z7059 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z994,(R (R Z4449 u26 26) u90 90),(R (R Z7747 u31 31) u64 64),Z994⟩,⟨Z1656,(R Z5225 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2514 113),(R Z5745 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3602,(R (R Z7303 u16 16) u80 80),Z189⟩,⟨Z1105,Z4740,Z1105,Z1105⟩,⟨Z1881,(R (R Z5346 u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2676 u124 124),(R (R Z6070 u31 31) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3826,(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1241,(R Z4865 u124 124),Z1241,Z1241⟩,⟨(R u102 Z2086 102),(R Z5521 u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2862 u64 64),(R (R Z6769 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4116 u126 126),Z7532,(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z4990 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3061,(R (R (R Z6929 u16 16) u70 70) u80 80),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3405,Z7082,(R u65 Z69 65)⟩,⟨Z1016,(R (R Z4468 u26 26) u90 90),Z7779,Z1016⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z5778,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3651,(R (R (R Z7324 u16 16) u31 31) u80 80),(R (R Z269 u14 14) u38 38)⟩,⟨Z1130,Z4775,Z1130,Z1130⟩,⟨(R u109 Z1931 109),(R Z5388 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3862,(R Z7410 u64 64),(R u78 Z486 78)⟩,⟨(R Z1278 u26 26),(R Z4902 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5553 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2881,Z6794,Z2881,Z2881⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4248 u126 126),Z7599,(R (R Z748 u16 16) u31 31)⟩,⟨Z1506,Z5011,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R (R Z5639 u26 26) u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),(R Z6959 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R Z7129 u31 31),(R u65 Z127 65)⟩,⟨Z1033,Z4572,(R (R Z7817 u31 31) u64 64),Z1033⟩,⟨Z1781,Z5279,Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R Z5845 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3715,(R (R (R Z7345 u16 16) u31 31) u80 80),Z331⟩,⟨Z1160,(R Z4814 u87 87),Z1160,Z1160⟩,⟨Z2022,(R (R Z5439 u26 26) u90 90),Z2022,Z2022⟩,⟨(R Z2782 u126 126),Z6562,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z3884,(R Z7433 u64 64),(R u107 Z554 107)⟩,⟨Z1387,Z4943,Z1387,Z1387⟩,⟨(R u43 Z2214 43),(R Z5580 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),(R Z6847 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4320 u26 26) u90 90),(R Z7631 u64 64),(R Z904 u26 26)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5038,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5660 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3237 u31 31),(R (R Z6993 u31 31) u70 70),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3315 u124 124),(R Z7029 u70 70),(R u65 Z19 65)⟩,⟨Z971,(R (R Z4426 u26 26) u90 90),(R Z7677 u64 64),Z971⟩,⟨(R Z1624 u87 87),Z5198,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2490 49),Z5713,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3559,(R (R Z7175 u16 16) u80 80),Z177⟩,⟨Z1093,(R Z4712 u124 124),Z1093,Z1093⟩,⟨Z1858,(R (R Z5310 u124 124) u126 126),Z1858,Z1858⟩,⟨Z2648,(R (R Z5872 u124 124) u126 126),Z2648,Z2648⟩⟩,⟨⟨Z369,Z3774,(R (R (R Z7372 u16 16) u31 31) u80 80),Z369⟩,⟨Z1215,Z4842,Z1215,Z1215⟩,⟨Z2069,(R Z5507 u124 124),Z2069,Z2069⟩,⟨Z2840,Z6733,Z2840,Z2840⟩⟩,⟨⟨(R Z612 u80 80),Z4048,(R Z7485 u64 64),(R Z612 u80 80)⟩,⟨Z1421,(R (R Z4977 u87 87) u126 126),Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R (R Z5602 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R (R Z7064 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z998,(R (R Z4454 u26 26) u90 90),Z7757,Z998⟩,⟨Z1664,(R (R Z5232 u87 87) u124 124),Z1664,Z1664⟩,⟨(R u113 Z2518 113),(R Z5751 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z193,Z3616,(R (R Z7308 u16 16) u80 80),Z193⟩,⟨Z1109,Z4745,Z1109,Z1109⟩,⟨Z1886,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1886,Z1886⟩,⟨(R Z2680 u124 124),(R (R Z6098 u64 64) u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u1 Z411 1)⟩,⟨Z1245,Z4872,Z1245,Z1245⟩,⟨(R u102 Z2090 102),(R Z5527 u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2867,(R (R Z6773 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4201 u26 26) u90 90),(R Z7560 u64 64),(R u109 Z660 109)⟩,⟨(R (R Z1465 u90 90) u124 124),Z4997,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3074 u64 64),(R Z6934 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,Z7095,(R u1 Z89 1)⟩,⟨Z1020,(R Z4508 u126 126),Z7785,Z1020⟩,⟨Z1746,(R Z5255 u124 124),Z1746,Z1746⟩,⟨(R u113 Z2551 113),Z5802,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3680,(R (R Z7328 u16 16) u80 80),(R (R Z273 u14 14) u38 38)⟩,⟨Z1139,(R Z4785 u87 87),Z1139,Z1139⟩,⟨(R u102 Z1981 102),(R Z5410 u126 126),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2736,(R Z6320 u31 31),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z503 78),Z3868,(R Z7415 u31 31),(R u78 Z503 78)⟩,⟨(R Z1301 u90 90),Z4925,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2176,(R Z5558 u87 87),Z2176,Z2176⟩,⟨Z2886,(R Z6805 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4263 u26 26) u90 90),(R Z7604 u64 64),(R Z774 u80 80)⟩,⟨Z1515,(R Z5018 u124 124),Z1515,Z1515⟩,⟨(R u109 Z2320 109),(R (R Z5643 u26 26) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3165,(R Z6965 u70 70),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7139,Z141⟩,⟨Z1037,Z4600,(R Z7839 u64 64),Z1037⟩,⟨(R u43 Z1802 43),(R Z5283 u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R Z5851 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3722,(R (R (R Z7354 u16 16) u31 31) u80 80),Z344⟩,⟨(R Z1169 u31 31),(R (R Z4823 u87 87) u124 124),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2041,Z5443,Z2041,Z2041⟩,⟨Z2795,Z6584,Z2795,Z2795⟩⟩,⟨⟨Z559,Z3984,Z7449,Z559⟩,⟨Z1394,(R (R Z4953 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u43 Z2223 43),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,Z6851,Z2947,Z2947⟩⟩,⟨⟨(R Z908 u26 26),(R Z4360 u124 124),Z7647,(R Z908 u26 26)⟩,⟨(R u78 Z1559 78),Z5042,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5677 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3244,(R (R Z7000 u64 64) u70 70),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R (R Z7036 u64 64) u70 70),(R u65 Z23 65)⟩,⟨(R Z985 u87 87),(R (R Z4434 u26 26) u90 90),(R Z7684 u64 64),(R Z985 u87 87)⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z5205 u124 124),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5723 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3578,(R (R Z7293 u16 16) u80 80),Z181⟩,⟨Z1097,(R (R Z4724 u124 124) u126 126),Z1097,Z1097⟩,⟨Z1863,(R Z5324 u124 124),Z1863,Z1863⟩,⟨Z2653,(R Z6026 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R Z378 u16 16),Z3800,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R Z378 u16 16)⟩,⟨Z1219,Z4848,Z1219,Z1219⟩,⟨(R u102 Z2077 102),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2846,Z6739,Z2846,Z2846⟩⟩,⟨⟨(R Z617 u80 80),Z4076,Z7502,(R Z617 u80 80)⟩,⟨Z1431,(R (R Z4981 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2244 43),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3016 43),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,Z7068,(R u1 Z41 1)⟩,⟨Z1002,(R (R (R Z4459 u26 26) u90 90) u124 124),Z7766,Z1002⟩,⟨Z1673,(R (R Z5236 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u49 Z2523 49),(R Z5759 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R (R Z7315 u16 16) u80 80),(R u1 Z213 1)⟩,⟨Z1113,(R Z4749 u126 126),Z1113,Z1113⟩,⟨Z1890,(R Z5371 u126 126),Z1890,Z1890⟩,⟨Z2705,(R (R Z6245 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R (R Z7395 u16 16) u80 80),(R u65 Z437 65)⟩,⟨(R Z1249 u87 87),(R Z4887 u126 126),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2094,(R Z5537 u87 87),Z2094,Z2094⟩,⟨Z2871,(R (R Z6777 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4206,(R Z7570 u31 31),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1473,Z5002,Z1473,Z1473⟩,⟨(R u45 Z2298 45),(R (R Z5624 u26 26) u90 90),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,(R Z6940 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,Z7102,(R u1 Z101 1)⟩,⟨Z1024,Z4520,(R Z7793 u64 64),Z1024⟩,⟨(R u102 Z1768 102),(R Z5265 u124 124),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2555 113),(R Z5811 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3686,(R (R Z7334 u16 16) u80 80),Z309⟩,⟨(R Z1146 u70 70),Z4792,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R (R Z5418 u26 26) u87 87) u90 90),(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,⟨(R Z2757 u38 38),Z6342,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u43 Z522 43),Z3876,Z7420,(R u43 Z522 43)⟩,⟨Z1306,Z4930,Z1306,Z1306⟩,⟨Z2196,(R (R Z5570 u87 87) u126 126),Z2196,Z2196⟩,⟨Z2891,(R Z6821 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4296,(R Z7617 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1519,Z5023,Z1519,Z1519⟩,⟨(R u109 Z2324 109),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3517,(R Z7150 u31 31),Z159⟩,⟨Z1041,(R Z4616 u126 126),(R Z7845 u64 64),Z1041⟩,⟨(R u107 Z1827 107),(R Z5295 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z5856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3758,(R (R Z7359 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1202,(R (R Z4827 u26 26) u90 90),Z1202,Z1202⟩,⟨Z2047,Z5458,Z2047,Z2047⟩,⟨Z2810,(R Z6669 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z3998 u26 26) u90 90),Z7457,(R Z586 u16 16)⟩,⟨Z1403,(R Z4963 u124 124),Z1403,Z1403⟩,⟨(R u107 Z2227 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,Z6875,Z2958,Z2958⟩⟩,⟨⟨(R Z931 u90 90),(R Z4380 u87 87),(R Z7651 u64 64),(R Z931 u90 90)⟩,⟨Z1602,Z5046,Z1602,Z1602⟩,⟨Z2435,(R Z5696 u126 126),Z2435,Z2435⟩,⟨Z3260,(R Z7004 u70 70),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R (R Z7055 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z990,(R (R Z4445 u26 26) u90 90),(R Z7740 u64 64),Z990⟩,⟨(R (R Z1651 u16 16) u64 64),Z5218,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5738,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3595,(R (R Z7298 u16 16) u80 80),Z185⟩,⟨Z1101,Z4736,Z1101,Z1101⟩,⟨Z1876,(R (R Z5340 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2666,(R Z6054 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z398,Z3816,(R (R Z7383 u16 16) u80 80),Z398⟩,⟨Z1224,(R Z4856 u124 124),Z1224,Z1224⟩,⟨Z2081,(R (R (R Z5517 u26 26) u87 87) u90 90),Z2081,Z2081⟩,⟨Z2853,(R (R Z6765 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z634 45),Z4104,Z7526,(R u45 Z634 45)⟩,⟨Z1445,(R (R Z4986 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2248 43),(R (R Z5611 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,(R Z7074 u31 31),(R u1 Z45 1)⟩,⟨Z1006,(R (R (R Z4463 u26 26) u90 90) u126 126),(R Z7771 u31 31),Z1006⟩,⟨(R Z1677 u80 80),(R (R Z5241 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2527 49),(R Z5771 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R (R Z7320 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1122,(R (R Z4771 u26 26) u90 90),Z1122,Z1122⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5379 u124 124),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z6262 u16 16) u31 31) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3858,Z7399,Z459⟩,⟨Z1254,(R Z4898 u124 124),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5547 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2877,Z6784,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4236,Z7592,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1496,Z5007,Z1496,Z1496⟩,⟨(R u45 Z2306 45),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3121 45),(R (R Z6945 u64 64) u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7108,(R u65 Z117 65)⟩,⟨Z1029,(R Z4548 u126 126),(R Z7813 u31 31),Z1029⟩,⟨Z1772,Z5271,Z1772,Z1772⟩,⟨Z2574,(R Z5816 u126 126),Z2574,Z2574⟩⟩,⟨⟨Z321,Z3708,(R (R Z7339 u16 16) u80 80),Z321⟩,⟨Z1152,(R (R Z4800 u26 26) u90 90),Z1152,Z1152⟩,⟨Z2017,(R (R Z5433 u26 26) u90 90),Z2017,Z2017⟩,⟨(R u102 Z2772 102),Z6458,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u107 Z545 107),Z3880,(R Z7426 u31 31),(R u107 Z545 107)⟩,⟨(R Z1382 u31 31),(R Z4934 u124 124),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R Z2204 u110 110),(R Z5576 u87 87),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2916,(R Z6828 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4316 u87 87),Z7625,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1534,(R Z5027 u126 126),Z1534,Z1534⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z5651 u26 26) u90 90) u124 124),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3232 u64 64),(R Z6977 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3528,Z7160,Z165⟩,⟨Z1056,Z4680,Z1056,Z1056⟩,⟨Z1837,Z5299,Z1837,Z1837⟩,⟨Z2628,(R Z5861 u124 124),Z2628,Z2628⟩⟩,⟨⟨Z354,Z3762,(R (R Z7363 u16 16) u80 80),Z354⟩,⟨Z1206,(R (R Z4832 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2055,(R Z5478 u124 124),Z2055,Z2055⟩,⟨Z2819,Z6702,Z2819,Z2819⟩⟩,⟨⟨(R Z590 u16 16),Z4012,(R (R Z7467 u31 31) u64 64),(R Z590 u16 16)⟩,⟨Z1409,(R Z4968 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2232 107),(R (R Z5593 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2971 u26 26),(R (R (R Z6885 u16 16) u70 70) u80 80),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z936,(R Z4400 u87 87),Z7656,Z936⟩,⟨Z1610,Z5050,Z1610,Z1610⟩,⟨(R (R Z2459 u16 16) u64 64),Z5701,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3298,(R (R (R Z7015 u31 31) u64 64) u70 70),Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3312 u124 124) u126 126),(R (R Z7026 u64 64) u70 70),(R u1 Z8 1)⟩,⟨Z959,(R Z4420 u87 87),(R Z7665 u31 31),Z959⟩,⟨(R Z1620 u87 87),(R Z5055 u124 124),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2484 u80 80) u110 110),Z5708,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z174,Z3553,Z7165,Z174⟩,⟨(R Z1089 u87 87),(R Z4700 u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1850,Z5306,Z1850,Z1850⟩,⟨Z2645,(R Z5868 u126 126),Z2645,Z2645⟩⟩,⟨⟨Z363,Z3769,(R (R (R Z7369 u16 16) u64 64) u80 80),Z363⟩,⟨Z1211,(R (R Z4837 u26 26) u90 90),Z1211,Z1211⟩,⟨Z2066,Z5498,Z2066,Z2066⟩,⟨(R Z2837 u87 87),(R Z6726 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z605,(R Z4042 u126 126),Z7480,Z605⟩,⟨Z1418,(R Z4974 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2237 107),(R (R Z5598 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6896 u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R (R (R Z7060 u16 16) u31 31) u80 80),(R u65 Z32 65)⟩,⟨Z995,(R (R Z4450 u26 26) u90 90),Z7749,Z995⟩,⟨Z1658,(R Z5226 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2515 113),(R Z5748 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3613,(R (R Z7305 u16 16) u80 80),Z190⟩,⟨Z1106,Z4741,Z1106,Z1106⟩,⟨Z1882,(R (R Z5347 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2677,(R (R Z6072 u31 31) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R Z404 u80 80),Z3827,(R (R Z7388 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1242,(R Z4866 u126 126),Z1242,Z1242⟩,⟨(R u102 Z2087 102),(R Z5522 u87 87),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2864 u64 64),(R (R Z6770 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4120,(R Z7544 u31 31),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),Z4991,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R (R Z5616 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3066,(R (R (R Z6930 u16 16) u70 70) u80 80),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,Z7086,(R u65 Z70 65)⟩,⟨Z1017,Z4472,(R Z7781 u64 64),Z1017⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5246 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z5786 u124 124) u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3654,(R (R Z7325 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1132,(R Z4781 u124 124),Z1132,Z1132⟩,⟨(R u102 Z1970 102),Z5398,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2726 113),Z6302,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3863,Z7411,(R u78 Z492 78)⟩,⟨(R Z1279 u26 26),(R Z4903 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5554 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,Z6796,Z2882,Z2882⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4252,Z7600,(R (R Z749 u16 16) u31 31)⟩,⟨Z1507,Z5012,Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R Z6961 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,Z7132,(R u65 Z128 65)⟩,⟨Z1034,Z4576,(R Z7832 u64 64),Z1034⟩,⟨Z1784,Z5280,Z1784,Z1784⟩,⟨(R u49 Z2591 49),Z5846,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z333,Z3716,(R (R Z7349 u16 16) u80 80),Z333⟩,⟨Z1161,(R Z4816 u87 87),Z1161,Z1161⟩,⟨Z2029,(R (R (R Z5440 u26 26) u90 90) u124 124),Z2029,Z2029⟩,⟨Z2787,Z6574,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z3885,Z7444,(R u107 Z556 107)⟩,⟨Z1388,Z4946,Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R (R Z5581 u87 87) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z6848 u31 31),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z905 u26 26),Z4324,(R Z7632 u64 64),(R Z905 u26 26)⟩,⟨Z1547,(R Z5039 u124 124),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5661 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3238,(R Z6996 u70 70),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3316 u124 124) u126 126),(R (R Z7030 u64 64) u70 70),(R u65 Z20 65)⟩,⟨Z982,(R (R Z4428 u26 26) u90 90),Z7680,Z982⟩,⟨Z1625,Z5199,Z1625,Z1625⟩,⟨(R u49 Z2491 49),Z5718,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3561,(R (R Z7176 u16 16) u80 80),Z178⟩,⟨(R Z1094 u87 87),(R Z4714 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1859,(R Z5311 u124 124),Z1859,Z1859⟩,⟨Z2650,(R (R Z5966 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨Z372,Z3793,(R (R (R Z7373 u16 16) u31 31) u80 80),Z372⟩,⟨Z1216,Z4844,Z1216,Z1216⟩,⟨(R Z2073 u38 38),(R (R (R Z5509 u26 26) u87 87) u90 90),(R Z2073 u38 38),(R Z2073 u38 38)⟩,⟨Z2841,Z6735,Z2841,Z2841⟩⟩,⟨⟨(R Z613 u80 80),Z4056,(R Z7487 u64 64),(R Z613 u80 80)⟩,⟨Z1422,(R Z4978 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2241 107),(R (R Z5603 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3007 43),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7065 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z999,(R (R Z4456 u26 26) u90 90),Z7760,Z999⟩,⟨Z1666,(R (R Z5233 u87 87) u126 126),Z1666,Z1666⟩,⟨(R u113 Z2519 113),(R Z5752 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R (R Z7310 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1110,Z4746,Z1110,Z1110⟩,⟨Z1887,(R (R Z5351 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R (R Z6108 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R (R Z7392 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1246,(R Z4873 u124 124),Z1246,Z1246⟩,⟨(R u102 Z2091 102),(R (R Z5529 u87 87) u124 124),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2868,(R (R Z6774 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4202 u26 26) u90 90),(R Z7566 u64 64),(R u109 Z663 109)⟩,⟨Z1466,(R Z4999 u124 124),Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R (R Z5621 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3075 u64 64),(R Z6936 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7097,(R u1 Z91 1)⟩,⟨Z1021,Z4512,Z7787,Z1021⟩,⟨(R Z1754 u38 38),(R Z5256 u126 126),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2552 113),(R Z5805 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3682,(R (R Z7330 u16 16) u80 80),Z300⟩,⟨(R Z1142 u70 70),(R (R Z4786 u26 26) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5413 u126 126),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2745,Z6334,Z2745,Z2745⟩⟩,⟨⟨(R Z509 u90 90),Z3873,Z7417,(R Z509 u90 90)⟩,⟨(R Z1302 u90 90),Z4926,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2177,(R Z5566 u87 87),Z2177,Z2177⟩,⟨Z2888,Z6809,Z2888,Z2888⟩⟩,⟨⟨(R Z775 u80 80),Z4268,(R Z7608 u31 31),(R Z775 u80 80)⟩,⟨Z1516,(R Z5019 u126 126),Z1516,Z1516⟩,⟨(R u109 Z2321 109),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3176,(R Z6966 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z148,Z3500,Z7140,Z148⟩,⟨Z1038,Z4604,(R Z7842 u64 64),Z1038⟩,⟨Z1807,Z5284,Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z5852 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3733,(R (R Z7356 u16 16) u80 80),(R Z347 u87 87)⟩,⟨(R Z1172 u31 31),(R (R Z4824 u87 87) u126 126),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2043,Z5447,Z2043,Z2043⟩,⟨Z2796,Z6588,Z2796,Z2796⟩⟩,⟨⟨Z565,Z3990,(R Z7452 u64 64),Z565⟩,⟨Z1395,Z4954,Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R (R Z5585 u87 87) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,(R Z6855 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z921,Z4368,Z7648,Z921⟩,⟨(R (R Z1567 u90 90) u126 126),Z5043,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5678 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3246,(R (R Z7001 u31 31) u70 70),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R (R Z7037 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z986,(R (R Z4436 u26 26) u90 90),(R Z7686 u64 64),Z986⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z5206 u126 126),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2507 113),Z5724,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3579,(R (R Z7294 u16 16) u80 80),Z182⟩,⟨Z1098,(R Z4728 u124 124),Z1098,Z1098⟩,⟨Z1867,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1867,Z1867⟩,⟨Z2654,(R Z6042 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z385,Z3801,(R (R Z7377 u16 16) u80 80),Z385⟩,⟨Z1220,Z4849,Z1220,Z1220⟩,⟨(R u102 Z2078 102),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2847,Z6743,Z2847,Z2847⟩⟩,⟨⟨Z618,Z4080,Z7507,Z618⟩,⟨Z1432,(R (R Z4982 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u43 Z2245 43),(R (R Z5607 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,Z7070,(R u1 Z42 1)⟩,⟨Z1003,(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z7767 u64 64),Z1003⟩,⟨(R Z1674 u80 80),(R (R Z5237 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2524 49),Z5760,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R (R Z7316 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1114,Z4750,Z1114,Z1114⟩,⟨(R u45 Z1904 45),Z5373,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨(R Z1250 u87 87),Z4894,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2095,(R (R Z5540 u87 87) u126 126),Z2095,Z2095⟩,⟨Z2872,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4208,Z7574,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R Z1489 u31 31),Z5003,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2299 45),(R (R Z5632 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3108 45),(R Z6941 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7103,(R u1 Z104 1)⟩,⟨Z1026,Z4532,(R Z7796 u64 64),Z1026⟩,⟨(R u102 Z1769 102),(R Z5266 u126 126),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2556 113),(R Z5812 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3688,(R (R (R Z7335 u16 16) u31 31) u80 80),Z310⟩,⟨(R Z1147 u70 70),Z4793,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R Z5428 u87 87) u124 124),(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,⟨(R Z2759 u38 38),Z6404,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u43 Z525 43),Z3877,(R Z7422 u64 64),(R u43 Z525 43)⟩,⟨Z1360,Z4931,Z1360,Z1360⟩,⟨Z2201,(R Z5571 u87 87),Z2201,Z2201⟩,⟨Z2892,Z6824,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4300,Z7618,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5024,Z1521,Z1521⟩,⟨(R u109 Z2325 109),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R Z6972 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3519,(R (R Z7151 u31 31) u64 64),Z160⟩,⟨Z1042,Z4617,(R Z7848 u64 64),Z1042⟩,⟨(R u107 Z1828 107),(R Z5296 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z5858 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3759,(R (R Z7360 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1203,(R (R Z4828 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2048,(R Z5461 u124 124),Z2048,Z2048⟩,⟨Z2815,Z6678,Z2815,Z2815⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z3999 u26 26) u90 90),Z7458,(R Z587 u16 16)⟩,⟨Z1404,Z4965,Z1404,Z1404⟩,⟨(R u107 Z2228 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2960,Z6876,Z2960,Z2960⟩⟩,⟨⟨Z932,(R Z4384 u87 87),(R Z7652 u31 31),Z932⟩,⟨Z1604,Z5047,Z1604,Z1604⟩,⟨(R Z2456 u64 64),Z5697,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R Z7005 u70 70),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R (R Z7056 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z991,(R (R Z4446 u26 26) u90 90),(R Z7743 u31 31),Z991⟩,⟨Z1652,Z5221,Z1652,Z1652⟩,⟨(R u113 Z2511 113),Z5742,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3596,(R (R (R Z7299 u16 16) u31 31) u80 80),Z186⟩,⟨Z1102,(R Z4737 u87 87),Z1102,Z1102⟩,⟨Z1878,(R (R Z5341 u26 26) u90 90),Z1878,Z1878⟩,⟨Z2667,(R Z6056 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3817,(R (R Z7384 u16 16) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1238,(R Z4857 u126 126),Z1238,Z1238⟩,⟨Z2082,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z2082,Z2082⟩,⟨Z2856,(R (R Z6766 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u45 Z637 45),Z4108,Z7528,(R u45 Z637 45)⟩,⟨Z1447,(R (R Z4987 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2249 43),(R (R Z5612 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7076,(R u65 Z63 65)⟩,⟨Z1007,(R (R (R Z4464 u26 26) u90 90) u126 126),(R (R Z7775 u31 31) u64 64),Z1007⟩,⟨Z1678,(R (R Z5242 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u49 Z2528 49),(R Z5772 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R (R Z7321 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1123,Z4772,Z1123,Z1123⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5380 u126 126),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2718 113),(R (R (R Z6263 u16 16) u31 31) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,Z3859,Z7401,Z463⟩,⟨Z1266,(R Z4899 u126 126),Z1266,Z1266⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5548 u87 87) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2878,Z6788,Z2878,Z2878⟩⟩,⟨⟨Z724,Z4240,Z7593,Z724⟩,⟨Z1497,Z5008,Z1497,Z1497⟩,⟨(R u45 Z2307 45),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3143 109),(R Z6947 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7109,(R u65 Z118 65)⟩,⟨Z1030,Z4552,(R (R Z7814 u31 31) u64 64),Z1030⟩,⟨(R u102 Z1774 102),(R Z5274 u124 124),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2576 49),Z5839,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z323,Z3710,(R (R Z7340 u16 16) u80 80),Z323⟩,⟨Z1154,(R Z4810 u124 124),Z1154,Z1154⟩,⟨Z2018,(R (R Z5434 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2773,Z6460,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z547 107),Z3881,Z7429,(R u107 Z547 107)⟩,⟨(R Z1383 u31 31),(R Z4935 u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2206 u110 110),(R Z5577 u87 87),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2921 113),Z6843,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4317 u26 26) u90 90),(R Z7626 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5028,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6978 u70 70),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z166,Z3536,Z7161,Z166⟩,⟨Z1057,(R Z4684 u124 124),Z1057,Z1057⟩,⟨Z1843,Z5302,Z1843,Z1843⟩,⟨Z2633,(R Z5864 u126 126),Z2633,Z2633⟩⟩,⟨⟨Z356,Z3763,(R (R Z7364 u16 16) u80 80),Z356⟩,⟨Z1207,(R (R Z4833 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2056,Z5480,Z2056,Z2056⟩,⟨Z2821,(R Z6708 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z591 u16 16),Z4016,(R Z7473 u64 64),(R Z591 u16 16)⟩,⟨Z1410,(R Z4969 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2233 107),(R (R Z5594 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6886 u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z941,(R Z4404 u87 87),(R Z7659 u64 64),Z941⟩,⟨Z1611,(R Z5051 u124 124),Z1611,Z1611⟩,⟨(R (R Z2460 u16 16) u64 64),Z5704,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3299,(R (R Z7021 u64 64) u70 70),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3313 u124 124) u126 126),(R Z7027 u70 70),(R u1 Z11 1)⟩,⟨Z960,(R (R Z4422 u26 26) u90 90),(R (R Z7666 u31 31) u64 64),Z960⟩,⟨Z1621,(R Z5056 u126 126),Z1621,Z1621⟩,⟨(R (R Z2485 u80 80) u110 110),Z5710,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z175,Z3555,(R Z7166 u64 64),Z175⟩,⟨(R Z1090 u87 87),(R Z4704 u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,(R Z5307 u124 124),Z1853,Z1853⟩,⟨Z2646,(R (R Z5869 u124 124) u126 126),Z2646,Z2646⟩⟩,⟨⟨Z365,Z3771,(R (R (R Z7370 u16 16) u31 31) u80 80),Z365⟩,⟨Z1212,Z4839,Z1212,Z1212⟩,⟨Z2067,(R Z5503 u124 124),Z2067,Z2067⟩,⟨(R Z2838 u87 87),(R (R Z6730 u64 64) u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z606,(R Z4044 u126 126),Z7481,Z606⟩,⟨Z1419,(R Z4975 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2238 107),(R (R Z5599 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R Z6897 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R Z7062 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z996,(R (R Z4451 u26 26) u90 90),(R Z7753 u64 64),Z996⟩,⟨Z1660,(R Z5228 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2516 113),Z5749,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z3614,(R (R (R Z7306 u16 16) u64 64) u80 80),Z191⟩,⟨Z1107,Z4742,Z1107,Z1107⟩,⟨Z1884,(R (R Z5348 u26 26) u90 90),Z1884,Z1884⟩,⟨(R Z2678 u124 124),(R Z6088 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3828,(R (R Z7389 u16 16) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1243,Z4867,Z1243,Z1243⟩,⟨(R u102 Z2088 102),(R Z5523 u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2865 u64 64),(R (R (R Z6771 u16 16) u31 31) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4196,(R (R Z7545 u31 31) u64 64),(R u109 Z657 109)⟩,⟨(R (R Z1463 u90 90) u124 124),Z4993,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R (R Z5618 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,(R Z7087 u31 31),(R u65 Z71 65)⟩,⟨Z1018,Z4492,Z7782,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5252,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5787 u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3656,(R (R Z7326 u16 16) u80 80),(R (R Z271 u14 14) u38 38)⟩,⟨Z1134,(R Z4782 u126 126),Z1134,Z1134⟩,⟨(R u102 Z1972 102),(R Z5406 u126 126),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2731,Z6314,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z496 78),Z3864,Z7413,(R u78 Z496 78)⟩,⟨Z1293,(R Z4923 u87 87),Z1293,Z1293⟩,⟨Z2155,(R (R Z5556 u87 87) u124 124),Z2155,Z2155⟩,⟨Z2883,Z6801,Z2883,Z2883⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4261 u26 26) u90 90),Z7601,(R Z772 u80 80)⟩,⟨Z1513,Z5014,Z1513,Z1513⟩,⟨(R u45 Z2312 45),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),(R Z6962 u70 70),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7136 u64 64),(R u65 Z130 65)⟩,⟨Z1035,(R Z4584 u126 126),Z7834,Z1035⟩,⟨(R u43 Z1789 43),Z5281,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z5848 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z3719,(R (R (R Z7352 u16 16) u64 64) u80 80),Z335⟩,⟨Z1164,(R Z4817 u87 87),Z1164,Z1164⟩,⟨Z2032,(R (R (R Z5441 u26 26) u90 90) u126 126),Z2032,Z2032⟩,⟨Z2790,Z6576,Z2790,Z2790⟩⟩,⟨⟨(R u107 Z557 107),Z3886,(R Z7445 u31 31),(R u107 Z557 107)⟩,⟨Z1391,(R Z4950 u126 126),Z1391,Z1391⟩,⟨(R u43 Z2221 43),(R (R Z5582 u87 87) u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,Z6849,Z2942,Z2942⟩⟩,⟨⟨Z906,Z4326,(R Z7644 u31 31),Z906⟩,⟨(R u78 Z1548 78),(R Z5040 u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5663,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3239,(R Z6997 u70 70),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R (R Z7033 u64 64) u70 70),(R u65 Z21 65)⟩,⟨(R Z983 u87 87),(R (R Z4430 u26 26) u90 90),(R Z7681 u64 64),(R Z983 u87 87)⟩,⟨Z1636,Z5202,Z1636,Z1636⟩,⟨(R u49 Z2495 49),Z5720,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z179,Z3572,(R (R (R Z7180 u16 16) u31 31) u80 80),Z179⟩,⟨Z1095,(R Z4716 u126 126),Z1095,Z1095⟩,⟨Z1861,(R Z5312 u126 126),Z1861,Z1861⟩,⟨Z2651,Z5994,Z2651,Z2651⟩⟩,⟨⟨Z376,Z3794,(R (R (R Z7374 u16 16) u31 31) u80 80),Z376⟩,⟨Z1217,(R Z4846 u124 124),Z1217,Z1217⟩,⟨(R Z2075 u38 38),(R (R (R Z5510 u26 26) u87 87) u90 90),(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨Z2843,Z6736,Z2843,Z2843⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4070 u26 26) u90 90),(R Z7488 u64 64),(R Z614 u80 80)⟩,⟨Z1423,(R (R Z4979 u26 26) u90 90),Z1423,Z1423⟩,⟨Z2242,(R (R Z5604 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u43 Z3009 43),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R (R Z7066 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1000,(R (R (R Z4457 u26 26) u90 90) u124 124),Z7761,Z1000⟩,⟨Z1669,(R Z5234 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2521 113),Z5755,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R (R (R Z7312 u16 16) u31 31) u80 80),(R u1 Z200 1)⟩,⟨Z1111,Z4747,Z1111,Z1111⟩,⟨Z1888,Z5358,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z6166 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z429,Z3832,(R (R Z7393 u16 16) u80 80),Z429⟩,⟨Z1247,(R Z4874 u126 126),Z1247,Z1247⟩,⟨Z2092,(R (R Z5530 u87 87) u126 126),Z2092,Z2092⟩,⟨Z2869,(R (R Z6775 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4203 u26 26) u90 90),Z7568,(R u109 Z664 109)⟩,⟨Z1471,(R Z5000 u126 126),Z1471,Z1471⟩,⟨(R u107 Z2277 107),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3077 u64 64),(R Z6937 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,Z7098,(R u1 Z92 1)⟩,⟨Z1022,Z4514,Z7789,Z1022⟩,⟨Z1755,Z5257,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z5806,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z304,Z3683,(R (R (R Z7331 u16 16) u64 64) u80 80),Z304⟩,⟨(R Z1144 u70 70),Z4789,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R Z5415 u124 124) u126 126),(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,⟨Z2749,Z6336,Z2749,Z2749⟩⟩,⟨⟨Z512,Z3874,Z7418,Z512⟩,⟨(R Z1304 u90 90),Z4927,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,(R Z5567 u87 87),Z2178,Z2178⟩,⟨Z2889,(R Z6817 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z776,Z4275,(R Z7610 u31 31),Z776⟩,⟨Z1517,Z5020,Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z6967 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z152,Z3501,Z7141,Z152⟩,⟨Z1039,Z4608,Z7843,Z1039⟩,⟨(R u107 Z1815 107),Z5292,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z5853,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z348,Z3735,(R (R Z7357 u16 16) u80 80),Z348⟩,⟨(R Z1173 u31 31),(R Z4825 u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2044,(R Z5451 u124 124),Z2044,Z2044⟩,⟨Z2797,(R Z6616 u31 31),Z2797,Z2797⟩⟩,⟨⟨Z573,Z3992,Z7455,Z573⟩,⟨Z1398,Z4959,Z1398,Z1398⟩,⟨(R u43 Z2225 43),(R (R Z5586 u87 87) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2952,(R (R Z6862 u31 31) u64 64),Z2952,Z2952⟩⟩,⟨⟨Z922,(R (R (R Z4370 u26 26) u87 87) u90 90),Z7649,Z922⟩,⟨Z1599,(R Z5044 u124 124),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5679,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3252,(R Z7002 u70 70),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7053 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z988 u87 87),(R (R Z4442 u26 26) u90 90),(R Z7687 u64 64),(R Z988 u87 87)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z5207,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5735 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,Z3589,(R (R Z7295 u16 16) u80 80),Z183⟩,⟨Z1099,(R Z4732 u126 126),Z1099,Z1099⟩,⟨Z1870,(R Z5330 u87 87),Z1870,Z1870⟩,⟨Z2660,(R Z6044 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z386,Z3810,(R (R Z7379 u16 16) u80 80),Z386⟩,⟨Z1221,Z4850,Z1221,Z1221⟩,⟨(R u102 Z2079 102),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2850,Z6745,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z631 45),Z4088,(R Z7511 u64 64),(R u45 Z631 45)⟩,⟨Z1433,(R (R Z4984 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u43 Z2246 43),(R (R Z5608 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,Z7072,(R u1 Z43 1)⟩,⟨Z1004,(R (R (R Z4461 u26 26) u90 90) u126 126),(R Z7768 u64 64),Z1004⟩,⟨(R Z1675 u80 80),(R (R Z5238 u26 26) u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2525 49),Z5769,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R (R Z7317 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1115,Z4768,Z1115,Z1115⟩,⟨(R u45 Z1905 45),Z5375,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R (R Z6247 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z449 65)⟩,⟨(R Z1251 u87 87),(R Z4895 u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2100,(R Z5542 u87 87),Z2100,Z2100⟩,⟨Z2874,Z6779,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),Z4220,(R Z7577 u64 64),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R Z1490 u31 31),Z5005,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2300 45),(R (R Z5633 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3113 45),(R Z6942 u70 70),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7104,(R u65 Z115 65)⟩,⟨Z1027,Z4536,(R (R Z7802 u31 31) u64 64),Z1027⟩,⟨(R u102 Z1770 102),Z5268,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2557 113),(R (R Z5814 u124 124) u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z3696,(R (R Z7337 u16 16) u80 80),Z314⟩,⟨Z1149,Z4798,Z1149,Z1149⟩,⟨Z1996,(R (R Z5431 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u102 Z2763 102),Z6416,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u43 Z531 43),Z3878,Z7424,(R u43 Z531 43)⟩,⟨Z1362,Z4932,Z1362,Z1362⟩,⟨(R Z2202 u110 110),(R Z5573 u87 87),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2893,Z6825,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4308 u126 126),Z7620,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1523,Z5025,Z1523,Z1523⟩,⟨(R u109 Z2326 109),(R (R Z5649 u26 26) u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3184 u64 64),(R Z6973 u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3521,Z7158,Z161⟩,⟨Z1044,Z4620,(R Z7851 u64 64),Z1044⟩,⟨(R u107 Z1830 107),Z5297,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),Z5859,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3760,(R (R (R Z7361 u16 16) u64 64) u80 80),(R Z352 u87 87)⟩,⟨Z1204,(R (R Z4829 u26 26) u90 90),Z1204,Z1204⟩,⟨Z2049,Z5463,Z2049,Z2049⟩,⟨Z2816,Z6690,Z2816,Z2816⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4000 u26 26) u90 90),(R Z7460 u64 64),(R Z588 u16 16)⟩,⟨Z1407,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1407,Z1407⟩,⟨(R u107 Z2229 107),(R (R Z5591 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,(R Z6877 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R Z933 u90 90),(R Z4388 u87 87),Z7654,(R Z933 u90 90)⟩,⟨Z1605,(R Z5048 u124 124),Z1605,Z1605⟩,⟨(R Z2457 u16 16),(R Z5699 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3262,(R Z7006 u70 70),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3335,(R (R Z7057 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z992,(R (R Z4447 u26 26) u90 90),(R Z7744 u31 31),Z992⟩,⟨Z1653,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1653,Z1653⟩,⟨(R u113 Z2512 113),Z5743,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3598,(R (R Z7301 u16 16) u80 80),Z187⟩,⟨Z1103,(R (R Z4738 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1879,(R (R Z5342 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2673,(R Z6066 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3823,(R (R Z7385 u16 16) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1239,Z4859,Z1239,Z1239⟩,⟨Z2084,(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),Z2084,Z2084⟩,⟨Z2859,(R (R Z6767 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4112 u124 124),Z7529,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1456,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2250 43),(R (R Z5613 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,Z7077,(R u65 Z64 65)⟩,⟨Z1008,(R (R Z4465 u26 26) u90 90),Z7776,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5243 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z5773,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3642,(R (R Z7322 u16 16) u80 80),(R Z244 u70 70)⟩,⟨Z1125,Z4773,Z1125,Z1125⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5381,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2719 113),(R (R Z6269 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z474,Z3860,Z7406,Z474⟩,⟨Z1270,Z4900,Z1270,Z1270⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5549 u87 87) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,Z6790,Z2879,Z2879⟩⟩,⟨⟨(R Z746 u16 16),(R Z4244 u124 124),Z7595,(R Z746 u16 16)⟩,⟨Z1500,(R Z5009 u124 124),Z1500,Z1500⟩,⟨(R u45 Z2308 45),(R (R Z5637 u26 26) u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3145 109),(R Z6950 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z7117 u64 64),(R u65 Z125 65)⟩,⟨Z1031,Z4556,(R Z7815 u31 31),Z1031⟩,⟨(R u102 Z1775 102),(R Z5275 u126 126),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2578 49),(R Z5840 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3712,(R (R Z7341 u16 16) u80 80),Z328⟩,⟨Z1155,Z4812,Z1155,Z1155⟩,⟨Z2020,(R (R Z5437 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u102 Z2776 102),Z6518,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u107 Z548 107),Z3882,Z7430,(R u107 Z548 107)⟩,⟨Z1384,Z4936,Z1384,Z1384⟩,⟨(R u43 Z2212 43),(R (R Z5578 u87 87) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),Z6845,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4318 u26 26) u90 90),Z7627,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1541 u26 26),Z5036,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2332 45),Z5654,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6980 u70 70),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z167,Z3540,(R Z7162 u64 64),Z167⟩,⟨Z1063,(R Z4688 u126 126),Z1063,Z1063⟩,⟨Z1844,Z5303,Z1844,Z1844⟩,⟨Z2634,Z5865,Z2634,Z2634⟩⟩,⟨⟨Z357,Z3764,(R (R Z7365 u16 16) u80 80),Z357⟩,⟨Z1208,(R (R Z4834 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2057,(R Z5491 u124 124),Z2057,Z2057⟩,⟨Z2834,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z593,Z4032,Z7476,Z593⟩,⟨Z1411,(R Z4970 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2234 107),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6888 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z953,(R Z4408 u87 87),(R Z7660 u31 31),Z953⟩,⟨Z1614,(R Z5052 u126 126),Z1614,Z1614⟩,⟨Z2478,(R (R Z5705 u124 124) u126 126),Z2478,Z2478⟩,⟨Z3300,(R Z7022 u70 70),Z3300,Z3300⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38835 ok38835)
