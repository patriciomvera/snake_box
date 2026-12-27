import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s37172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 1153051258790969392) (lf 57349)) (node (lf 15906218155) (lf 774702706844860440) (lf 15906218155) (lf 15906218155)) (node (lf 5302214667) (lf 9371810780636921724982) (lf 5302214667) (lf 5302214667)) (node (lf 1080992018976014504) (lf 936823494652624904) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261243017) (lf 3457393) (lf 9003074085033454960744) (lf 110512261243017)) (node (lf 417829) (lf 1143997876692516888) (lf 417829) (lf 417829)) (node (lf 132505178595529) (lf 7822338327135587500096) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 1044913185855340558) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 927848736225869854) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 927828392710619166) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 1080977168320561230) (lf 14564368585) (lf 14564368585)) (node (lf 16443654356) (lf 7674611236765148987428) (lf 16443654356) (lf 16443654356))) (node (node (lf 22542605918217) (lf 109964249989192) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 92367299215400) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 122606955495466) (lf 1597603) (lf 1597603)) (node (lf 1157564758318907584) (lf 1153051258119880742) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1098982770468175932) (lf 1597579)) (node (lf 12819194023) (lf 7527109335172172431384) (lf 12819194023) (lf 12819194023)) (node (lf 15906480331) (lf 1080963974181027894) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 8707628889501600137224) (lf 1941613) (lf 1941613))) (node (node (lf 1417355) (lf 3416479) (lf 1417355) (lf 1417355)) (node (lf 7852236837) (lf 7379472335485979164702) (lf 7852236837) (lf 7852236837)) (node (lf 1728659) (lf 9371900858127027437632) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 792723697592205332) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10551960982613777367054) (lf 107213659013160) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389107771) (lf 1144001175227432990) (lf 8389107771) (lf 8389107771)) (node (lf 1827019) (lf 131949717815408) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365750) (lf 7674647265562168016932) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57727649128457) (lf 123156242038880) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 9371783753541599313964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1098994319367241776) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 1062942977796046890) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3490139) (lf 140753058463804) (lf 1105927)) (node (lf 1450033) (lf 9371810764144247308312) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 8855337977568157040698) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 1098953083654209544) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892837519) (lf 774702701744513048) (lf 13892837519) (lf 13892837519)) (node (lf 1107989974220161190) (lf 7084387480700872769566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778263) (lf 8265069196502723313736) (lf 778263) (lf 778263)) (node (lf 132507057660081) (lf 936845484885409812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 8855301938875533361192) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 116009482878996) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 8781587017975575740452) (lf 16846250171) (lf 16846250171))) (node (node (lf 1044931881915957384) (lf 7084261376612771282968) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57730333745221) (lf 8855355984270085161004) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 134154579509308) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 1153051258388316202) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 8560226106682844512324) (lf 13356032135)) (node (lf 132503030833321) (lf 927825094175735832) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510223439) (lf 1008908579434659898) (lf 6510223439) (lf 6510223439)) (node (lf 13503521126143666995278) (lf 6272631653468280750094) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10182981044251920580612) (lf 1008889885857439768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 532505) (lf 864777998195752990) (lf 532505) (lf 532505)) (node (lf 2023623) (lf 927853681746493516) (lf 2023623) (lf 2023623)) (node (lf 16846348531) (lf 140751447654420) (lf 16846348531) (lf 16846348531))) (node (node (lf 10847144904496058220550) (lf 927847087293972544) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325175) (lf 918826691282436136) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 950373881590972452) (lf 876647) (lf 876647)) (node (lf 141304358985919) (lf 9002803832771928522790) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 26941055131685) (lf 7600815246673852039192) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 94566322470956) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 1062977069569114216) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 1153025970023153712) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 1062947375842558002) (lf 77978150488493595035746308)) (node (lf 15906218149) (lf 7084369463003828371480) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 918834387863830582) (lf 13893197963) (lf 13893197963)) (node (lf 7449960523) (lf 6493992579054663139336) (lf 7449960523) (lf 7449960523))) (node (node (lf 900812294652502150) (lf 3359091) (lf 1153052362329145452) (lf 900812294652502150)) (node (lf 4094058517) (lf 7084306415907579953182) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353741) (lf 918839885421969472) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 140747018305550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893321) (lf 107212987891742) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 8855392005370522796062) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 1008922872817385556) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 1153014974101405732) (lf 2023543) (lf 2023543))) (node (node (lf 57727649128487) (lf 112163273244748) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042054213) (lf 7084369473998944649260) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 122607358148656) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 8560081977201117233194) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1062957271447273532) (lf 1409359877)) (node (lf 16040583339) (lf 8855274908481676066840) (lf 16040583339) (lf 16040583339)) (node (lf 1062963875027697860) (lf 1144014369366966326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930605) (lf 7674638242969750470664) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (node (lf 4228309031) (lf 774706005379743774) (lf 4228309031) (lf 4228309031)) (node (lf 102762089264516544363790356) (lf 9371954901322555981888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 936838887815544852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 999903581552427150) (lf 864785697394393132) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311917) (lf 8264961092519480180776) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 1004392885984198664) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 936838887815741476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 128104447402149) (lf 131954482544752) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181895) (lf 7822284272944942678060) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 116010422599730) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 8707718980185845383210) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 140753461166140) (lf 4764803079)) (node (lf 7583703085) (lf 8265042148516679974936) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 7600977394952135344186) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 8560145008904202862600) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5436219407) (lf 837753097467224088) (lf 5436219407) (lf 5436219407)) (node (lf 9076653868811560468630) (lf 7822257243650597011486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 8265096218100487585864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419117745) (lf 97860561813524) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3020234789) (lf 900827140340645946) (lf 3020234789) (lf 3020234789)) (node (lf 12953575611) (lf 7527172394363048755240) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 14160461844) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 8781713118765142343716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10994736881380184383522) (lf 7822131139562495524888) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135164195684672269221896) (lf 8265069181109560524844) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 17180647484) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 1153019372953288752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1677795333) (lf 3195245) (lf 1153051260133146692) (lf 1677795333)) (node (lf 1466419) (lf 8855392002071987912728) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9372026955618059157562) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 1153011674090078222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080563219) (lf 89620399194136) (lf 2080563219) (lf 2080563219)) (node (lf 991257) (lf 7822320294045380313118) (lf 991257) (lf 991257)) (node (lf 1777753) (lf 1008918474770874444) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 140753326931988) (lf 2007157) (lf 2007157))) (node (node (lf 11342766215) (lf 1080969474624847936) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 927833890268758056) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1062972118612672548) (lf 1990885) (lf 1990885)) (node (lf 140204578889919) (lf 1044926379994873894) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 59926403964965) (lf 756688308335345688) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 8264979114614571089974) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 1099008066416705644) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391803) (lf 1153029268558086192) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1153025970157371442) (lf 1335429)) (node (lf 11879669903) (lf 7822239225953552613400) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162629) (lf 927841587118587958) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1153011673687425032) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885902347) (lf 3408249) (lf 2885902347) (lf 2885902347)) (node (lf 7852154901) (lf 8264898036627138740254) (lf 7852154901) (lf 7852154901)) (node (lf 1080987069898670284) (lf 8855365002464456196160) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913457) (lf 8560226076996030562318) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080595979) (lf 864783498371137576) (lf 2080595979) (lf 2080595979)) (node (lf 104466155454634) (lf 1008893186003435550) (lf 104466155454634) (lf 104466155454634)) (node (lf 761883) (lf 116556555026516) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 7674638258362913259556) (lf 8523800691) (lf 8523800691))) (node (node (lf 3288670245) (lf 113262784872526) (lf 3288670245) (lf 3288670245)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 950373882396278832) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1153018273038991402) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 1044949469739221052) (lf 4630683653)) (node (lf 16040386703) (lf 7379562404179991855128) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 7822284280641524072506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630988) (lf 801715504489578504) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301723143) (lf 3441023) (lf 5301723143) (lf 5301723143)) (node (lf 34638307581975) (lf 7084369466302363254814) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761551708356) (lf 105561438748736) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303419363537) (lf 91263491948564) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1581209) (lf 1080971124496269356) (lf 1581209) (lf 1581209)) (node (lf 35738356244511) (lf 8855274917277769089064) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389402717) (lf 116007604027400) (lf 8389402717) (lf 8389402717)) (node (lf 8389615723) (lf 1098968476816998436) (lf 8389615723) (lf 8389615723))) (node (node (lf 97318121808009) (lf 13087244408) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 864785694777147436) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 122609505796156) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 8560226092389193351210) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 8560226103384309628990) (lf 9597689991)) (node (lf 11216124835161333661736) (lf 9371846792941266337816) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 918836586887086138) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 9002947931467330224136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 149538950479886) (lf 878307490654584856) (lf 149538950479886) (lf 149538950479886)) (node (lf 991287) (lf 9371783745845017919518) (lf 991287) (lf 991287)) (node (lf 2023641) (lf 1080973869785677896) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 1098976173398310932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 774711505958748292) (lf 1080966176089964602) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114341567) (lf 8855337967672552390696) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 1004393987374891044) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 1153055656032239652) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 711652312329994264) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 8855392013067104190508) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1071972722542493758) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 1044931877553012784) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899282953) (lf 3162479) (lf 9003056057440805912656) (lf 4899282953)) (node (lf 133602945163411) (lf 8855446045267516456984) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 7527172407557188288576) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 8707628892800135020558) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893319) (lf 107212585271320) (lf 10268893319) (lf 10268893319)) (node (lf 8120508441) (lf 7600977379558972555294) (lf 8120508441) (lf 8120508441)) (node (lf 5973385241) (lf 112158508515404) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867109) (lf 747687702123823140) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282290311) (lf 105564056027200) (lf 12282290311) (lf 12282290311)) (node (lf 12953575601) (lf 954855488033030184) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 1004399485067329574) (lf 1990887) (lf 1990887)) (node (lf 9445881518900173848766) (lf 140748628918310) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59927477755949) (lf 6862963498122637312024) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 9371783759039157452854) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 6051171642093026263048) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277119) (lf 9002947953457562779696) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 936853181466918972) (lf 1335431)) (node (lf 16040468647) (lf 819738703387082776) (lf 16040468647) (lf 16040468647)) (node (lf 12249124504285802504266) (lf 8855446061760190873654) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 303125) (lf 9371702681051725103134) (lf 303125) (lf 303125)) (node (lf 942163) (lf 8265096213702441074752) (lf 942163) (lf 942163)) (node (lf 62129722499121) (lf 9003056021156922195982) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 34636696838159) (lf 1008913530189774888) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575931) (lf 1080950780309930014) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 9372026976508780085344) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 9002803831672416895012) (lf 16577880247) (lf 16577880247))) (node (node (lf 7046766629) (lf 116561319755860) (lf 7046766629) (lf 7046766629)) (node (lf 125908377247941) (lf 7084387488397454164012) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 1044957720908464176) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 855777391849996330) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 140751447654460) (lf 13221568645)) (node (lf 1071953479747289230) (lf 8265006119719660945432) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967755) (lf 864793391358541882) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623227781164) (lf 936823494652952584) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13892706443) (lf 711652306357305368) (lf 13892706443) (lf 13892706443)) (node (lf 135802505322675) (lf 8855256897381701435422) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 8265060189303468556360) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 1098971775351734292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 69823350956063) (lf 7527136365566029725736) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 140752454746120) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 8707745998485074772004) (lf 17114816755) (lf 17114816755))) (node (node (lf 792726454291169416) (lf 6198817661073102192664) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 129756532932668) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 8707908131370195288106) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 8707908142365311565886) (lf 10134610055)) (node (lf 12953460905) (lf 918817894920978456) (lf 12953460905) (lf 12953460905)) (node (lf 5436465229) (lf 9371873833230728282170) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 1153049057083326472) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 115460667523219) (lf 927848735823216664) (lf 115460667523219) (lf 115460667523219)) (node (lf 3691323417) (lf 7822284265248361283614) (lf 3691323417) (lf 3691323417)) (node (lf 1728663) (lf 1144024264971583560) (lf 1728663) (lf 1728663)) (node (lf 111830139851395719213236274) (lf 127550328635412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1026915284114751620) (lf 102262634995770) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325087) (lf 7600977385056530694184) (lf 12819325087) (lf 12819325087)) (node (lf 17248821457) (lf 1004399484933111844) (lf 17248821457) (lf 17248821457)) (node (lf 14093884494345342271550) (lf 7231916401692590342182) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550758539) (lf 6862945483724127797272) (lf 12550758539) (lf 12550758539)) (node (lf 128106595147913) (lf 1008900882584829996) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 1062965524495695952) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 140749300006960) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 1153051260938453072) (lf 110511187370119)) (node (lf 1089971177395601554) (lf 1080947481506611224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858317001) (lf 900825486644019264) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 8560081961807954444302) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 864780749256523806) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399003) (lf 918821193724297246) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901705) (lf 954876378753957966) (lf 8120901705) (lf 8120901705)) (node (lf 8121131093) (lf 1153012775078117412) (lf 8121131093) (lf 8121131093))) (node (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 9371954888128416448552) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1044957720237375526) (lf 1925315) (lf 1925315)) (node (lf 141303419248833) (lf 1153035864956862502) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11879686315) (lf 7600833261072361553944) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443753096) (lf 8265006136212335362102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461608) (lf 639585917903945736) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 9003056039848619868208) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 1153052358302613552) (lf 90117)) (node (lf 11879686309) (lf 774702707113295896) (lf 11879686309) (lf 11879686309)) (node (lf 13893214411) (lf 900819989085880374) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1062924286098046984) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 3482023) (lf 1153051262549065832) (lf 756688309476966532)) (node (lf 417813) (lf 1143997876692549656) (lf 417813) (lf 417813)) (node (lf 132506252353743) (lf 8265060184905422045248) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 1062927584633257998) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677893641) (lf 954870333990141982) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 927828392979054622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1080977168588996686) (lf 14564368537) (lf 14564368537)) (node (lf 134706416615636) (lf 8560054952304818077732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57727112241189) (lf 109964250021960) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 1144006672785539112) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1062965521945559082) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564758318907584) (lf 792726996932493354) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1597587) (lf 3408207) (lf 140750239547452) (lf 1597587)) (node (lf 11476983951) (lf 7600896311467144855576) (lf 11476983951) (lf 11476983951)) (node (lf 14027432133) (lf 1080963974449463350) (lf 14027432133) (lf 14027432133)) (node (lf 68726792478797) (lf 1153014972222357512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1679499) (lf 3441021) (lf 1679499) (lf 1679499)) (node (lf 7852236821) (lf 7527046288075924013086) (lf 7852236821) (lf 7852236821)) (node (lf 1744981) (lf 8855446067257749012544) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 801730896981164052) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86441664369572064459407374) (lf 1144006675268616232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860077) (lf 7084324435803647606824) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056415) (lf 1144046255204139120) (lf 2056415) (lf 2056415)) (node (lf 8121147497) (lf 9002812838871671652388) (lf 8121147497) (lf 8121147497))) (node (node (lf 7046766601) (lf 123158389522528) (lf 7046766601) (lf 7046766601)) (node (lf 8412670172895966150788) (lf 7379562415175108132908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1099000916437008432) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 1071950177185005610) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1071986461069115452) (lf 1006706695)) (node (lf 3288703017) (lf 7527172385566955733016) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 900822188109135930) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 140746615652360) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394254614662) (lf 774702703288090648) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220161174) (lf 7379535385880762466334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974919) (lf 8855365006862502707272) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 1062946276330831892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1400995) (lf 100066497855542) (lf 1400995) (lf 1400995)) (node (lf 11732417495893935570974) (lf 864783495485456424) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1827023) (lf 122606552645652) (lf 1827023) (lf 1827023)) (node (lf 1144052310303654074) (lf 1153035864822644772) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1044931881915941000) (lf 7379409281792660979736) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 918828890037256236) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 134155384815676) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1153055656434892842) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 9002947964452679057476) (lf 7305658333200028598407)) (node (lf 132504104607917) (lf 927825094444171288) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965263) (lf 9371954898024021098554) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541573198) (lf 738668408241160206) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1237015) (lf 1008889885857701912) (lf 1237015) (lf 1237015)) (node (lf 991297) (lf 9371810767442782191646) (lf 991297) (lf 991297)) (node (lf 1630359) (lf 8265096220299510841420) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 1099005860212703252) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 9371864816135868874792) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 1004417077119418404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 1153018272770555942) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 33538393350187) (lf 7822176175558769311768) (lf 33538393350187) (lf 33538393350187)) (node (lf 119310502109321) (lf 1144008871808794668) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 1071984268823871592) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326257) (lf 7674728336952530599984) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1098976173398392882) (lf 1106053)) (node (lf 1062946280693907620) (lf 7379517368183718068248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 8265069186607118663734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 738665109706276872) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812294652502148) (lf 3391859) (lf 1153055660864077932) (lf 900812294652502148)) (node (lf 7852236851) (lf 7379454321087469649950) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353737) (lf 9371864829330008408128) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 1153025967741452302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563877001) (lf 107212987924510) (lf 14563877001) (lf 14563877001)) (node (lf 138001528610995) (lf 954849990474891294) (lf 138001528610995) (lf 138001528610995)) (node (lf 1008925627771322520) (lf 1008922873085821012) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8121147507) (lf 792723698397610020) (lf 8121147507) (lf 8121147507))) (node (node (lf 2751782921) (lf 112163273277516) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 950363986791481392) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 8707655929791062081578) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 1071964470836232252) (lf 2483101701)) (node (lf 16040419471) (lf 837753101628162072) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 8560081958509419560968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112161729888388) (lf 3359103) (lf 112161729888388) (lf 112161729888388)) (node (lf 3691307031) (lf 774706005648179230) (lf 3691307031) (lf 3691307031)) (node (lf 102762974726248130400632852) (lf 1080969471739166784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1062939679260966932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302681) (lf 864785690951942188) (lf 1302681) (lf 1302681)) (node (lf 8389107757) (lf 819747499211669544) (lf 8389107757) (lf 8389107757)) (node (lf 137453853360330) (lf 1004393985495842824) (lf 137453853360330) (lf 137453853360330)) (node (lf 2056315) (lf 1044925280483246116) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824393) (lf 131954482577520) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217785703672605851654) (lf 8265006130714777223212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 116011630624828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 1153025969620500522) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 140753863868476) (lf 2617368583)) (node (lf 4362477609) (lf 8855337958876459368472) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297806) (lf 8265060181606887161914) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 1153025967338799112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219401) (lf 837753098071392280) (lf 5436219401) (lf 5436219401)) (node (lf 532535) (lf 8855274911780210950174) (lf 532535) (lf 532535)) (node (lf 1777875) (lf 954873080219074632) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014928) (lf 855781789896425492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88255274378863047984037892) (lf 918841538850160698) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117051) (lf 7600959370658021179432) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 14965768212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 9003074047650059616292) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10994736873683535806474) (lf 8264852997332330070040) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 927836089292013612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 17181696060) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 855780690384879664) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899020805) (lf 3244397) (lf 1153055658179723332) (lf 4899020805)) (node (lf 3959873587) (lf 954846691940007960) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 102262903865402) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 747675607495917582) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080563207) (lf 107212585238552) (lf 2080563207) (lf 2080563207)) (node (lf 4362412057) (lf 900806794946347038) (lf 4362412057) (lf 4362412057)) (node (lf 6510288981) (lf 1008918475039309900) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867123) (lf 140753461166100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15503532199) (lf 1080971125838446656) (lf 15503532199) (lf 15503532199)) (node (lf 4362592317) (lf 927833890537193512) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 140751649669156) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 1062940778772791334) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 59927477723179) (lf 756688308603781144) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 8855274924974350483510) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 140753327775852) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 8560226095687728234544) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 9003074055346641010738) (lf 1597573)) (node (lf 16040468651) (lf 8264961083723387158552) (lf 16040468651) (lf 16040468651)) (node (lf 100344827939109294114947140) (lf 8265096208204882935862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 6494001586253917896712) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 499749) (lf 8855193846986918133790) (lf 499749) (lf 499749)) (node (lf 1080987069898670280) (lf 927847084408291392) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 8707800029585975410702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3959676955) (lf 878307491728326696) (lf 3959676955) (lf 3959676955)) (node (lf 137451705688242) (lf 1008893186271871006) (lf 137451705688242) (lf 137451705688242)) (node (lf 680011) (lf 1144030862041350228) (lf 680011) (lf 680011)) (node (lf 7986896951) (lf 8560081973902582349860) (lf 7986896951) (lf 7986896951))) (node (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 8855256905078282829868) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 936845485892304944) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 801734196187250730) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 1062963868517138492) (lf 4630814725)) (node (lf 16040583311) (lf 7527136356769936703512) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 8265006138411358617658) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 7674647250169005228040) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301854223) (lf 3473791) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730988573316399126) (lf 7379517371482252951582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134154915848402) (lf 1144019866925072448) (lf 134154915848402) (lf 134154915848402)) (node (lf 141303419363505) (lf 792726996127137812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1843353) (lf 94568939716652) (lf 1843353) (lf 1843353)) (node (lf 69823350956091) (lf 837761897721184296) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 122604673794056) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 140748494700580) (lf 8389615675) (lf 8389615675))) (node (node (lf 128104984289445) (lf 139648916504696) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 9371810775139363586092) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 127557509644348) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 8707800044979138199594) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 8707800055974254477374) (lf 10134560903)) (node (lf 11879686313) (lf 7600977376260437671960) (lf 11879686313) (lf 11879686313)) (node (lf 44535523156041) (lf 9371864826031473524794) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994217999302828) (lf 1153035862943596552) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1225023082331226120) (lf 900827138058944536) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362526761) (lf 7379562407478526738462) (lf 4362526761) (lf 4362526761)) (node (lf 1777815) (lf 1080973870054113352) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 140749434142740) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1026915284316102818) (lf 1080971125435793466) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325111) (lf 900812292504485928) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 950352990869733412) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 765703200144965670) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772000427) (lf 9371657641756916432920) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 954857687056285740) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 140752455188542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162411) (lf 1062946276330930224) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 1153049061915164752) (lf 40134926082057)) (node (lf 133603213598867) (lf 1008889887468552216) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223433) (lf 7600959383852160712768) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 1153014972625010702) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282175639) (lf 1144003925751349272) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 7822338308443889827870) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1144026463994839116) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 7674593222366639472676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15503646887) (lf 107215269625920) (lf 15503646887) (lf 15503646887)) (node (lf 17248559295) (lf 8855446054063609479208) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 116009617293350) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 1153025969352065062) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59927477723173) (lf 7084324427007554584600) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 7527136373262611120182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 6124958618387998687240) (lf 128108474212521) (lf 128108474212521)) (node (lf 3350935) (lf 1153035865627951152) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1044939574134423612) (lf 1597575)) (node (lf 12819243151) (lf 9371765728147973521432) (lf 12819243151) (lf 12819243151)) (node (lf 12249124504285802504260) (lf 1008906380142968886) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846250155) (lf 1153012773199069192) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 958501) (lf 6715389548831227346974) (lf 958501) (lf 958501)) (node (lf 1745107) (lf 8855392024062220468288) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 1153049057485979662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960965571011592206) (lf 1080971124227833896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222026797) (lf 9372026940224896368670) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 123153624793184) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 1153018272636338212) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727112224777) (lf 116561319788628) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 7822257251347178405932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1062965522348212272) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 882798990016872490) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1351813) (lf 3359067) (lf 1062977062656868412) (lf 1351813)) (node (lf 1071961176731369614) (lf 8855301930079440338968) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858300559) (lf 9371810782835944980538) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 1044909887320457224) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671480967) (lf 711652308504789016) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 819742001653530654) (lf 135801968418983) (lf 135801968418983)) (node (lf 729111) (lf 8855355999663247949896) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 140748897206292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 7600923341861002149928) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 122605076447246) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 1153029267752779812) (lf 17114816747) (lf 17114816747))) (node (node (lf 1044931881915957412) (lf 6346391613663047041048) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259987013) (lf 900814491527741484) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 129749620613180) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1153049059365027882) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8781695118660283990078) (lf 11208351879)) (node (lf 16174686377) (lf 918817895189413912) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412361) (lf 954865383637680186) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 9003074032256896827400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074131) (lf 954846689523687448) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120623145) (lf 8265006123018195828766) (lf 8120623145) (lf 8120623145)) (node (lf 1827015) (lf 8265069198701746569292) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 129749620326420) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 107214866939962) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 8265060171711282511912) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564909264) (lf 950357388916310052) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457101795695841518534718) (lf 7674638259462424887334) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772115115) (lf 7084306412609045069848) (lf 15772115115) (lf 15772115115)) (node (lf 119311039013061) (lf 1008900882853265452) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129453998121) (lf 1071972723750453328) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 8560145030894435418160) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 1153052360450097232) (lf 110512261111943)) (node (lf 1089973376418857106) (lf 1080947481775046680) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573325) (lf 900825486912454720) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 1153018271159943182) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282224791) (lf 878307491057238046) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 9371864810638310735902) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 8855446074954330406990) (lf 5973286937) (lf 5973286937)) (node (lf 8389566549) (lf 6494019616045590200356) (lf 8389566549) (lf 8389566549))) (node (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 1080956277599633448) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 140752454991910) (lf 1925283) (lf 1925283)) (node (lf 141304291786976) (lf 8707908129171172032550) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 130304007577771) (lf 7822194189957278826520) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 7674485120582419595272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 1153049059767681072) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 1153055656837546032) (lf 90119)) (node (lf 130304007577765) (lf 9371720692151699734552) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 8265060179407863906358) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 3506545) (lf 1153052362060709992) (lf 900803497552822404)) (node (lf 958515) (lf 6715371534432717832222) (lf 958515) (lf 958515)) (node (lf 123709085556937) (lf 8855355995265201438784) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 1071934784022216718) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5972893717) (lf 1008913529518686238) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 9371873817837565493278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 113258020143182) (lf 15101272265) (lf 15101272265)) (node (lf 134706416615636) (lf 8707628904894762926116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3288670247) (lf 1008918479804039244) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 1144006672785571880) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 140752455024682) (lf 1876069) (lf 1876069)) (node (lf 141303352131776) (lf 7231916403891613597738) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 936856480001851452) (lf 7158066364012550996100)) (node (lf 16040419495) (lf 7822257240352062128152) (lf 16040419495) (lf 16040419495)) (node (lf 15906513101) (lf 100063880609846) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930661) (lf 792708305234821128) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1417349) (lf 3473789) (lf 1417349) (lf 1417349)) (node (lf 7852040213) (lf 7822194193255813709854) (lf 7852040213) (lf 7852040213)) (node (lf 64327135043605) (lf 1008911877701107776) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 90163980304404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546511) (lf 878301994438541356) (lf 10671546511) (lf 10671546511)) (node (lf 4362575917) (lf 774711502937882664) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1144046255204171888) (lf 1728715) (lf 1728715)) (node (lf 8121131113) (lf 1153019372147982372) (lf 8121131113) (lf 8121131113))) (node (node (lf 97318121824421) (lf 123158389555296) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 140751649767472) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1098971775351881770) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1099008059235991612) (lf 1543577607)) (node (lf 4362477613) (lf 7600959361861928157208) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 900822188377571386) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 7231979435594699227144) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288457225) (lf 819738698689306648) (lf 3288457225) (lf 3288457225)) (node (lf 1107986125593821334) (lf 7527109338470707314718) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 581655) (lf 927851482454802504) (lf 581655) (lf 581655)) (node (lf 141303419314353) (lf 1098975073886666772) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1466531) (lf 107214598504502) (lf 1466531) (lf 1466531)) (node (lf 11732696719620923932726) (lf 864783495753891880) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2089183) (lf 116009885581332) (lf 2089183) (lf 2089183)) (node (lf 68727329366077) (lf 8707908128071660404772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400875) (lf 7526983234382605828120) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 918828890305691692) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 17180549180) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 801737494722134064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1153035866970128452) (lf 1122313)) (node (lf 132504104607913) (lf 9371873814539030609944) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750395977) (lf 1080966173204283450) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 7674584203072756809742) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 335897) (lf 7527172388865490616350) (lf 335897) (lf 335897)) (node (lf 2023575) (lf 954875279242330188) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 140753058463764) (lf 16846315699) (lf 16846315699))) (node (node (lf 10847144912192639614982) (lf 1008911880586788928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 8265069178910537269288) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1044957720103157796) (lf 1892581) (lf 1892581)) (node (lf 141304358953151) (lf 882796790993616934) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 59926672416811) (lf 8264898033328603856920) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 7084387493895012302902) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 1071986467847127148) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 8560172052492199690288) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 140749434224690) (lf 1138821)) (node (lf 11879669927) (lf 7527091320773662916632) (lf 11879669927) (lf 11879669927)) (node (lf 1679437) (lf 8855364996966898057270) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3506547) (lf 1153055660998295662) (lf 1138699)) (node (lf 3422855189) (lf 7527028273677414498334) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322191048) (lf 7822347334334842257472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 7674728318260832927758) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118757524684936) (lf 878301994170105896) (lf 118757524684936) (lf 118757524684936)) (node (lf 138001528610987) (lf 954849990743326750) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 1080980466855444564) (lf 761931) (lf 761931)) (node (lf 8523817079) (lf 7010555471708161441828) (lf 8523817079) (lf 8523817079))) (node (node (lf 7046766631) (lf 1008919579315667022) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 7600878308063751618604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 950367285326413872) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 8781442906086034505770) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 1098986069003108412) (lf 4630585349)) (node (lf 12819161231) (lf 837753101896597528) (lf 12819161231) (lf 12819161231)) (node (lf 61028331806735) (lf 7527136375461634375738) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792429645) (lf 8707655911099364409352) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 7986405415) (lf 9371720695450234617886) (lf 7986405415) (lf 7986405415)) (node (lf 134704738771141) (lf 1080969472007602240) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 1098968476816801812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1581215) (lf 878307491996762156) (lf 1581215) (lf 1581215)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 950356287525617672) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 1062939679261163556) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104984289447) (lf 1144046259834699888) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 8855301941074556616748) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 114354779979836) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 8707746001783609655338) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 7674728344649111994430) (lf 2617434119)) (node (lf 7583703081) (lf 900803496411463704) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 8855355991966666555450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 9002893888271801679880) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149538950201352) (lf 878304192119652376) (lf 149538950201352) (lf 149538950201352)) (node (lf 450601) (lf 837756400163045406) (lf 450601) (lf 450601)) (node (lf 1827033) (lf 8855446071655795523656) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014896) (lf 936846584397053972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 95119098552453) (lf 954870335869190202) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 7822320299542938452008) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 129756532932628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 1153051257985663012) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10994736881380117200906) (lf 8855148807692109463576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 927836089560449068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044951124778221630) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 882802288551755824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2751668233) (lf 3309933) (lf 8707908152260916215888) (lf 2751668233)) (node (lf 102816619585683) (lf 954846692208443416) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223437) (lf 1144016568390189114) (lf 6510223437) (lf 6510223437)) (node (lf 16175194347) (lf 765690006005432334) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691241495) (lf 83571205496856) (lf 3691241495) (lf 3691241495)) (node (lf 8120705065) (lf 900806795214782494) (lf 8120705065) (lf 8120705065)) (node (lf 5973385289) (lf 9371954907919625748556) (lf 5973385289) (lf 5973385289)) (node (lf 8121131123) (lf 140753863868436) (lf 8121131123) (lf 8121131123))) (node (node (lf 100616656707719) (lf 105564055994432) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592305) (lf 9371873823335123632168) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 140752454975524) (lf 1876131) (lf 1876131)) (node (lf 9445881521099733975230) (lf 1071947978161750054) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33538393350181) (lf 9371702677753190219800) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906121) (lf 837769594302578742) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 140753327874156) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211583) (lf 8707800048277673082928) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1153051258925187122) (lf 1138823)) (node (lf 12819243175) (lf 8855256894083166552088) (lf 12819243175) (lf 12819243175)) (node (lf 12249052440094493458500) (lf 954863184614424630) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846282987) (lf 747672308961034248) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171595) (lf 3449251) (lf 1171595) (lf 1171595)) (node (lf 499733) (lf 756691606870229022) (lf 499733) (lf 499733)) (node (lf 1080987069898653896) (lf 927847084676726848) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 9002947934765865107470) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 900827139132686376) (lf 1302559) (lf 1302559)) (node (lf 137451705688234) (lf 9371954882630858309662) (lf 137451705688234) (lf 137451705688234)) (node (lf 1007699) (lf 1080987063925211232) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 8707655926492527198244) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727649128485) (lf 1080980471888609364) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 819749698234925100) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1004417077924724784) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 8707664936990316838954) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122437) (lf 3359063) (lf 1071971067906097212) (lf 1122437)) (node (lf 855780697633505422) (lf 7600923333064909127704) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 8855301948771138011194) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 855758700152324104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961593097067773902854) (lf 3506559) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105015642841255) (lf 7527091324072197799966) (lf 105015642841255) (lf 105015642841255)) (node (lf 134154714497220) (lf 1144019866925105216) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507191877809) (lf 93462515236884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1843393) (lf 107213927415852) (lf 1843393) (lf 1843393)) (node (lf 35738356211743) (lf 9371783751342576058408) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 1044957718224109576) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 8707718976887310499876) (lf 8523833459) (lf 8523833459))) (node (node (lf 128104447385737) (lf 139651063988344) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 7527172396562072010796) (lf 13893165191) (lf 13893165191)) (node (lf 7986864231) (lf 127558314950716) (lf 7986864231) (lf 7986864231)) (node (lf 3473695) (lf 8781587021274110623786) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 8781587032269226901566) (lf 11208302727)) (node (lf 12953460909) (lf 8265060162915189489688) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 8855364999165921312826) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8707908112678497615880) (lf 1957999) (lf 1957999))) (node (node (lf 149538950479880) (lf 918817891967852568) (lf 149538950479880) (lf 149538950479880)) (node (lf 4362526745) (lf 7527136360068471586846) (lf 4362526745) (lf 4362526745)) (node (lf 1728711) (lf 9372026963314640552008) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 107756703416340) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8412490009117514285188) (lf 102262634922019) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911309471) (lf 900812292772921384) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272273) (lf 1004396186398179364) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902398014) (lf 1153014974235623462) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102815948431499) (lf 6346436649659320827928) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035271) (lf 954857687324721196) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500738633) (lf 950373883738456132) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195179) (lf 1071953475719888944) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869319544422404) (lf 3244399) (lf 8781713142954398154832) (lf 79791760605869319544422404)) (node (lf 837769598262853778) (lf 1008889887736987672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965257) (lf 8265042170506912530496) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 792711603769704462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 878294296917508126) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399027) (lf 8265060166213724373022) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 1144026463994871884) (lf 8120967257) (lf 8120967257)) (node (lf 8389599349) (lf 8560036937906308562980) (lf 8389599349) (lf 8389599349))) (node (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 17248559281) (lf 1008898683561574440) (lf 17248559281) (lf 17248559281)) (node (lf 1892515) (lf 122606687060006) (lf 1892515) (lf 1892515)) (node (lf 141304358904033) (lf 8560226090190170095654) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11068532865974057410602) (lf 7379472332187444281368) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8560262138234951729288) (lf 7600923349557583544374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 6272532570977943535624) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375425) (lf 8707908134668730171440) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1062953972912341052) (lf 1204363)) (node (lf 16040583345) (lf 7084387477402337886232) (lf 16040583345) (lf 16040583345)) (node (lf 14027432139) (lf 1008906380411404342) (lf 14027432139) (lf 14027432139)) (node (lf 15772246187) (lf 6494019600652427411464) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 958485) (lf 6862963501421172195358) (lf 958485) (lf 958485)) (node (lf 1728707) (lf 954868682172563520) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 1153051256509267982) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399830) (lf 107213658980392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311931) (lf 86869741076510) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007643) (lf 1144037459111116896) (lf 1007643) (lf 1007643)) (node (lf 17114783927) (lf 801730897652367396) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288670217) (lf 1144030866671910996) (lf 3288670217) (lf 3288670217)) (node (lf 7822338331541218279556) (lf 837764096744439852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1062972119417978928) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 936842186350624810) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1613957) (lf 3391835) (lf 1071984262045827132) (lf 1613957)) (node (lf 1071961176731336846) (lf 864774699392434200) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 7527172404258653405242) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 1062924286098374664) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642742935) (lf 819742001921966110) (lf 105015642742935) (lf 105015642742935)) (node (lf 680007) (lf 918844283200045128) (lf 680007) (lf 680007)) (node (lf 141303419347153) (lf 801737494051029012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 69823216705591) (lf 7822284270745919422504) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 950373880114577422) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 8560226089090658467876) (lf 17114816699) (lf 17114816699))) (node (node (lf 8560081976655523119240) (lf 6715326495137909162008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 7600977387255553949740) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 129757338239036) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 8781713122063677227050) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 8781713133058793504830) (lf 13355835527)) (node (lf 16174817457) (lf 9371864807339775852568) (lf 16174817457) (lf 16174817457)) (node (lf 5436465225) (lf 8855446063959214129210) (lf 5436465225) (lf 5436465225)) (node (lf 110621361578709332567834702) (lf 1153051256106614792) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704425491) (lf 954846689523949592) (lf 5704425491) (lf 5704425491)) (node (lf 8120623129) (lf 8855301933377975222302) (lf 8120623129) (lf 8120623129)) (node (lf 2023647) (lf 8855365009061525962828) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 134148203708436) (lf 16846332147) (lf 16846332147))) (node (node (lf 10846928731713944436742) (lf 900827140743299136) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200551866527) (lf 8855355982071061905448) (lf 140200551866527) (lf 140200551866527)) (node (lf 843877) (lf 116009483075620) (lf 843877) (lf 843877)) (node (lf 141304358985975) (lf 8560081975002093977638) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8633913990596238000266) (lf 7379454317788934766616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 1080958476622889004) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 140751650029648) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391789) (lf 8707718983484380266544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 1153055658985029712) (lf 92919001325701)) (node (lf 8929061901273685835922) (lf 9372026936926361485336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595533) (lf 9371846814931498893376) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943823) (lf 882783596854083598) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159239) (lf 900827138461597726) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 7822347315643144585246) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 1008919574282502222) (lf 8120901657) (lf 8120901657)) (node (lf 134706416615636) (lf 765702100633337892) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26940786663461) (lf 1080973874818842696) (lf 26940786663461) (lf 26940786663461)) (node (lf 614467) (lf 1080956277868068904) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1004399485335765034) (lf 1990851) (lf 1990851)) (node (lf 141304291786944) (lf 1153049059096592422) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 11611234469) (lf 8264916047727113371672) (lf 11611234469) (lf 11611234469)) (node (lf 5302231115) (lf 864791192066850870) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 8559928836122088685576) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 8781713125362212110384) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 855781789896507442) (lf 155659)) (node (lf 15906250925) (lf 6863008534118911098904) (lf 15906250925) (lf 15906250925)) (node (lf 15772278987) (lf 918834387595395126) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 6272631650169745866760) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812293645844612) (lf 3539313) (lf 1153055660595642472) (lf 900812293645844612)) (node (lf 4094058533) (lf 6862945487022662680606) (lf 4094058533) (lf 4094058533)) (node (lf 132505178579145) (lf 918839885153534016) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1098956382189092878) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178115550791936065562) (lf 8265096195010743402526) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272217) (lf 1144027563506466894) (lf 15101272217) (lf 15101272217)) (node (lf 16443539668) (lf 8781415881189735350308) (lf 16443539668) (lf 16443539668))) (node (node (lf 26940786663433) (lf 1080976073842098252) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 6863008545114027376684) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 116010288382000) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7674638261661448142890) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1044942872669356092) (lf 1089541)) (node (lf 12819193999) (lf 8264979098121896673304) (lf 12819193999) (lf 12819193999)) (node (lf 15906480325) (lf 1144014369366933558) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930637) (lf 7231916385199915925512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1679493) (lf 3506557) (lf 1679493) (lf 1679493)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1008911877969543232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 855774093314916372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12819095695) (lf 864785690750451747) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 7084369471799921393704) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 139646433460344) (lf 2056403) (lf 2056403)) (node (lf 8121032793) (lf 855774093315112996) (lf 8121032793) (lf 8121032793))) (node (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 7600923344060025405484) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 140752455073840) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 140748897353770) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 140753326932028) (lf 2617319431)) (node (lf 62126769446957) (lf 7822320290746845429784) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 9371846811632964010042) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 7674701293364533772296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435940873) (lf 819738699561877528) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220062870) (lf 7600896314765679738910) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974871) (lf 9371873840927309676616) (lf 974871) (lf 974871)) (node (lf 132506789224625) (lf 140749299908628) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 9371810772940340330536) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826975) (lf 116010422517780) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 1153049058962374692) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10994520700901422022666) (lf 7600770210677578252312) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877828) (lf 7822347323339725979692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 17181597756) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 8707664940288851722288) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899020807) (lf 3178861) (lf 1153049061109858372) (lf 4899020807)) (node (lf 1080969475564863656) (lf 8265096191712208519192) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843418185) (lf 1080966173472718906) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584176538450182222) (lf 8707601871202370748430) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 3691192343) (lf 3691192343)) (node (lf 991273) (lf 7600959365160463040542) (lf 991273) (lf 991273)) (node (lf 9076798002143725928598) (lf 8855446073854818779212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 1099008059235991572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282306727) (lf 1008913531800387648) (lf 12282306727) (lf 12282306727)) (node (lf 9371810785588751548574) (lf 8855364989270316662824) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925349) (lf 1062965521542905892) (lf 1925349) (lf 1925349)) (node (lf 140204578889967) (lf 936839987327369254) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 33538124898341) (lf 8855193843688383250456) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668971721) (lf 7527109351664846848054) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205353373736) (lf 1099008065611399276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 8707746005082144538672) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 8707718984583891894322) (lf 1204357)) (node (lf 12819243179) (lf 7600878297068635340824) (lf 12819243179) (lf 12819243179)) (node (lf 59928551710789) (lf 927841586850152502) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 8707601867903835865096) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 7852154917) (lf 7600815249972386922526) (lf 7852154917) (lf 7852154917)) (node (lf 1080978823360118984) (lf 8265069192104676802624) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 9002893891570336563214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080595987) (lf 837761900606865448) (lf 2080595987) (lf 2080595987)) (node (lf 138001260109995) (lf 8855446048566051340318) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 1080980467123880020) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 7231916400593078714404) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727112241161) (lf 113260637388878) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 7822239236948668891180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 936845485086998576) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 9002803834970951778346) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 140750642249788) (lf 2483200005)) (node (lf 16040583335) (lf 9371783742546483036184) (lf 16040583335) (lf 16040583335)) (node (lf 61028197556295) (lf 7600923351756606799930) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 1153018270757289992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301723147) (lf 3408255) (lf 5301723147) (lf 5301723147)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 9372026958916594040896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074417) (lf 140748494503956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1843359) (lf 918841537910636588) (lf 1843359) (lf 1843359)) (node (lf 35738356244535) (lf 8264979106917989695528) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 1004399483054063624) (lf 6510321741) (lf 6510321741)) (node (lf 8389615731) (lf 1071946878650122276) (lf 8389615731) (lf 8389615731))) (node (node (lf 128104447402121) (lf 10939760760) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 864785694508711980) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 116012436029500) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1153029268155433002) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8560172060188781084734) (lf 4765048839)) (node (lf 7583834161) (lf 900803496679899160) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 918836586618650682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 1153029265873731592) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1225023082331226120) (lf 864780748853870616) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 450585) (lf 837756400431480862) (lf 450585) (lf 450585)) (node (lf 1777863) (lf 1008916275747618888) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 1062947375842476052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 125905692598437) (lf 1008913531397734458) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117047) (lf 8265042157312772997160) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 17181696020) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088509751603462204) (lf 1153052357497307172) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12550774955) (lf 711652312061558808) (lf 12550774955) (lf 12550774955)) (node (lf 114912455614661) (lf 8265096202707324796972) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1062965523287736382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 936845484885508144) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899151881) (lf 3342701) (lf 8781695128555888640080) (lf 4899151881)) (node (lf 133603213631667) (lf 9371900836136794882072) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965261) (lf 1144016568390221882) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 7674611224670521081870) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 83571205759000) (lf 10268893331) (lf 10268893331)) (node (lf 8120705049) (lf 9371846796239801221150) (lf 8120705049) (lf 8120705049)) (node (lf 8120901717) (lf 9372026965513663807564) (lf 8120901717) (lf 8120901717)) (node (lf 7852679253) (lf 6494001601647080685604) (lf 7852679253) (lf 7852679253))) (node (node (lf 127005875314855) (lf 107215269593152) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702576) (lf 8855392010868080934952) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 950356289538883622) (lf 1925351) (lf 1925351)) (node (lf 9445881521099197104318) (lf 1098969576328626214) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 59926672416805) (lf 6715389545532692463640) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 837769594571014198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 140753864745076) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244351) (lf 8781587024572645507120) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1153055656971763762) (lf 1204359)) (node (lf 11879637135) (lf 819738703118647320) (lf 11879637135) (lf 11879637135)) (node (lf 12249124497688531386436) (lf 954863184882860086) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 958525) (lf 756691607138664478) (lf 958525) (lf 958525)) (node (lf 696403) (lf 9371873836529263165504) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 1153035863346249742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 34636696870935) (lf 918841537642201128) (lf 34636696870935) (lf 34636696870935)) (node (lf 137451504287914) (lf 1080950780041494558) (lf 137451504287914) (lf 137451504287914)) (node (lf 679963) (lf 1080987064193646688) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 8781442902787499622436) (lf 17114783987) (lf 17114783987))) (node (node (lf 2751766537) (lf 116559172272212) (lf 2751766537) (lf 2751766537)) (node (lf 117111478853765) (lf 819749698503360556) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1044951123838697520) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1153019372550635562) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 1098992666072973372) (lf 11074084997)) (node (lf 1071961176731369638) (lf 7822284261949826400280) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 864793391090106426) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 882780298319200264) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671480971) (lf 3539327) (lf 10671480971) (lf 10671480971)) (node (lf 105015642841239) (lf 8264961087021922041886) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 7600977402648716738632) (lf 729159) (lf 729159)) (node (lf 141303419347177) (lf 1062942977795899412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 123158188507288) (lf 1144021519279570988) (lf 123158188507288) (lf 123158188507288)) (node (lf 69823350956087) (lf 7379562412976084877352) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369933) (lf 1062965519663857672) (lf 8389369933) (lf 8389369933)) (node (lf 8523833403) (lf 1153025969217847332) (lf 8523833403) (lf 8523833403))) (node (node (lf 128104984289417) (lf 139651063988348) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 7600959372857044434988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 129749620514876) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 1153035865225297962) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 1153035866567475262) (lf 13355786375)) (node (lf 16174686381) (lf 8855355973274968883224) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 927843785873408058) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 9003056017858387312648) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 918817891968114712) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 7600923336363444011038) (lf 8120705079) (lf 8120705079)) (node (lf 2023635) (lf 109959485259848) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 114354578489364) (lf 1990771) (lf 1990771))) (node (node (lf 1026913085091496068) (lf 102265521111098) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200551866551) (lf 9371846801737359360040) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248821465) (lf 950356289404665892) (lf 17248821465) (lf 17248821465)) (node (lf 14093884496544365527102) (lf 792724797909237798) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 129205167038635) (lf 6715371531134182948888) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 1062965523690389572) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 1098975073886765104) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 9003074071839315427408) (lf 92919001325703)) (node (lf 1089973376620322978) (lf 9371954879332323426328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7584096337) (lf 8855337980866691924032) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 7674638246268285353998) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 878296495940796446) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 918821193455861790) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 8855392031758801862734) (lf 6510288921) (lf 6510288921)) (node (lf 8121131109) (lf 8707610890496253411364) (lf 8121131109) (lf 8121131109))) (node (node (lf 127005875298439) (lf 918844288233209928) (lf 127005875298439) (lf 127005875298439)) (node (lf 140750441922736) (lf 1008898683830009896) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 950373881725190182) (lf 1990891) (lf 1990891)) (node (lf 141304358904001) (lf 8707800042780114944038) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 97318390292645) (lf 7527046284777389129752) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 6493893499862860808200) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408193) (lf 8781695110963702595632) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 1071961172301299772) (lf 1335435)) (node (lf 16040468623) (lf 7379535382582227583000) (lf 16040468623) (lf 16040468623)) (node (lf 13758980293) (lf 9371954895824997842998) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 765686707470549000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 4093943829) (lf 7084324430306089467934) (lf 4093943829) (lf 4093943829)) (node (lf 1990867) (lf 954868682440998976) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 1153055654555844622) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10551960982613777399822) (lf 92369916493864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094124077) (lf 1144001175227400222) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 1144037459111149664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 7010564478907416199204) (lf 16577781943) (lf 16577781943))) (node (node (lf 7046832169) (lf 1080987068958376032) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 837764097012875308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1071972721602969648) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 1044928579018129450) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 1099005860212703292) (lf 13221798021)) (node (lf 1071961176328683662) (lf 864774699660869656) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967695) (lf 8265042167208377647162) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 1071931485487333384) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892706439) (lf 878294296514854936) (lf 13892706439) (lf 13892706439)) (node (lf 855784546461073558) (lf 9371765731446508404766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 679959) (lf 9371864833728054919240) (lf 679959) (lf 679959)) (node (lf 141303419347121) (lf 96761050169364) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1351843) (lf 1008906378532012067) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 8265006128515753967656) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 1004417075643023374) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 8707800041680603316260) (lf 16846315707) (lf 16846315707))) (node (node (lf 1044928033423917192) (lf 6862900447727854010392) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 8265060173910305767468) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 130856044576828) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 9003074050948594499626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 1153051259730493502) (lf 11208417415)) (node (lf 106114751766697) (lf 8855364980474223640600) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192783) (lf 1008908579166224442) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 1153055654153191432) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5704458261) (lf 954870333587488792) (lf 5704458261) (lf 5704458261)) (node (lf 532521) (lf 864777997927317534) (lf 532521) (lf 532521)) (node (lf 1826967) (lf 927853681478058060) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 17180360724) (lf 16443662515) (lf 16443662515))) (node (node (lf 10847144912192706764834) (lf 918841539252813888) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819292319) (lf 918826691014000680) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 122606552842276) (lf 876645) (lf 876645)) (node (lf 141304358985967) (lf 8707655927592038826022) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1417261) (lf 7527028270378879615000) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1080958476891324460) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 140752455336016) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178801) (lf 8781505959779352690736) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 8781713156148537688168) (lf 110512261111941)) (node (lf 499763) (lf 83571206193176) (lf 499763) (lf 499763)) (node (lf 123709085573321) (lf 7600977398250670227520) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 936826793187835918) (lf 17114718439) (lf 17114718439))) (node (node (lf 6715326495144419672198) (lf 918841536971112478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115739) (lf 8855364983772758523934) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 1008919574550937678) (lf 15101272277) (lf 15101272277)) (node (lf 16443654372) (lf 7010528450110397169700) (lf 16443654372) (lf 16443654372))) (node (node (lf 2751782949) (lf 109962102505544) (lf 2751782949) (lf 2751782949)) (node (lf 1614019) (lf 9372026945722454507560) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 116009885728810) (lf 1990819) (lf 1990819)) (node (lf 141304291655872) (lf 9003074048749571244070) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 130303739125925) (lf 8855211858086892765208) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 864791192335286326) (lf 7181295691) (lf 7181295691)) (node (lf 1080992019110232232) (lf 74770817384456) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178821) (lf 9003074054247129382960) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p37172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a243a351eb8bce22428c1c53909ea14c48c1510d893644323f4c8a10fd147a601a80aa8fcb22b43f2467b8cf6479a41ac8ad106a13228f3c7170e36160a8f2c51d2351478e2a0848b0a0a156a3fdc7fd0ff5478645988279106209a426c53f068221328efc755235e153a8eec5d70c4e40ea8edc0df020d469e1fc91a68a9713cc238854aa3b3127c29551a786a60c4c18a826f234d475e2e185faa3ab424c01251d389860f2a8dec72d235142b6244855a909b1cb4856909a8ff313cc239854c8f5f1fd43fc88ad109e1ebc42691bd0239468e8d180e510a204743dcc7fd0f7147461508f24a39f21243d6c8950f594736313908aa30f22b48c350ada15a46a28e5c8a1113e1d328bed17d1155472633a8446a37346e43d751b18e761ce42c147b78f6e46c41b744b3893612ca257c391095d471e2cb864aa38b126c25751c3909e21328e0c0e52329022e1d884e681130224005808aa28716f42cb9142a37f195435051bd8976153a33fc67b0cfe160a8ddc733063a1d2a337c6690cde160a8c8c327232146d629e91b4a37322b442251878a7a461a8dbc3210e9546d62a78845115a461e3d788ab230d46ce42691b1909e1fe28c4c32722f520b68c4882ca35f21148d6c8ad115546ae14a8106a35314f438a83410ea9469e0ed8582a34b05cc16451a389ee153a8d0c3390a7e14c48bd918b113e12e445088470a9d467e08987330a7e03b4135833b06061fa445087b10239467638a83372315466e1d683f6a333432c3a551979142227a8c6c4f1092e14b48c651958a7e0cc4089811ca31b037c8c651939066213c453874a901b20b4450880ca3231d2c865909e905f2254417518f892e13ac8c6c4ab219a427a8c5c53d0e5a45ec3aa889f2313228445747ab905a22843d55187823a131c3aa518586b61db28c1c74b0a9e432e865889ea303213c3db517f80ca034a44bc84d109e225a8bec8ad0fe945ee396874a829700cc0a551798a0212c28bbc391096145d62e685cb09cd45ce39e91718e3a1db28b7d15d0dbe008c2c1406182821734030516d8b2e17e28b5c613012e08040ee415f855216dc0af51698c1e455a8b3c5770c95459635d85970b8606b42fc51638c164582408c4cf09a220428b0c08f0395457e15d84e682bf04e40bf815ea2bb051436f8278a2b705143728278900b210c40251598f8e1eea8abc4210a5545561d783f6a2a7167c37f5151883e14aa8a7c6070c6d45360fc81dca2970ec4012514986f212941c650918c1642428a3c5992245451628084e6a2871a942fd406180c205e2430c88f10c14506306864aa27f1f5c3c590fa8f0f1e1c004513d8b46192a89dc6910bbd44e6447886a87470dfc21383a2a26f0de42c984a5071d055e09f8156a26b158c433889910a5055e2ce8156a26304fc0ab50ff80ba139a719c37f0745054e09f815290df04fc87f4275827e09d23c8c79110dd1f1e44c87c69c0338cc7004e51827e00fc2d481569c0344847288e3905463802890c13f0b4e00ec0ab4e33a24244c471947cb90ce18d23c5c78b0f9544ce89786070fb6216e2b1879110b544c613f8e38a2434484700512f8c0e0722896c6492257183c308852aa2530944893c7c711321f7a0bbc583004a05dc2c180250e3e449607e82c6a24344840a7829d1ca2448e36f86fea2430a7488e8e50a23f1f243eac89b0fa944762d3911b827e446a0acc13f02b1446e01d8158a233096c12e8b22a22f0dfc01f85a9073d44561bf803f0b520e82889c13b02bd444609f859d02a51f4e44c87d2a21f134c163510d8a0212ca885c88f1005442636f827a82a304fc0a85107827e00fc2d48154a20b21ac3dfc88f0f7d440e30e809f03b9440670082951c7143fe2d386df04f6003c0ac48578f16215c2b150fd8c6a194e3e9889910cd09d613a8277001e15a40ac464f8c9e159c32950fb827a012c0b050f98166324a87bc8ad0f5d43ce58b80b31a01330e36f8702996f43cc65b8cbb08b2330a65bc46f08c632da87ac2ed05ae0bbc4eb50f388ea11a422e8cdca11b423484350f1808e16cc0b0508da1161a2484650ef98f20b8452650ed838206e42ce85f6a1d7027c29550e98dbe439e2cc86fc902315042ab85550ed614a42234601910620422ffc6010aca17fa872c541093613fc27350e3831205f470650e18a8211ec2018448a1bf150c86050dd87c20f4427350dba1a61a12370c4e70a561b842c1873b0e41436618b83f98e821cfc2c143f387f2133c1f950d7827e16a40ac50d58eca1e0a869c6170c2a14aa868c4070a56185422750cf8a120432866c8470bcf228441645e58bce15742f250cb9142211a20ac3fd08294326204844ea18f1514273875d0a55130626384c10ea943162a183ad080611e422450c38a8211fc860c3ad089942fe1d6854108fe112285ec73d0edd42ee2a084850ab542e62018428a16f151438e873d0ee608ac18a50b58e7a1b9413d50b39c26063471550b18a7e044c39b811f215f1d54856c7b7109e22d2855c5af0c161982854c0f50251429e0a785f3037542962cc85f6a14702041fa50a18d1e1a2c81d509f8a7213ac296854ea13b427417082cf17f9427651e82cb142d426e076811ca13314bc2368414a12f14e423b84f70aa54256297853908da13dc2a55093813214aa848c13d05ee0722847c1390295) (ReplayFast.packedGroup 6 0x13dc94552b385423d32958c6590ea54abe05680cca55b14643a952ab83b20c52954d0930155479687b91ad2137479484d520d815a02cc90652a789fe156a952c5832547101c3358446a54318142c385e1253f18d442c885ea53b209c21a529b8e5a4a663868752a52b02b494a5297861e14aa4f9cbaf05d227ca94ac0b3174e100c341844a879b0f34406c80d094d49e63d98825113d476e27891daa3530d0493c91a8a52700d4055801501094a4639b928f8e1a1d52946d0d30886102a945c0df21ad4a261c39272a4af0e941d69256a50f1c348ef5285874e10ca941c83b10bd495e92b8ba6a50300e41ce527f8bae474a93ec59f0c9549ee202852a914303f44505279916a460409052778cf2112a93ac72d0e8d49ce29686f3213e433686684a6a4e3211487b811aa4df46bc2a7526d8bce211c2a7526b903620c286bc52d21ad49a60568434a4cf12a42f388470a9949962b886fe81eb03d40125263865a4986386925f8e5a1d5292ec6270d3d496e27b8552a4b316941cf47078806111a380c7070ad21c0292bc3fd0865495628d8432a1af153442385e721ad48f629686f3242f153486684aaa39303d406c478d8f1a20f28c8c59b073d463e3d58106a2df059c11e512582ce0b1a0b6c16d224945368a68728a2c3059c0e0514d89860f1a899c11b225f43dc878c8450aa5438e1fe8430a1af1be425550d182ce0afa85bc3ad07dd42c601c84b0915b015c27348a181ee009244fc53b2479226e09e91328f5f14c48c845398a721eba44cc113113d22560899216912714b48c7488f828a45ba446c54321a1222e01d90d691130d4c85b4883867e42c243cc48123911fe629c87f8829716540a5487782864532438c13b22c121a60c390e290cb063c878484f827a44ba08fc53f023d057609d815c8aa714e42a94161827605820b2c13b02c9072e09e81ca838f04f40e341c9827a07220e6c13d03990e2e1bc838a871b0de41c6438f86f20e3a219c53b086512ae24b84aa894f125c25345518a7215423aac53d0ea9048e29f8122823714fc08d41218a7e04823abc53d0ead1d4e29e87528eb714f43ad44378a7610da218c53b086110d629d84349073213c41c47a3909e1e8a409c84f10251e2644787889077226c41d4801913620023dec89b0f79216644d88689037220c40d47a191061e82264c8950991210644a8892907f228441f48099142202240bc8a1102d1f7645087dc906f22b442047f3915a20da3f3c8ad0fcd0eae3f983aa90ab1fcc43c48438fe62192403c7f3100d1e6e421879a8f2f210c3cb47f190ee1fc23d3c8770f4d158e44c85628f0f22643c34853913221c236cc88d0db1210644486d8907f222c36c456390a6158a41ec8590ac520ee42a85628a3f20fc28f48399082147a41bc83b0a3d202641e851e899320e4264478f906e13221d5c809075500263c780088f131e2400452538e1a2c9639b81131649058e09d81628a9714e42a552518b321bfa927c0ed023b14fc08e524d89ee153629c854ca497007413d44af8a0212ba3acc53d0eb1430624090c0a2f3126c8bc5137806244da8b1c13d22c549262d38cc2a213051488450bd8a8a42f2864c543219142d60a290b487370dfc1cd43a186fe0e82373c49f0dcd036625080d882ab04fc0aa4179828205e22adc5410ab512d624d84b48963126c258440b8706102a1cec37f07390e7e1bf839e8893150c22443b787020eda0eec14303b9112e2a1844a888f150c223444d8a861132227c543089d1dce2a287728ed715143b5476f8a8a1dba13dc14504f509f60a2827c84f3051413c4277828a09da3b6c5450ed91dc62a28770a48f0d54901516b828645aa881c143220542ee28290baa153151c854524581f60d7c094c5470251490e1d784e6a4830e1c1e4523f88d6189c83c523d8236146c219523b87fa104a91cc1730b9d48de01a8082a46b166437e85710bf144e62a183ad09cd200e89c8802a467229c40ec84f103948c63fe88a6a15b1504856522f8b3a17ea8c2c5450e7a4612916c627208d153e29c854e913f039444f522b88f610a2914c8910e51489e29f80e50239489622d9212a44711c435052218fea0dba407c895101d487e32a8236a18319e4860521d88a62efa455c8ad0a7a22ac3aa521b8e6e14f419e87150ea946d68da84bb09722c8a90cc4a109cd485e27a8737067e46d28b8c54706c645c2860c54701824302254c497095148562ed8e2aa4270e9c1e5521181662e9a907c065049a034a906d0c5174d1e3600488430f19468e29f91a2a13714fc1a0909aa3df15148f751c9875a4722419c4751fd51ff642788328f4b1ff43d24821915a2082905c5bd0d0912be24d84aea2ef126c8bb52098bba13e403883a708ba0f2a440c883110142ce7ae81a32165481e24090de913f1ccc3868b2485830b0444f5205a32e1fda857c357216e480a592c33f164714f485749d5964604c44ea82e91649480e2a380fb0251480627184e1058545ce38e854522e547fe201852aa2e70d5c8b951f98e5a47e28fec31d23f71ccc8fcc6f5230545ce8b9873d0ee647de33b878496472c941718b22a3bf14e4298872d23bd0b064508890857f0afc27282c0a3eb211c450889f23e71ccc37a91b6a3a7474c39450afa15e04728f8c4970de612aa8f7c35722e545f68be836ea3db)) (q (ReplayFast.packedGroup 6 0x2e4e132837697231ddc5c6c6770ee11c2e096870b13f627f44ff89bb13de1ddc84f884521ee483c99c89f08e171c2c5c5d31305ba4c42385cb91171a4c0c3858b8b172e0b745f04b8ba59211cc5dd82dd17152e369818b8d17232e4416e8bd8971f210c0044b8d971a2f545c78bd10a624cec5cd93290a9d2e362a28b9326762e345cf8b97241e43dc42292cf08da11845e28bcd080621e25c6c77725921144230933d13aa09942fa86d30cea2f2c16e8b8ca67b0bc416c8b94a5934b24967533b8eee4ce61a593378cee42f25c9cb9305ba2f7299ac25d26670d241bb52cf8a5a1532553c675088d27de8dc909e8b6b01f409a89f700fa4c0c4fe8bcf17b616d45dc806f025a4b3c55353318df646da997c3510d061dc2995c4e5025127de2da930300fa04b499582e913ea27ec50189bb08e24a242eb852d213e1bcc91e89f7108a211c42490f7104246b48cb8841262a1ca450284c70e6227e4201932f23e627c2997c5450e7a14ac38082951b814cae981932b14014cb60b3816d057e09b4012532b97c22f4c9649096a6530cec993c113108a43dc92753258dea4c52991c113067e1cdc8da532184b24c760b381baa63717b42f98582a2df05a40dc45b58b6a27ec461c2e917a51c2e5c782dd17a516d62da8a0317b611dc9458be08b6b01f4981853522de27f484f86fb108a211c42491ad232e21048db89f1263616d48f78a05262a28022dac9fd260604b44dd868706ea1dec29a86fb213e211c8cb91b713e24c6c1a385e70956129c018884b11022124420884521ee11dc46188c107721c7439e8a010ee60c542da89d50e164c7408d80e3263f0894163531d8a3a0a543a5531b93de0b4450051b78e6646da8b7d301107b0ba45ec470b815a02cc8b789f88c4b1a0c11e45b5849a176435087290d4618142da870b0c4e189441e880507154c662f9839307dd4c5e39e8312a62b1cb438687470e521a243a952e781664b9c21a5313825a2aa2988c12d15354c3e0ed8314a61b02cc066530b8166046a984c25906ed4c1e1a791b10ed94b6608992d8a2d310148b48428a60b0d341bb5303a60627ec27b8bcea60713c427589fca6034b2484f52ff900e1f1297ecfe9094a3b1a97dc5a1073d2e8e3b5876d0caa0cb45d18436a5db1ee425f811aa4d71cb49719257913a1d1a8f5c0b325092ec6253926b08352ebe055800b01852eae299841524d6129a5d3c4a723d61ca25d2c7330fe52e8e41487b9023d27ce38a88b1899222c203ec07d026627ca5c4d257023524b637a904a92531b7437f43898e7a1dca03ecbb1175e2eac29892fb174613cc2a78849101e4bb44f98473171227cc1c48503096612c42d2838517562e8c2798ba5093624a4496810d00ca01f41e4839f074a0e9c5d3854308fa100c27384470a561b6c33a90d30b8a0fe43a152fba5da2ebc4f980810712140c0868b8981e60b445c452f989c20fda963c3ad088d2eb628c8418974b2eac5d68bb10a6227cc1c48503096212cc1c286e9175e13d49638ba522ee2e8c238854b0bae2124965c841101e4532963c53108d615344238817232e4a5631392cb082549b645391c30aa1483601e839ca17300f42d283a0975302cc08f4b99874e438a54fd26d095524ae0948927816e02ec01247cb88fa100c93b4731874e4ae2397c47d21710e264f9812b17562ea4275920d1746427c963847317622ebc379927307124a245d2923d108e465c343852d1256249c54f8b990ba60a548c1874f0e5e1cc42b187ca97670d5c3b94b99909221044239197108a43dc3948709098e1c343878bb3171247cc14a8b99230647bc1ab873d0a3a1dcc08d86b12529474e03885dd23a54bde0b48062a5eb46e42a652f3886e031435046e784de1b9a978c4cf09c60432977c71524bd46fe08d80ad018a46fc22752c797522eac275920d17462eb4238852d0a9a21245d88841108e465c5d787850bae1bcc394870d0e1e2ecc5c491ef258d48462d48e32a41b2eac90689f324220204976cbaf05ce2752970c8271095495e2628432a4232ea45d889f30a1214b4275812b153e4b845d2846d0a9a2114424882110822ebc3799273070a48441f883f5090217445d3872901660ff42618432a4230eb49089256a5c327cc243850909d62ebc939838525da0fc2907c33b0226493a906cbab17522eb423b8baf09d614b42a688510f4a21244208845104243dc4f9812b17621e143799273070a48345d2864f0c4e1c04845520d953e27cc906920f153e48344f9850925c211e45d392ed07ea174439484c70986227a976c4e3219d4b869708e96a5d71964974c437086a1314973c51b02354b961d68490a41f020490789d4a5c746b4410872d0cb21d4c2618436a5c30fc405183b1075a030a326c60d0c994b7e02a81baa5bb138422752bf874a4afa96dc0b311054b6619f9226a5af00f41cf5231a4621d1a94ed29d11654b562018679088d478621891e10ea54b4e04a80aaa5a30e9c05992d124f145be341916ea5a3203c1e552cf81ca463e06f918f25854b3620c92cb8a321d1a964c8470bce4b0e29a80df258505be0b7871f0b9d4b1e8f98b98a58b00e404252c38df612aa960c71d06c61dca95fc06507e94af60288084a5631cb438692b0a577039495cc0b3113d4ade2518387250241a295ac8270f69022e02c808aa517) (q (ReplayFast.packedGroup 6 0x35ee339866d0b0535e60b382c49acb36140f38dca9aa3150c2a093e09a73150c2a08ddf27c237b269acded1b9607cc6b64d2b828a050c18b486582762192694cd290d8a35ec6b681811a7134a66958d511aca063c6944d2b9af234ac0c18d349af306040cd8d78a91b0154041548b9b2a07b46d8548983c2357aa43cdbd1b1207bc6af5485844e0c5aa41c60b039152060899226a8ff15142a0877ea8fb16740da947b806e0552a2fc1af28bd51e61998ac4a8ef06dc3638266a8eb15142a086c90f0151ce35d8266a8d7148c9a7544983a60744a35944902f151c62e48178a8df0fac043546da87608eaa35c57302ea0092a34c05500a208e2a33cad9070e2b4aa32d44315c5518e19f8be4a8c31f5c2db804b0f160592a2fc5c328bb01540bc545b8c0e072a329c65322c535c6a2d8d711a5e06046ac545ba8b605f40c38d28a8b734ac0c98d50a8b3181431a5457885a42aaa2ac69104a1514e0b581baa8a314c4991544f86720cdc1998aaea89b15142a08780a69b148c2a28547269a0d9aa24c01b0b0550be2a28547285e15142a394491512512e19f8b46a89315142a3833106662a62a23c341067a2b02a22c0472855510e19d8c3aa8830aa4889543f811e072aa1ec04702c550ee2a1854728730254a0d54378c16072aa1ac691286716bc2f05431809650aa41fc04b02b91e3e41f878ea85f2cb45438b3586722cd2a16c04b02c150ae2db81608c7f18fc2c15429812a030aa13c04b0b660582a12c4610199508e230847716cd4b3e27592cea8430584a0fc5e1283b210c3e8541b80a2030aa0cc29505323cc2a0bd4171b3206646ac54178322067c6b254158056423aa09d1050c6950461ef91168abb15742b08634a25f02cc230912f023d503e1d3845b0865503606092469e4313d42798cd09d9b503476682991e41503614082831d51502e30686488ce319c41d98446a813100c23e8641073210a2a03c3a50caa113aa02c3e50b3600e41d0540388b24c325d8c4ed17615006279845b0a994ffe27993b8a7fb13cc2a953fb89f2175c96553f9916622d441391c3086212dc2a653f78072166c1f2839ea7eb0b9c16882e913ad4fce9f693f194e64fbe1678c1aa7db0b449f5c2e914254fa69f48ef5031638329f4c17f032e385a9ecc8811095384e7098195031206847024e13a7b2066c0c18e12a7b34f6470453e7a7ce3e7c79581e11fa14f9e9f381e303da3c0a9f3cf1303ce3e229f2c18303123c2a9f1c9a30bae25ea9f0c42509213c3678693e11e6a07c479353e183da07bc80e4f0d9e1a3f740f98fca9f570bec7d5521789d6485a9efc0d527bb1e9442851b989d646e29edc47b0ab53b1e7e482831d8d4f660c78eeea7af06c40a853d58b46054a9e9ca2b27a31bd451653cf88da11dc52b53cd886a4f2e286854ca79314bc2a653c78dd212ba9e2c48d27871b5421f86cca5074a0c2f053c1828204fc0de53bf807e12c29dec32d0caa42f29a9c0ed0e1e13d41a09353179b2f342a75361a6c2211a9ddc5eb0ce61b4a9dcc5310a99144e3da88270f6614fc05983a70992144c21953b78d0642f29dac519086107d6124862903e94ece36f9152a763390c9d7c0c51d114eb637f85a509614eae2fa83f6a753124c8bb8490a74f102401253a5889a4e8e2718128a2ef14048bb53a18c22102a9cfc50107ed4e7606c8024a73700f425853998b2e06f29aec03b26b94e5e399874a8cf746c43b6867b0edd4e5627b854ea7271cdc45553918a5210a24fbc9f7249d4e3e2c6908f22b20582381c5770e05467e190919e91271bec4494a9f8a5a2a7a9c6d2ff07154e2e21f8490a713073c18853578a521dba07cc0e726ad03d607c80f4a70f1bec6124ecb850e3b2a9c2c03525794e0e31387330e992f565ea8122a7030d443b84bb18a660e1c5d8537f8dea1ccc1909182a6fb20e44535193a32612aa9bdc1dd04561cec3b9537989e214d437d92c3105e228c8db53778c5e1d329bac1e103de07b47d0537383ce07a47e953718b4e05629b6c4f526d94dbe8d7854ca6db13bc27e8a66a6d714cc255536987ce0f5427353678b8216fc2735365a6ca4d8c27a84fd09f229229b2c4eb09e213b4524536394d613dc6845361902e10629afc13d03c2052a8e8c1e703da3e4280bd01726be4744806535f85160a3c79950179ea2405c82548ab915615329aec5a304120562254c38709514d6e8e1854ca6b31c343878a1aa6af039455d5355811e071a9a9c5110a1e2c8a80bc287202d4d461a4934f839e0c529a6c1cf062d4d2e0598e88a693075c2c153478df21bd4536534588ee15429a1c39722f12e465c883eea6831e4431a48ab915621128dcd1b9259d4cfe1c9864108514cf68cb87b0a6270034042516184b24582988c09b00494c0e1a38376a603030422747ed90761fb41a1513d8c2644f22dac07d026a16d2964c4830cf21b4a5efc71d17192f5695a843697a319dc3b74bcda3ca21125e2c47d08952e7e02a9236973711b42398bb4972f09e400e800f01552e4601c8e328e170e0c29545b5a60616d438589fb13fa280c5008a050a5a1bcc39688c3a13e460c42385e7052a12aa385c83d11864c041748be08b6b01f498185b50e160d3c38e8b97172227fa5cbc71d00fa0d3c5cb8b9117ad2e5e38e834f172e2e445e84b978e3a0d3c9808b9117bd) (ReplayFast.packedGroup 6 0x13d42a788472a9654c497289ef140e1ddc1a5826306ed4a361a7928caaa31cccaa855538c7a160a887c4d1221d4b7e96f80848cd315143bb834b0e7a42f4875852b0cd219d420554ffa9fe3ee2948c33f252155461919376aa9f17d40b39161047a4abe03292aeaa971bcca975549945e54c454154db8cf208f25efc34f0eee2f7a93ac6f30c5e49d2972ca1b1432230e37988c2a4731204a6d496992d204acaa449ff8df243324b4c9ff12d232b25d1c3f525ca0fca4b4d54913fe328c27a852f15ba10343c2954b05a22fec079896918ee433464d850329ea42c40864969aa9614bc2848ba3195e553c64d949f09661694396870d09ea25ac4b4854f112a21144248c35235a21043a98729234e19542e8871f075e48e2aa7d54b11871cb427a852f11852e8e28480f312d625a42a2871d23de30d4089954f0936527c2599145227216941d283af192246c422a80b31745553e8f78c352a62326aaa6c72d1155552e379954b0a06326aaa5c6e90de612cc64d554993fe0ba451d49ff826227faaa3c38720c9551602a8086a19b11941c390cd0a99550e2d386fe93ff27fcaa0c2e914e154fe341953d8ee614a4a96c44b089e0eb424a551f8e7a126c2a2852b0c3a102c055939b0d0613441c449ffaa5a27fca8f553b913a0cfc8d69260aa6f151438e873d21d60e24a9ac52b21a654d2875c5450e7a43ac18a49ff8a6e13d42a78847232e103417486f523e628a41a393cf2a6e54bc3bd89ff2a7309541bb55378a6e13d42a78847232e47cc51486f5081a4f3ca97900f13fd54d6341840aaa6701bc5a855318a6e13d42a784970db21bcc4239197108a14fc29b81130e661fcc2078746aa5f465c40b85370c5e4b32a96c2e9026229eaa95c9290dfe09bc189462582ce09643125529a22e12d2a93c50309655496a6a803b006a070aa91c103019954860a181db03b205daa8fc2e905a228529c9c33f2725513e26884d329252c960728b2497e30cd41988bf0957f513c55f8ad0aa3b465ca8dc3270dea1d2aa8cd20506dd545e282847f233540662ac9018aa2b092c12289d4aa270ff4059811b256a10ca5d6c50f1759544638e83610ee612cc25885a51251543e13d82c8aa1b1bd4a85c6270e9154267ec85591f9d541e823855920652e9e27c8533070e1be45d355058e1a14dc39686f50c4e0b0639482c10e8d540e2f585f12361540633b836104793e2e78a92731f15403e1ad873d269d4026387870d180139c637a86f9193d37966cd8de10d223792733ce831cce079c7384f959f2a3ea480782fb20393e568048fa105ea3e52804c2fd05ee4022a7fc7251f7d53f60ee856702b153ee1c0849d09cd53e6315869ea9ef086410a8772a9eb527c28194f3a4b212caa78c20f041a0b1aa77c5670ade17f2a76c0ef01b153ae7e68f0f03e63f9aa74c0f100c54bde1d892f6a9cf1adc9ae81c2957f0cc455f54e587ee0fc4a71c59b1c6553860288035010d537e1ad918523ee0e22a6ec8af0fd20c0a406c4f90a6e0e1c379880d078d536e33c92c6a9b3044c5d254a989de52a2892c3610e3a03cc89254d781724322a6ac1d9039e02aa381c5670e05534e33c90dea88f115c1fe86270bae2062965c71d0e2e09e240cc4f90a6e1bcc1c392cb1032104a254c533095150662ec85d713b92afe1978333157d35c61c294b49a5334a46b853838a6e4e0a9bdc09b26f5463e278918ea51313cc94451a981da46a23d7c6fb0f5d4dce19b9446a42f14b490b5363853a5062939c1e126e520de9b693628db313ac9394499893220da1d5c4990db10dee1bd83aaa9a306ac5cf53d7806e4f5a961c4f1258521e62a28878829704e40a5526789d614b493354cf89fe12c2a66c73706664a3a9dac659276a1d5aa52c72d067246d23f5c3030fd61fa48c088af2949532e3db811ea74f113422583b5274d53262a584711096531e44086a2a51b1ddc1bb51458936451204ec09d251952be1bf857d0ad652baa62c31d2705530e7d98fed03c640caa60d4c1052e411414d8f2ca9833d2c1499044a97f1be437a899aa3271bec8c94931a6b6229a497c92f0c4e18bc498492f930e18a449754bd86964c5aa5dc5f71c264202a5cc2491fa552de8cb917aa4570dfc1c1922aa96b13fc8e254b38de6421aa58c37f0afa15ac28194af8dfe4712a56c7430a5552ae27684f9133152a63799230a93b14c48fad1f527fd41be8368feb0d1a41ba86bc4f521ad05560d88154a7c723ac2eb88d29c274f8c4cf48699c2652744348ef50326385aa53c37f070214241fa530584aa4c12a52c1130eab0cfc3aa94a3898e0472a50c50906fe0e042fa90a2a9331c74a4c4ba9867e2ea2a4fc5030961206e40d884aa93b384c7158f1303023d72a4dc1b32221526607984e6a37346e408e4d4b81f60b1a6a1cd430526352aa4bc95f070e258a43bc09710ed48c629a923109554976237925ca92b120485b549382ce0d4c16346158b7a18542c1474f849252423a4c7490a1e1d3aa48c6290d3d48f627a923ca91303b408d4d7d8a1e14748d14d59826216d26aacd591afa36040f68d549afb078ca444d599b1235640f38d7ca91f0d248b554878b3217f26cec00b002a02aa6b4d4871ad207b40f98d9c9ad335640f88d68a9172d1c5448341164d0e8e01e85a107454f866b68dcb03da369a6c2d48b1ac5)))) (q (q (ReplayFast.packedGroup 6 0xa54822556d8ef6193c807877b27da55b417482e713c955b6a94956b8e3a55a60b382bf058e03dc13d556782e20b1aab2c6830921547ea8f8700aac707e49ac55618b4a557e01e8e32aa3f04d4a8f555d81ca4c2a919c537083648cc3a3555b8e661cb463442b785720adc27355598e3a1dc292bc73329b2495aa8fd51f06d2045420a86272a421034aac8ee9052a411aaacc49b2a5254ec32486ff0c22183c2599557899a14aaa8fd5210ef60da408a841506e60dd4a8f554f8a8a440c04b852b0e760772a98c1670469547e313840d2a3e403c20695310c4e103417493f3144e0c842379033092a124428086832a21552636f9542aa6354ec324873b2a6154ee2cf85a1096954c6a9486ff281612cc2688772aa5315a42bb8648aa3f126c32795290e7a43aca8f8314aa530ba44fe94b913fa0c8c513552186d2045434381350829536629f94d8999313bc27c8cc8a9cf0ba44e854d7a6a62a0a9d6c4552791498e2d181589d733ae42f885eb234d3ae60b38eb924c606ea9acc09701554a2635382369dc714dc46d4eb9a89e059c8e282bf037609bc2d495211af608da5d3c62f06561d225c9c5a722611056168841493ff4434a9448e39f4e3e440f68f0891c30d448114499876a113a20ac41509320ba44e5481d839e08ea316d3d71e65126620a82e91426126453a45d387f648e224cc96909322f7c53b44998dea14dc47188e112d21c3439688db144e0d1c9ac82e713ca099440e870114ce174c2fa89ff13fa2e4c13f8295246247c47628ee30c5a188c4158251235a12643f087530b5e215a5c9c72d22f622748d68753039e059c90f49ff865618bc76e904526ba4d8a2e9c2e70a6e236c513872d0e1a1bd42068a49174e0e1c2e885d3094e20ac41791ad11461d4c93a917b0e8e0a4c14a86210c464a2240ec3471726099420693591d7227fc52484690e5a1c3437a8537081a27f4949832b0c5e539c8bd82c11c7a229c1e1881d08354d6627c936d1d722922972c70d16494b7e2a183ad22894a0e0e78236a1af4eb42594eb9a21a45e41ca90d697631bcc5d849f5813608f2461c0bf004910561688414912b1b3433c848c8cd30d2c85e441592d2225420a82e9137a274427a852f138611942a68849101e2104423919725ca274c38689d71392103437a952f23e61ca48e989bb137e17444dc826313ea070c01a88dc8bab0a7c7a1441592d2225417486690baa230c2978a4f250613d429784650a9a211c40b840d1d721ba425984b5099e0e1488b92d7007a10542d08a630cf2535c12e94d52233082c0554eb9aa6213d42a6884910822a0c386872905ce17441a389eb04ca54940b3944f22c208d49cd92bc918725a444a82e90dea19a427a852f081a230c232854d108a211c42491ad232e210440791f31d7254bc8e989f113b2098c94695490e1a477c3968729065a1d1c3a985d10c4219540b391610d9e08f40dd8037010a02fc2464eb989ea14bc4b488c308ca1534424880f1082211c8cb8845235a1bd42ea840d068e3ae4386872d22f61ca43a3875306560a4c14a82e70ba2174c31086232512098c88c52898caa1b3c246842b0cc2214c3ef82511d8a3a84931c5a72a553ae6a98840d2a5e474c50289ed04c627fe05289f511ba17c486b92d7096927d688b814f21ae12d246ed2df0385230e37a84f50a5e11b42a68845108e46b48cb952f23e627d450f8263068e54c4528870d0e5a1d4c32a82e7039e277444dc167046d17562ea8a4f13ae29b22eac7010dea13d4297854f108a211c4249197108247cc4ff9531118611944eb88dd14de54bc386872d22f627ec394874704fe0a542e985d5039e126444d8eb8918729444618a4693ff28949448a1e8cd3282c3348a1893af13d429789fe8cd313d429784650a9a21244078841108e465c42288c7081a1bd48db92892a5e474c5038a1113de275c24d82630cd2286c9ac872d22f61ca43a3827f052a17442e985d50c42549424c889b04163ae42d39262a9b702b40b394da912b225417489bd13a24b944e984f50dea230c4e4910d22f20e5429790d708da26fc2a6935ba19646da972c4f50a5e0d3c3bb871d2a621dc44e889bf0cea1bd48db92e5138d4c1e25e8432a5cb229c22a935a91b71bd4a9d91b6912b14bc97288db221a45e41bf839521ae0ba4aa78a2d0dfe22549838a82aa9f1ba437f86df260e13d42a78845108e46b48cb95492646498419682e7057e059c4ec5549a36e28ba983c7190afe15c43bb9306a1af0d1ca9548dba5ca0ba446d90d72a914a0e5168895250555262979283264628b2a69c48129a54a0e5ef8a82a1af13d429783470e0229b437c846d0a9a435c42882e7052a1e944f5903720960994358954e91b7236c27a852f0a9e211c8cb91f3144a230c5ef954891b71c041a395310dea0ee427a852f0a9e21144238849235a465c42095570e1a1cb48bd88c30e521d1c3a988dd11b60b9c13f86230c5a16bc24c9282aaaf14bc27a854f108e465c2f38845104243dc37a8a6f08da47c4aab84c5052a40843a5903702321464240843314c9555e37a82950e9640dc28e8481023602cc53255558bea4582a98c77723dd4b96297840d25ca44348bc839505d2498e24d84f50a9e211c8cb8845235a28648f986ff1252281c36f86690626498c50d52e585d2284450c846d0a5e) (q (ReplayFast.packedGroup 6 0xb028bfc3272a1913be2778533094d1ece3d9852aa187527c01e94f4a0c70d4c0b3825b047920be171882e9a171c7c921482381660ff44114b7384962dca64cc2ed05ae2ca246dc1fd26b120bea8f88db2a3e20bc16088cf1a1520bea8f82e7167e20bc46dc2d117f120bea8f8ca70dea31d423484f90a6e0b0420688db1866430c64c8701070e129c300882f0bae228c6518ba700fa0984acd906b20c61dfc358914d8e3a0d5c1c450c38a0653d48588ee291b70b0429b951f11b64494654439b8b420e6a300c4f90c013b8e079810c9a170b9c59f4bb1870e40b25d5c353269d233e0798081219d226e29b832926ed224629b91ba90ff1bd437c8d0a90fb0ff4059889a90731c3496d42c1aa3e0b04ad9483182ce06f240fc46f103e5752415c50508fe156a411c121256a226a40cc71d06c2576a300c4a71062179c30088912299203680789ee8f671cf487583150f471874205479f87f214aa34ec33924c1174e05983fd0a6e14fc08983310e66047cae887b1097e2022160c2e305d228fc29b82c1147611bc313869d101a28dc24b86f30ba601f43cf8a3507fa02cc92b8a1d201e49ac520479f85d228fc1608a3b0d3a203451b85d300fa141423f855b0efa20ac37984970c4e14dc92b86830f45174e37984ef0a0a11bc12488390ba6208c3cf887d0ba21d3c32a87a30f6628d40598bab0866033c1c292be901b1a741748a3f058228ec2378537101a01f440c8a3507fa02cc43f8a1d201e29049588659253921fe8f9889d10424c1ca6c481985d228fc1608a3b0d3a203403e93430936141429b88cf11a211fc953877d2b9e282440c882ba01e287240cd1f3267a483a406c46f05d2092441c85d30f3e21f42e8874f0caa1ecc51a87fd816603423d9d0c32a2e02b48bf47a387f60ff451a847f258d1a761748a3f058228ec313846f0a6e28c427c85d70d3a28dca2383870de6203440c8a3527f60f341d284c50a360fec3d9887f237d1a761748a3f058228ec51885d70ba601f427c869d143a54148078a408d3b0ba451f82c1147628c42eb862708de14dc8f9889d114a43dc440869d0caa3b8c52087a3241e28223d1c4ff2a21174e313846f049220e443e86a285830ba451f88cf022a10342e98a1d10561414ae6848b14821cb45d88a370de60b0403e81cf0f4628d40598459235228241a9831104da1c0474a80a1014a030c8a5805129c91e8eae68a41247219e48618529015a4d3c8d4835314110b0637984ef0e5a1c3429b862f24ea0b0445385d10f461ff4253838507e65254032940314692ec61748a3f1056174c50e840d2bd9226e22c843290570ba451f85d3143a14dc51884f908d257cc520870d0e5a2ec40e78257246628dc1c386f3094e20ac41885e7235a18044489261237a1d4c8e9832d1412195444d89daa4671034af34bb185d228c4234807d0c5e48cc5d88a36a46757cc5209233146147ae23483fd23d548ce234807d0c5e1cb437a92331ae30e14a674839902e18bca97954b082e1ba46b88a368ba70ba429b853f02261ccc97695cd14821c3419f926124a6220c45a84bf016620e42e98a34a5db1ccc08982e90a6e14fc51884691dc629044088a3507fa02cc1d38433104620a49768808abe71dd499bc35b266d57c627f84b29b4337046d081f11bcd57be28283ad08fe0fc28a5c38122954b3640b91972599207e06887a5103d57b69a194cf221a0e5449486ff0dbe535418b55eb8f3a0342af4c3a72575579e27f939b24b157963ba91ee972311fc1d685051722545aaf1c5a10b2e0fbaaf0c71d06c21dcaaefc71d06c22e32aeec0a11141576e3ba8b8cabb3096c24195d78cf21b3aaeac46f0c561062408c7750cea120c408855aaba7059c12d9500aba314fc1fe80b308b2544c08d84bd10121ec2ae7c71d0a8244e41d6847f1142156c204852b0ebe111aae6c77523c5572e1c286e92969464e06f9192ab931c741b08770ab8f078479954a981be52a2ae2c72d0e6630eaae1c5970bed570633b8238ab7f1a9c11c55518a6e5542adec339066a307aaddc6f30e95472e3fb851d239556e63b691f70ee556de1a9823cab6b56d4619833918c556d6198833f195115fe2b6857f0dfd56cea8f95b1822a04da932c56524c956be2b5857d0dfd56b637a86f91a1d56ae8ba8178ab5315ac2b985f8a95b15f42bc83832959569e2b585730bed56962b685750bf1054e0d88152ab4703cc16341fb83f6193aad0c20327ad567e16382bf0e3209eaa8fc1312a3d567603889e2a42300fc908559b873a0e6c88b80390b36070a28fc4c90a3d566631586a2ab2f0fac2ff55958ace15a43a15593896a4434a9d92d6ab23237403d81c2aa3f04d4a8f558b85d2562aac7d0451ffe07b47a5525989fe12cc92c94ceab1b0f7c858839eab170b9c4f5558983da3d3220dc61303b9105e20b850d0835547ea8f958785d229d2ac2c1c30372170c85254c7a98e2292ac0d5810b4214ac3a08648a3230f748c850818d364202ac1c73d062956062d086110c9155fe3418388aafb134426982c2aaf71b743a15579876201ec1fa55778ace15dc37f5575816610caab9d52922a555c617389e6aadf0144041551f826a547a0a9c5a70406054aa90c1690381547ea8f95210dea55b6776829520955486a8f8369022a1054a90840d06e655b431386f51dce) (ReplayFast.packedGroup 6 0x276404485ff049a01c471546f186a2195eaf087392ad5164e3a8836905d213d423b8553109221044239197108a208487b8a2d1192232c511853101660ffc08d873125724b9c28e8a1f0986315437486f3095e28921ffc0b30a6213d423b8553109221044239197108a208426284c701da10cc21b851b0a320ffc32b912f18aa0d1437586f110ae1fba004c95105d200221e3c4f508ee0c1e2a9806b908e465cb2b400989ea11dc2a9884521ee483c423919702620024b2b8a18801300243418c0d0806044c1a884f508ee154c424880f108e465c42290f702621c743b88375060e046c056844f047a0e940b3806a860f11dc27a80e3098a547c035d4192cae293c85389ea801313d423b8553108a43dc9078849101e21044239197104204c418385d717d6283c50c88c7118a02cc1d3940f0e62484c2988733086e0f1c1ff8401098e03ac074806b0cae315400485930dd6216a5f5c549060e0ee424984f508ee154c4239197026231042eb84f508ee154c42588811092203c4208845104243dc05983a7281e48243988437078e0fec07184c7070a1ca421486e90c42547c25a86a317d627aa183c4f508ee154c42290f7241e044c4248841108e465c4108131060e283c50c8a0b016614c4399811b098a131c21b8c550dd21bcc2578a1098ab47b43944307822613d423b8553108e465c42290f702620c1c08d80b318810c1e27a84770aa6211c8cb8131060e595c527430789ea11dc2a98847232e04c41838c41acae298a183c3510e3a038c26384c5022613d423b85531092210442288210fce15140988115016644bc21984370a321954af087710a4e0dd4a8f82c7058605c41348d03060e27ac1268c5526d239da183c5270caa15146209369060d340e0618cd3803a42d2183c23b038a0c1c1918c550152275262ac24d0bb239e2620d17717d639dc7e7822305ee3e1a5f5c24d0d22278c379872892a304c44a8845108c211cc5f58c551882308e3418c0c97d713d40898beb08061a0c606844b1496334c05680e524e24b6a5f5c4f51a06297cb2c92da92a32544611813114520bc459883510d06096416e8beb0e3a059c11e823701524dea611c4f50aa6211487b920f12a221244078847232e1f9c90096571845593e227823b09aa02a4aa752018d0630341a88113080604c438e95e10ee21cac1ba964f01ca0bc408d80ad089e08ec11e9201038a059c134830706422df2b27c6831496596c08d80ad089e08f41d281672c9d596e07184c52a3e593eb2789e6a14f01c41e54c0d880611e4963495189ea154c422882121ee04c4606871d069e596c4a989511452315407282f125761cc49738b31074a310432a87710ee60dd439d8739263605bc8d8871d02ce08f4853965da6f608dab2dc4f50aa6211c8cb96592cae29eab2cc113108e465c42290f701ca046c0598d032caf14c48f94c0d908a43dc6068a2905ba2faa606c113241e2854aae8c0cacab0d34984565380de034a9e5c7b521ee209c42293cb086559462a1867123b1593e03885dd07955926230852f0a9a211487b88212c91502634195588f3f50243cf564d88fa100c3388543075a4a8c8ec864107261cba8ecc58307f24762b25c5110a994ef605990f7104204849de92e6ac930ff40598b88ac8f02b493b564582364b9c2888821108a493295fc487257d4e0655384e127014f363da90f7104e21149e653818cea4e02553c40308fa2a9ab21c48707ed590627084d709a215142958405083e479c2f783eeac7f09b406c563d8a525782b1dc36129ee0b1aa64c5d72991475626c80f123a958e60ad8655047158de1d984e6a5574aac01251a586a646925fbcc3106762fdab1ac167037158ce2d08e32ac6325a46425443a37a510c600562f85d20b9c4ed55b782ce56dab16c2d705de284a5d9c71d176558ae29c836eac5311c42a9562790aa1f4259ac3311669488e2eb9222a9e753cc258562585822d6a40ec353103921ce42c8872ac4703b419a8120ac4305140a082c897e30ce45f853d9a7b21a82623c3310672311a521c2c11485587e0c39444ac3b28149a989eeac3705140a18310ac330e9c22983c8ac2f1524160561586b642f2b09c5a10b3e4712b08c8290f72046a99ed33d0e99583e16e82c117e519be38e83570cdd583639687f28cdf19bc1c4560b8ade192ab04d1f317c94b3629884f5022a1054313846b0a9a4b3442356078af6192aacdc32b2b355816191874ca32714d48c94a0785a2281a8d1c5312345580e61692531915580602880248c031bcc30052958a6e4a52affd11f039957f607280ed143154060b39500abf715ac01255b98e3a0d84adc55f9873212d2afbc73d256157d63fd836eabdb093c1b741d583aa0c5aaedc1131751575619495cf848a0dbaad9d0930815566e31487488f6f104cae58746823b1edc08e4b9988a62e62aa5c67f2bc1547e0b3871d06c20b1aa88c4f525b554161c8949ea8c7135429554478a6a46ea9fdc35b262d4dde12780b329954c1e38092ed8a5224a41cc859f08514b6e298854ea57f12bc1c8925107dd4ac633b95e0a53b118c23a8a44a4d7292c22e8a5ea4af1a0caf052438c5e2eb444d52338cf21b328e9c54922e518062338600a37f1c741ab957ea37b0d04a3144ef870e13ba300c533070e175c300482f85a22ffa160c82f0266))) (q (ReplayFast.packedGroup 6 0x14b425344978942127c13e44158806518c22744018a56135c6d2876d043a1daa1bec7330c525812132c31b2b9d097e23087fc822f002408b82e3105d045e171811683830b44b04411785a204542a48009026e002437a84f525b6211c8cb88450a6202a403e832b22f6460c600872b14de15140748bf50e02100c6e0852a81d71524a6f40e989364544a4f4027815201f2004c549022a0da409880090d0e105412f82e9004e296c2a48369022a105446a88d70e1a13d429892db0e5a21144238849238646b48cb88410ea61bd48c187470e520cac074402785d2097c0048131004e1c342a48369022a1a1c20a84f501d6044c19f8883225e477c05687cb14c503ae38684f5145a2324465853125b61cb49e98845108e21248e19183235a465c420832b0ea61d1c39480e98b0e181413f85af0c6a0eac89a40278262002412f82e914320d1c38684f5092e009c38080e914da14b484f86f9108e2124428958b0bce21043d282650956129c3948167052a4d8c1c285d1038202a4810803b24c61cbc0328119284a298a074cbeb04bd009e07480eb098a0d1cb0d870d09ea045c47788ed11e21e7c53184610166154c4228849104221044078433086e1824200865b06fa1ba437b86ed095e1e34527802724122f144f5437d84ba1ca4ac585d1289e2f149df931c822f12fc386854906d20454343841509ea14fc29892db0e5a477c42281170fe61c3439684f525b621148d687530c120df44248841108e465c8e185310d0e1bd48c187290e8e0cac13f85af0b0e18d41d588670ac602a446044978262002412f82e914320d1c386854906d20454343841509ea14fc398870117d629b424b852d213e1be442288471092562c41a85e71082513c1d284ab094e1ca49b183bb015200ec0ac8a4f090e4c625f5c72d02620da437a9183065602a42da4731ac3613d45f588f10f3e298c2308553108a43dc41092b90e620e9473c8a4e97d71c3427a86870a624b6c3968845108e212487b8821235a465c42087530dea460c3a3872906560b9c30285870b5e18d4433886b10a621843308beb0bc139e62578501257e15a4a954a19a6a61d4450c872d0dea460c19580a92c39340e2fa83ee978b0d1c12e8bc497d711843984bc5ac36059c75c826d057d29960568a0788062f1212fc2e90a9204c41b4811500121a1c20a84f504be297452d877725b6211487b8bdf141a483c33b866914411e7e24d8543080611f4338879e918f13d496d88491082211c2f388450de6231a12fc4f505d204c412f8a8325b6211400486f5140e126c5329183065602a45024a658e5629bc5328b898a8647fa537c4610166208487b851d0a322e22503ca830dea13d496d8847232e29bc38086d9070a02a4502832b23061d246e08dc30e561884295872f083a2994230903684bf0024098877704be4ce427a8beb0a624b6c423919723e6281a463c2db118e1ca2512c4032471286e2a1840308fa19c439786410c764762508c4612619097e5ef80098262002412f82e914fa4d4c50a85490ef65954ab8425f801204c427a854905d211dc2a98845108e21248d6919710822844298877b04be1bd416893151435097e29884f508ee154c4248841108e465c42291ad264a1bd48db82e7145e27b41a3837704be566c5024a1185d200240988a11001204c42a48a2498ab02cc9754a258ef65954ac54a11a9ae2862461c0b911850ffe0b9823c801304c427a80090e7a289496d884521ee208417483ff05a228545d986550d06297c23080b30de23102463c53109ea125c8f886d9106a00c42c585b1077623162f0838b101b200442f43ff85d213d451292db108e002409884770dea0ffc46282d1141a54bc40648c5918a126c1a59536918b04c427a92db108e465c2f38531118a0b445068a112a1a0a548f848c589ea1cf496d813108ee212c4408e7887ff13d4004873d0696289496d8849108204c44228821108e0ba437a8477232e43dc29882f30a8a1d441b490a70936340c29583fb08060b4446388c5141e02cc21a843307fe315246ed17911b9429e09884f525b6211c37a919706d202a4acd85b49cf30da45d986550e9e038a62ac11b0986147462a4d03a62e09bc39e8bb30e3a0c5411282c709a6435a620c46125cd2896004813105d229ec27a84770aa6211441090f7026228945f5c2d114312896098873d176619543418a63144702cc9744a1f8caa288a1e3c2492b31038e80785b4801304c427a854900120f1c50f811305d24f3c2a9884510a243dc3d2920f144a0d445f58a190d061c74a9e80ad0236038ca8f89eb049a03425f5c4f5279e0c1a512c369022a105452b4a23849253e250fc00902620ba45168a2106d215249e892cc88330d3c31243c7801204c41b484f50a92045420c8113078e105466e8a5708c202cc0729132878f044c09884f5078e0ba4531964914b510661b48549022a106420a8c4c883310641748a2c883313d423b8553108e205c2988a1f1442288c31383fd0831287e27a84770aa621242988841108e465c422882121ee0da42a48a1f0166312437a92cc943f039408d851d0dea1d1c3138c4925764b9c2618c5492a301bc93f46f1898a10da2c9d523020d00264a881310012164c3418c0d05d2287c2eb86f1140d215e31482490d451bc60988a1f06a21c743b883750de2) (q (ReplayFast.packedGroup 6 0x1ba414b829b096a3aac7524ea1a2ee3a8476f8edd06ea4dc475f95851d4a07bc4ea4ea1a2ee0a4c75084b51d5a3aae1cc81589d434dc475783751d4256140f889d49a87350c14a829d05323aac796937120893aae14c829526ba1dec7994d439a863b6c14b82931dce4dc47554d43893654ec9ae84271a8612d44949156a49f1d1c14b874ca47f1cb43a651ab865646ac0378bba9423126c05380a91422489c2a184030a561cfc97690d7096a133c1cc87070d020dfc1fc522788ee3402900c96d193a1e7c6494a119dc240e42ea82a326e241f2465c1150a9204dc27b80e906920974b0d88cb142247b468280b308c2154c63d85931702019403791610bea335a8f6cd270e2a3092508c1150a9204dc8f684f725b6211c2f392c30692586c12e88cb01d2029c5088cf913222f141728b68942303a427b92db022a152409b91ed08c2029c05488510f4a21243d680e505ca4cd4913832b2402040c5085201820e480476b52278b6a24d45e289d4a403019424386c322c247fe0378b52a3db04542a481370692586c12e88cb01d247b41678c0ea3db0b3c27b92db108e179c9618845022a152409b83492c36097446580e923d947c6250849f04f117562ea9038a3db3054230917710f1474e3ac84c327692c8e8e192da8f531ea43d690f710922c8a6bec5310a5a34425e8c77717a12c8e9ca8511244d1c5627b80e506821c545e68d7d0a222c8a8d9c715164545ce314874ca26b02a406a824d04922752851d2db214544ce467847714f1164e07288510f4a21243d6859298f702cc23084f701ca21443d288490f5a01b42c94ba7816646a2536d64d0f3e332a50fc7410cd6231a476c82121ee02cc090811f098a495246ac0e50241232e33c88cb118d233e2a9855109ee14c453f48cb8a5211f4383867107020fe432084290b361b3a464cd0514c2341c607853109ee2f32463c543080611f4a31870690f3208487b8c03142e57a4607478d88ee1e32417c2e905a228223c6d1b30aa50ffe1a983ff234d1bb60f68f428db3138c16345e985de0bb44ef45158bde17a20e0c03b11b503a608a8549001204dc07482e309ea15248b98845108e46b48cb81c10226145436c8c89105e592438e83612b72325429487390d0642d43b88c9f0f0a275c43c8c7a8db313d403591728a2b4a44b2b8cb4838313d48b9884b110215240e087852c621e3436c86ed0a2a47c489288c88f1b15240e087850f1a30e48e988cb06a644cc3808e7120fa0b9c46784948f1b15240e096310f0a13d48b988491082211c8cb8845235a14c416888c711aa11ac5368c3b0f1a4c5246ad3251915231e29884f522e621244208847232e21148d69325180107062a488d5038230e4a6f871d105d070646a868703824494958873d1191070629884f522e6211c8cb85490382537c80787090e2e01f485a88c71ce22e9a46ac4f522e621244208847232e21148d68a1f11da30e48e983532266327c4eb88d4919f233c5a2513381e642d4804c71917cb09bc16148ed89ea45cc42291ad108e465c4248841143e15243bf82d117ca23b42368a6c91db03cc27a9173109221044239197108a46b461d88ed0e1a477ca9390b5065a2fde38c86df058529b61a98a6d2a4e42d4374873f2a5e4d3c03e4be5a012465c50f852f0a921dfc27a8c010e5a1d4c37a846d0caa44cc39491350e8d287e2a4877f09ea322464585310dea1c348bd872d0ea61ca43a3832b23d917a62f485828db332244658c390e7a403c1ad807d143e1dba28ac4f522e6212c44088491082211c8cb8817108a43dc2a496310f0a14fc29886ed08d6189c8f8878d17ca1d1c94a80ed0e1e0b6c28e8515070a2cb49278835293e1b645fb51f18a921cf4807835b0c9e1dbcab2923e8ddb30b423b873d201e0d6c376807c918f14fc5f98c8101da231a476c5490efe13d461c88ed0f1a30ec61685312b8a1c343a992750e8e1ca48f6c655226b01f43109134a3a732d49a98bfea2e74b6c2a7852f191144d62e882570d9944ce5f9952f17fd44be298951aa16b140c86b470b893a1c2a853c5310e99428e84f855308ee343a3f9c327209503a617184f501d2154c84f92db00123ae43f9502188c231ca75ccc9f08e639e6a4f839118f523be239847718ed232e23b8cac918311846464117a08a3e940f28fd681d323bc3f98117001223042a280e90e0239c446582e7224a2d12074d527293e0e6449480e8982f0c7c61c48ef822e00242a491731183002446088ef0fe52fae298917a91df15243bf88ef14db1c04738956c94330a5477648ef88e612aa476cca1252230c246bc26d29d923063f981170012230446acc7b119e0b9c5a248c985ce2cb2460c009022e211442391970fe623047388701119215148e988cb908a0024054807d0656460c6e0872b0e6614ac2018a6f185d23260048117108a211c8cb87f311821c0473885490efe1ff482548c18a92549ca4f86e90b4a0e444948c7b0a6246dc61587fd22f6460c63e8a6f23de2ecc63986750f091ff619580268fe700242a495b08f1b1ba4379952718611cc6201844a8def11dc2a946ed8ede19543a746d9874a13d437986d90e520e141dd85d11856142485144018806100232dc7330c1314c496d84bfa1961d32257c6f50df2305a255c49b293e549c1cc8423083e24a46ef852a894f) (ReplayFast.packedGroup 6 0x44c51582cf17d919d682a90530d1241422f7c0ed23651756a828cc48a3b02cc2308bc70aa6144428684b7023e4ad4aba44aba90a0c4a1ccc4bb0731105664e950518f110062888550873302ccb08843483eb1a0c1c440e3873203a4071813103ea1cf42a285490f0a47bc2008d211962309423b88cb01da0cd442290f71882048468280ad0d061052200c5490f0a47bc39e84ab0cea17bc20080ed066a17549138cf9237214744994401a3de1cf42a28c21181e093c20046758a921e1439e8c930bab2e2426b9184895714c42a487850e7a02cc2308bc70aa20cb4422876f10424ef432a86f083eb0e64071813101d212ac39e86751a0a32c423088c1066a07d2255c53109560e6439e80e3026203a495885310e7a19d42ea85ef181e265c19a88510ff657548078bca8ceb19d446345ef8e7a126c5c482cb181d17562a2873d0e1615245e380b308c20cd42a88943108a214480794df10421e945ca84d109ae1384122852b01a60fec2028065281e479c60185ef2c8512ae1cc873d01c604c407484ab25622ff2255c0e901c604c44b683990a8a1cf4385854901da537c44f8c9304be31e424396408733038c09880e90baa0e642a487811a46349c6598477049e14c42a88845108e21448cb87fb09560cb419a8c2701e61ff43958a6f269e341c5c484d71b4a524c13347fd9a4e14c43fe87af1a251ff6a9386e9064e1d2a255c32706dd0e6625587fd1a4232c46828477049e0ce446588510ff60dbc1cc8d1109d60a5414b8a9e9197427c9fe8d112a0a335a3fec4ab0ffa232c19c872d0f5e14c4686824f268a0c9c50fd5f510a124ce3d78cf89197549c37488ca8ffb14c46558c9308ee154442391970ffa0e6624d9527293e2e241cc89288eaf47945e244ab8a921e0425589328bab03a43ab85d51a4d26ce1d393ca8bab26cc3ab90ed01d226c44d78d05080611f450f879f2c9a286cb288d1119ae0e142d484730baa499a4d9c75701c604c407489339962118419c88c1978e31046be88452a0a4ff466b4757a1da038c09880e90eae23044da89b31a0e150c201847d143e19c43cf964d143647646898cd90b4a11cc37d907c918314c465984610aa221144238a6f232e02a45f183290e961ba4a9386fb1a251d5e07480e3026243b4255872d1266265c42391970eae14c409887fd8ffa3272255c42b0a6212ac4608339178d23062988c9d1182211c8cb87fc8957118425547578f5e1d5a4cbd09f25b626644cb8cf909e629b2499c4a32a4e52c437480a9240246841948bcb12661e7a876c0e3026215243bf509b8672461a620c46111d92ece08f81210a3a1302532c47327f91d5e05483390e5a211442890f7235a1fec26087571766048432a8a648ffb1bec3fe917a978f11842a888ed10892eceaea8bc691970c9c8d048c1a13e23042a847fd864e1ff244fc679118d1f76340844e8f5b0b3c5ff425f88c202cc27987f9074e21149e58821113d038e07480e314fe13dc07287dd0f5a038c12f873d01d2428c688884501be43dc4108a9f059e4e1c5d986550d06310468247dd81d2038c3ee8a7e87130d6c1c447dd84be1cf42a2849b0a56100c1fd87ad01c603a44658d05108a02cc410940f22ee335a3d6c25f0a92045499d813683eb4ac461240e381c6097c39e854501d2152408a813706964cec53c9133108a211c8cb81f514c2100c29584d72afd07d62988a6f1d42403c50040e38a624e5442385e725861f7412f873d01d2152408a813706960c540e2933b0f5a343407180a903ea2f4a071c25f022a152409b933b06961eb41b4832b01c51eb629893950e7a1514074849b0a560fec20187ad21361cf42a2849b0a56100c2989395108e465c422882121ee039407480a9083e12c425a84d10dd20e24acd865518822f2a84dc847232e21144108531022a43cc6808a6f281e1d2c9e38cd08f5b14c49ca88490f5a13dc07280e9015245dc8d5425f8a92097c1b495b09d5743dc8d687570eb21474a5148e981d22a023d4c0e914fd097e3d4825f01d228f212fc7a904be23a2750c32b22e523a607488e89a8703a453c8a810a921dec899884521ee46b484d8a1722ee595452689e90bfe02240388c558bb63962474ca7908ee23a44758a810152028c0538a010492350c53584eb0a5a427c5e6884510a2285c87b88210f4a0d1c62a80d101aa29840568065218a293403889e904b24cb40b3871f21d9350e53c824908ee2a042a49177149a13ccb14884510a243dc8d687a52136035450b807113d21decb2a425f8f52097a5e2c8450aa1097e0748a8101d229fc29880a9014e2804195825f14d6427c37d94b7108d097e53f872d11d223ac3cf917714c2293423080b327fe46a44288a170f4a2f1412f80cd033a27a2508c06f1699041e8e781069197425c69047a99196152408a813701521ea42da80a7015203a42a48a1101be040c686847704924f7c84b4a119422350c14b82930e023ab2508d37126ba28446a1c77b1dbd284614b8ee71dda07c41ba8ec48f5304542a481370152029c852917701461ea414a810305320a0c75593628f53152405480a71a8613dc07280e91d421eb43d48849065a154cb0d845108c21dec50850a5a6e257e40ac4eab8692586c9b88e0b1e663c74042808906ea005c00d959122ba4cb438f90a49d430b9408380651d42))))) (q (q (q (ReplayFast.packedGroup 6 0x29942988e79193d24ce8d690f717652326464833f0662325a464cc2f06723162426cc3b0cb230d23fec121023e12ecb2547f9904243dc51145d58f6a4f3441384b7086d0e662a885530a1a0e6229cc5310aa1147605990f7104223b419687710caa4ba220ac5d50ffa04c4074841508c211cc6498d05198a1ccca828932882b1754089851d0ffa04c40748415192634141988531063a14e42a8836f108a092c87b8b69241e44946074415919e175428e87fd026203a42a48331196214c442692cf0ff21052426c33106762ff4adc85290a4e44945a1871d01e625b44b7832d01661514422885121ee20843d2884d098a10dc32a87710f0a230463c85091a16121c99f91b0918301c406645d58a3a1ff407180e918ae02cc23080e3026203a461b8c6b0a622f1c2a88335108a21445f68a6f0f4a4494599824b01a601c462195050f5e316a28ec7fd0262038c07489590baa118428e45d581d21ff409880e312b223040898c931a0e1cdc8da909b0a5a211467c8a650ba9147607481311182232428e495998da30dc62b89578672255623088cf91da1476422851c91830cfc46048c9a1ee576c47688c1866232ca426c1130236465487c47fd80d203a4530846101c628ac2da8549022a04dc53f884d118214c41a88b8d0ff92306074871d233e285a426c53100d203a4530846101c628ac2da8549022a04dc3bb87fd8aa229e4423919706fa02a450047ef8a620df2034c10100d11e2603d92f68e9f2fc455f44a789d6129a373c7190dcd1cee27a8cc8895313b425446f188e252722c9c1412891144e23192f2879b0ee495b43a98a6252921d2c45d0a250d1627683cc822314dca62406989ee03942da81150a9204dc034811302220d148bb90c5128602b408d90f7108a428a1a2c0690b6a04542a4813701d20e941a283a90b2611849134593a1ee211427b924d0a62341405993cd0caa0d4416787710e3a30921d4c0e90b6a01a41d2834521ee211408884f7022a152409b8487075215342308991131e0d445e8867704ba2e3439d86d10c82479a1d4d1771af90d1608984f701ca0454907948102360ea419680b321e634149138c0f0a621c742a6877110961954440874f06890e96034811301ca16d408a8549026e03a43bb884d108a211c87b9197023602cc8798d050a620df41a2c0a91795044603485b5022a152409b80e9068a04444a183a50b2643dc422924d1afa0d44341876f0ee21ce4370c4d121ad164e201811301ca520408d832d015a2a7a088c11301ca164c907948102360ea419680b30221164e87b88450b26331468286258a621fe22c9d0f7108a13dc23088c9249a14c466b43a98226483c08d80b32bbe303a1a2c069022603942da81150a9204dc07483730eee0e94467884521ee483c08d80ad01660d1408843a588ee11cc668434586e6233c4238851232e1e941a283a50c4a44d4037806d16a50e96612853106fa02a45ca43458eee0dcc610862504bf0b945bd41118a92124c6629227181e01bc38e9101011205b4087c035010901a627b85b501c603a4635853104be01a46118c57021e118497a410f92b6255c27b80e50a8a315c059846102421534196884510a220843d292bb25ce0e9432a876f0ee2149c29487390e761344272871d0e361b845f6839305b22ccc98c931b090e0fd463280a900ca2e7412480d280d3038c0748c6b0a62097c2da8751022a152409b83690eee1ff463280691846315a034c845104243dc23b8c6b0a6225644aa84f701ca02cc5e392bb25ce046c2c983a9085e044408780690f121fbc1a282a70de1097e27b80e50b6a04542a4813701c603a462188c108e61fe412f885118ae1e9420189b3019a02b41a88a9f8d0629b696e87709367100c1b983750b2602b4341964e92871ddc9c048cb89e623223adc4c30eb5232623980b31365227e298935b25b521e62988847232e493a426c4f7212e154c2308d008ffb28ac84b8c648eab044c8d690f70e6e1d522dac0e90ffa250c6be85b5108a4e5489945b581d2250c6be80e30ffa21e444f90f70b6a431405688c9145631ac62d9395108e179c96145b581d215249b290a3108e465c4268d7d0ef6045409b836911964c8c6938d2306fa0d34a9c85b4928703a43fe9177128621148998a65212e33424a1c0e901c61ff48bb90f7128629944239197109a15243bd8115026e232c6a1948125b20cb46938d2306ee14c41be825517c5232e87b894318ca2304b2a80890bfe3154599487981661184467884521ee232c6358c6d25c631923fec0e301d21ff4201847d10f248e46be854926ca153c42290f714da28ac63588c118b603948c7494399b2293496c8c4290f31ff44a1887894db591c464c113023e046c19f88c8928711f497684b3099e4b5243cc49b1711213643c8113128643dc4228a651806335c4268cd89287483c50b92d9184d1ff608a8549026e038c07487fd113e1184467884521ee232c4a149978df6316a4a1ca2b09ee1184059859318f6019446095551665232e05981131752046c464c0e515012306621806f1455227e62b8d0728a234123fec0e301d2232423088cf108a43dc3fe8d7d10f24c8c9078c2690f328ac5f6871518d91ff607488c901c61bc428d917701661184467884521ee522443c46f181661184467884521ee2084aba84c50236) (ReplayFast.packedGroup 6 0x2cc4658c410ff92ee65dc8f11030a3bca5dcc17f03223d6a4acc02d12b11eae95b8e1489531eac25445fd89024b1a299c5710bf90d162998344976b2ed422d921c976b2ee422a8bb4a92f165c352864aa323108c8c854938b364b5a748c5b3031a3a42a44c103005201d2a0ec5b328394ef62d785e1277a2172a0ec5e1283a43eaa42c03d22a24aa2a31c13d011e010c3c3545183be5062a27c8530cc151263648784a83f063ca0f5441806a0254a70821f230e3034055543d8f8e218c3cc943d0bc60b7403a541f8b660f0c016858f18562194315941ea87f00eca12c1df02a145260189148a843077c44554198b3a446aa02c1df006e05429efc1df27ad4f760c185b3009650829e9d405036e0f94a938088a7a316cc748c04b1d214f36403879900e94f2e01e839f221a38ca4c7c85f10c6263c3cb8074a78f16cc7484155806e05529dec7c710c94ed6abb8650a74b15dc32853878772021280cd01920454e061778a5d270233b409580e915f54e06177813314b94dee27891929d570ce475548afa9ea0e72260c8af0f621cdc2609194a6d316541c692ffa5fe052a9b2c06f08ba03329b0c0f509cd4cae19c932aa6af0ce43aa831d2441378e089831d023933e6281810c984313d438685190a1a22aa60cc68d0d2e378a536d35714d92fee22e9284957333e42a84a159572285461082e117f52ae6095813318322ae230bc61708154d6e8db889d114e43dc8e1919509764b6a9a9c113234530860968ab9026a306660c80e918414cfe2d3912306214cee0a28141057d25662c58958a2bb16dc305915c90e31f1c3e990fb0ac221c2748c161283a177a746ce911bf737ec1e18e8ca67303a4160532f8b2e1922996c36501821dcc29493a3089d4cae396832922fa4a3a992c1672a0219dcb2e5319866a0cc45f64997932e31aa986c319064e2b3a97bc325064e2aaa97ac49f04f54bce1268c84a5db545403e824304922d0296cd4bf25b13f7e7ef8b1d0df62c2a7efc6f50df22c327eec5450ebe424c86e852a9fb73f6c7ef86891fb94baea4b895ca5d31514a4c52e7ab6614aa971c5652c154b76381927c9ce339c465886fb19390ede1eb8057076d4b664cc86fb13614b560a0814304714b36ad68d210df634328eac0ef23a949ce2a2875f2a6943768698439081516fe2df90dd0bfd428693990a120621a248195273a06a40f434a90429dfb3bf49ba92731f053bf67858f2d03ca3bf295fcf3302fe3dc295cd04b0e4a410295bc19703163bc21a2c469070e0d12956c66b258d2f561d3845d01662f5294ac02b287a456484752918cb2118c396925d10f64a1e41091ad21c6130c3a948978e1a225a8efc4f723bd2c8e59188a6a4ff13cc232955124f7432c9e447eb8e6e044c19f87ea84d709aca6e921aa4eb13d49435267a4f6160a92cc47b0e6149560d78086a147039485150f986be43e2927d0471e6607a47d35227a6561dca90bd51902211cbe23e872f254619c490ac6410b0542c68589258a4030d240ee513fa27e21c28e7d53b096a12cc213850125ad28468e7806d1421473eace8a46a373181ca1f4f2388220efc1c54ed18b36557a148c06102f2017c273428f98ea1174647428b851646e414782a1050e3b42145c28b1e463cc41488f1c9e470a241518f2285173a8c752828b1d590a3e8dc8ec9051e3b728dcc2a5053e0a3480551b5802a003404151b38d1a51628d5c68b28b1461eab780510256030a8b9c7d10fb645760b080050395453e1b2868301824e9289ac59b0bf944ce282855aa1f303ec0608128a1db02cc3fc95eaa16f056c11e50a38226047284dc1e9229d3c960c081931ec53b4e84d8ed31d5e0a247924ed3853e0a1c769509b9e663b7c146900ca0ab390c1e1902e803f008400980aa8023007c00880aaa0a700cc3de8801029618ac1c54eed8d221a5c8444eb98e7a1dea73cca971526189c5464d439ca244c42ce83f49a170ff422a862726c21542680c46d096e33e69ee80d0912f13d42eb854b112e1ca2664c8a723864b3a650c13f2bf644c263ecc7d1ff61a3c7f94c7d8d261a448394c7b8dbe09da62cc11301da0cec0914c558b0e16cc1e286950bc130ae2c5886517e30e2c40087c8931f1654400898e97a3125409a8c7686bb0d7439e85450f6527d64fa81dc978f0614a204bc58c3607725d9c5470e152ea655f91af29992afe27a8552886b20848d68434953f00dc0ab4a2386d20b8c84e488588f242da25bc52f08da1542218c87b110a20848e185510aa6143425b843090133bb414c8f50897b11ccb29442f897a10bc4044435886e10d426192ac8803165c2fe439988c21fe4422840107311ff642287fc9367166493285fc931f037c1c6495987860e2a4a1c1ff24c523be4778c7508ea328a499c1130662047a32bc339126516d632b85b50262038c532909f1286263c9918531213e3ae44ac498f98fa541465049439856541461848c18df6485a32bc657026221443d2884521ee105407180e90a9230dc9078bfd12861c74341912506c230343b88b4318f211cc3c28a07015a23024a1c0e301d230dc3aa8cb28caf211487b841500d2038c0748549022a04dc2da898f241e0d444a18a1714f21c74341932f181a0dd4526865713d202242ff824d00e248524c7c06901c603a4515496da362552a4acd2cf0aa2)) (q (ReplayFast.packedGroup 6 0x4cc3ba857d0ad610bc37e84c511e223ac46f88bd0de602cc74f44c5885e52ac009801b026602141bf82ef1212131422e806f01ca02cc2448dfb25a1142e4c489b10ba6242217cc2f305f113161d389891212114c926443784ca009c219c98102660bbc4694265804e09944bd898123fa260a132c43704ca236427993ad108a2084424880f07fa103422d80270026006c2468433010e13141d39575241223d4880812b296e22fa262c91d00e24402219c4f3275a21144108b990caa21244078847232e14bc1fe845b074e1314399831d24fe1d34310850b126a10cc13086cf0ba204ac882806f11d5142eb2b84c58026006caba890b025602148ca910084cb10dc1328a65108e465c4c585310989099646c8027086e116c27982f30152144c2a98265109224d440782d7241224944ea84bd86c21c7412d932484cb0c6c1798579004202a40ee88d908b613cc2a9884910a2203c3fd8265097a090412d877106de577c19789452412243225ec8d908b613cc2a988510f4a211c8cb8845104219dc010801b047602b4061940f0256142c28c850d097a2e343a584d1295e4b62132c32d04c91dc636486bf288d142e33b8573003604ac1b2850b024608ec11f825b02f1142e5d9872b08b613cc2a988510f4a211c8cb884510420dfc1c1849d070202b4092940f218e143428584bd0e961ba425a44bd91e2091425e451385e602a43bf8513063612746e594ac8d433e9c7ec81e5208d144e49a8ba9126d13168f98988886f009c26288d9134610dc09589050662044c08f82ed0f720b5c48c88b71282533489289a6886f02cc21b44c593460bbc472443782562412219c9a31212260423083310ff909ee04183f0804f25bc013891304f60bc4468427b8256009c489896f11b223ec17888d104f604cc4b3427b85e2234424e838108c2233c13d833f067621244ba8939101e4ba4904850912b910c628094ae85ff1bcc4b1427b86fe4b3ca4f896282470d8c901402791b209ec4b581230a8a009c09988d112de0dfc1c089730e6610bc4b182ff0ba2175c4ae850507de12144af862729510bfe4b78973085e258c37985350e6613f423184310e960bfc45388a30a0a204c420895112b910c6190897285ff13f43a582ff113a1c24261870f21ee2084a7d92bb127203ec47d442f89fe52ba17fc74b232e48a2013c27b12d6259c09188d906fe009c32a82ff12c6527c4689097108a43dc68588fb06ca1e14a5784d10ee10bfe4b5896f12ce118c967884521ee0bfc4688d0b11f60d943c282dd2ab224e217fd125025624e447d80b318b1009e4b5896f12ce2364231837f070210bc4b192cf108a21244258821101e220417f895d086223440408509294e0fc42e884910d420924013443191b225bc4b5846312ce10bc9458962885f25bc4b3846306fe527c4689097086221144248821101e0bfca57850112b9048e46c896b08c625bc4ba87370cb24a6445a91c302462afc4b3412392d623644b789750cb21cdc94c88b3104e22d48c08463085e1314a5f8113067e02cc091442f886e02cca5f42ff88c613e42eb83a70a2509ee17988d923ea09ec17cc541093a52b213dc96f12ea1c344b384f50efe11844ba873705e614ec2be8023164a257c1fe852f275a22ac9c98845108e0cb419e88fb10424a1c49c80fb025202b4219842f05fe0be413d900c964b25d417985790afa02a490f94a111a21d0c5928bb311f5487e17985790042077403e846106fe004c2b5801b12ba487c2968963293e096c468808502b201bc7088e2f03c2388a90fc73711565004196833d108a24e48d6825b02ce487c3a94d0386fe0e0468151f5a3ea53144b34d038a0a122c68154c58eea2364009801b026623448f1895d010a117403794c512be122472954c591b21dd48f1895d08ba0e9c09988d1249a52fe09788faa49b044c0729512a3eb236423094bf249a52844ae897323ea25ba926d24d297f14c44b9524d91a22364230896f249a211c8cb91f312e552de037806d1229433627590cca32b23c403789828eb702cc39b84630eb5342e089955c8fcf14c4685435186a254e23d8c0e52ba11d6e3dc88b70f6a209c32c833f0eb610da181c7b109764b6c42288470fce0c0a3d8c531063a1ccc1988113232a1ec43f48303a32e0c0c14291ba93e7039c4f9921aa88f0dfc1c18428a3271cf44c8c5410e1524062788327232523664c8890105d223624c6d197288d24064808133131924064c880e902562402a52c72d0f5d2a7e0da8a9ea44b149c29184e6a20b13cc91246658c0a164431991052829198e33185610cc952761988c68a933190caa9537da256471a8a4c5890786452280ac27f2029484e113837683ef07dc0aa48af884622ba333c60b0ccd33262988cc92661144e2899212a557470c29c525fa5b612e492f52a99c16061c7784be181821f2a5edcd2b25552aae295841d2551280e5f0949d1406526403e4a03940604d45ed4a03955601f4a4e82e114052aae096937d155552760958aab17c204cca4e54a38e3a58eaa4ec0e917b55266501836905de01f2910c755244113262649444a3a746b4410865908c6474a9bec0e917c14c2e09a807ca2b3115c313872d247e1964943889c8a2f4df49c144c9a2b250521d2c3a50992145c98553bf86c6556290ed3bf26e1232e1f584948ffb) (q (ReplayFast.packedGroup 6 0x156424a4945a6c60a4c14b8eac928316dc94a4939a19e125249bc15d223e213a0e5c60b288a447c0e54935861a14aa492c3bd11450ede1d783d3076e10a248ec53109ea4dbc94d44ef8de613ba48dc3c30719246635a938a922b00b461549138b2a414a451c033114524360199368921713fc85849058b1e3c8a481c5912135240629790cc917f165445f48fd83ca46e247dc1ff227909ee099827a91ef1834a4b48f5880e4ab2478c6db24a10276292809c91cf080ca4d48e584124f5204fc09f0f45237e915800887ff4b541ff4177a67605da40fc249103d0f3620683cc878f11bc1e348d9a53a49aa469c5352661234638f91a4919f0b8cb1748cd867246f245fc033071d1e361988de28977093c08e836f09761e3245ec1130a620c74b1548b782e60b1a373c73f0dcd228e2ca938d0295204e01e83a3084e4e7c97d47f98b22423a3f3d2fd20091dc63b887e71e22062479e47e7830605f47f547719eea3d6c0ca8ef2830b0614859819f033a385a0c2c185031a062c715475d8eba05fc0c2818d1e251d763ae819103323d723aeceef033e3bd238ad3cf14e211bc52a470b88da11a452446f18b2250522eac4d90a55154e1289127222513165838b130de62c4222dcae115b21bcc56f442f8d064cb2013c3650d060304536932d0eba489a011c45b1349002601384c5004604d409880090ee1009e01384c5022a008c46c857d004215ac00d870b0baa25cc4b38991085e1cf437e89630de60b04061895f01663a7c3be848902663a5413d845d12b9009e013870b0aa6008c4a7894702661bc2385c02301d213122a9c135004e008c4a78009098b1c2c0968715098a008c2a988e505de259a38ac12f0e151316385812d0989039e38780e7106913163858023004e13144a385530de30bbc466455382561c2a262c02306fe13142a9949f05d223422a9c4c5004623645d9872b06fe527c27a84610aa6211c8cb82ef225e23c2262c02311b213143f386f1133604ac38a88f08de3008c378812b05de237a378cbb30e561bc23f3c02311b2258c09588d10e2b118494546f180461bcc93a836b23051316011871512ea267437889b717661cac01184c52702460c19480a9126d131629689b717661cac01184f511b213149d645178a2e25e238ac73d17651c2e011870b05c623ea385c131117a0ba401145d585c6008a261c0a90c9512e622a852f0972130c2a692e121c5144e0cf81991c11117e29783fd27f24a1c3a9884509721532011c023026a117a011c45f004623ac4b789910e5626c421789011331117e22f8909004623ac170812d12dd117e01188d9004e256c010801b022a030c47589a30a26195408a845f026d144e07280b308c21754b22445f873223ac18389b5016619644d4834904ba08ec0e7893508be56dc38a894488bf23ac009801b123a020c03682431bed0c1e2a2873d0e15008e013895b11b20dfc011812b121204cc4d18461293e266496788450ff2310432a832d060e25141a089b507124b2c98b43078caa45344da8339026225ba013c307004e228c22f83070a26268c4d8802711b2044c29887e711d64c8c8d189b50676204a3f3c37f293e1184664899888bf0c1c28989a3136223644d4845f0fce262222fc8d9060e144c4d189a908be26c2451c12d1211117e22f85310aa2211c8cb837d015224d2409cbdf12891ff629b87b088b71bcc4c94307860e144c22d877185d22392183c0e9060d17763b885d70bba246a3b8c97d0bb2245239dc8df0de623c2378c99d0de626da29dc9950de626aa28bc6f31305144e09a802688b704c40134307804e236422d8307026a2414230837f293e240c09a89051992242a183c45b060e009c485851311ee0c8c8fd81351209144e45e80a911fe144c482806b2129144e45e837f002615f42b5801b04f610bc47e808512061bf41c3806f0de63932286cfa31f1a07b4783450b9f3a3e1c0f68f00860f009c09a88d908b62414483845f09ea0c1c485445b825a009a21bc2ef11cd09962a48136804f009c171826484f70dfc009838100361414681848b04f510c628492e884cb10dc4d188d908c210dc4d182650862266466489b0886f10dc09988ea886f009c13288d9086226644d88535086e227487b91c1025e242221bc9b1063a1ccc1bf83830e9a1884097850b090a10a217cc90505822612132c2f904ca009c46c843708b614344d189b11332117c664450d8afa15ac17c802704ca1e1421b86fd2b4e143470989a52966264a286c57d0ad60be446c802704ca1e1421b845b0dfa569c28689830bae4b64843450d91b2009c13282f9086e116c22f873b0a621534423919725b246ea22dc97d1352267c4d5899508b64b3c379898d108d10de46c843712fa26a44cf89ab08b61ccc29893ff098b5474423443791b20dfc1c18437134626044d8845f27fe1ccc18e8531108e465c088874d131218842498428886f0bbca5888e511a61bc447844338e6614ec1fe851685f3009c2198265004e04bc099801300360214ad388d90afa00842b580c3085e52ac37e82f9086e24244858907120601bc2eb86f31cad10de8e087b50f420394089833108ba01bc0598bd505de4b44069869113510be62be856b0dfa569c47888eb117a239c46f80b327c61bcc74c4265804e2364010801b04ca10dc17c812f0186) (ReplayFast.packedGroup 6 0x22daa86d50d14f618bc52b550d8c5218ac52d55018df64d1c53f54fba9f618a43158c88a9f732b43178c84a9f309a417290d116e952b628194ad096553761a085eea9af01bc0368b36909b2134617534987f24d2232cc4570cb12fde28180f3216a2fdc25952cba2a64b2aa66c43f0469531e30594c5808e52fe2db81612c4e197aa5bc7251fa126f616889bca50b05ac77e4ce399c610a23dad2850f694d269a48314a96701bc03889eca96301bc03889d8917b0cc445e445f88aa117a1dbc3ad076d22be01e88aea2b314dc8ac54578b6e198286ec52521b94e9e5de93a69df70da477d51bd8b0e46f248dc58b12354ef6347945698ab063c62a530187024c028d1c02b234524160168904a32300f48c848f5890223d204ec52101391cbe201872e931f00bc4c751d5831e4ef227ec4df23a9039e27e80e6a49b116492653dd8b1a4f729dac59f2769130619f84c0a35316bc8d454af85ae0bbc4de52a58e3e4a928a5d14b07ed52b636f90b4945f28bc19889d2a95745d477e52a589c21c6495254a984ae4a0aa53c42d14c94a164139284a9435424a8386972081525e1708a7ea4e747bc939914ca71b1c74217529d85c22a02335d38d163d075e33581d7253951662a1871f2c6d10f621e84e6a50b0ff494253018ad615f4980545594fe0b546125415849e4882640c38107063202a07ca81264628aaa05c331023950063138817232e104cae5950aa77f11b43ab528588a64a1295dd3bf25754ffe1658a14a7c70d9c3a7902298530cd46144b73849e2dca933c3f924cd4f3e24d961322594efe16a82eb16514eb60a0814304694e7e895864aa7330b844e753938cf24cc29c6c33306722b329bac2272039488619c9220a6df0cdc1998be8a60335ec1c193010011171e2e390daa6db025411c53699fc615647f4533188f61c1a996c359269d4c962cd85fa83ab075445050ad8df6346a323c775215918fe323863ea5ff306c1978c5ea5fb0db481151a58e3a1cf41ab91a4a5f716841f952f580fe06f2974d0a904f1352e38e83631a954b861b2823aa5ab107429552d1a4e2082a965d12104154aee95d8a12a333466496d52bb85a6279233fc683001219fa95ac253140546fe8df8a5ea55b01bc22e80d2a5571e149df52a1913a48fa94ec4070c3d4a668f592b52bb54a563158a02a51711a48805281aa5a124290ac5290625238619d88e0897f14c43998321097d1bde99486f6943f287c9a24cf784922ae2672c46119ed338e31d92149903113c0044af3a556229a135c33f02261cdc13549e3a502338c4f18c81025a3394579426b864209aa940c9e3026a320250fc24f143d33960748ce493c70b8c672481593c627723dbc09f1269196632c872d0a6e189c1fe9287102a22743db527fa5fe22fa93dc54704f247c4372852aa4e300ec0ab526d828a04fc14551d19c863ccc0cd90409df7233c17082df13d12f26467909c8a17142c77d81e717913bee77d8f288a6715a429950b384fe42ca7c5c1e71f093c1671281e71c393bf66bd82369df7142c0f18f1097933e740f08fce91c7238c5e495c71fb12f268e881e31e352ef61c08383088e00225dbcefd176e2ef40f181f11e092ef678a81eb1df52ede77e937503e63e2a5dac09703b911965da8bc9177a11945db4d7b8cf200246bd4ebd9d7a0a541418fc49d7b3afc13f8ebc859309c4164526b8ae21c7ca875261806e498a92fc4f50a99492e2018670a46300dc0d38150a43b48748e2522b820626e2404c80905360a7475752298ace15a492581dca43f1a0c249515b80de2a2a351c4770d45447e39c86db0ee52e16188915b06292dfe5b18b7f0c4e2e1241fd355223e20fa904c47708da2d72498c4771261401e7938281200d278e4ef838713c5480e0cb819d1e2547f6298811108d649b2750c5311d41129e4248841108e179c27984a707861ca284ad09501ca49c28fdd1ad2386497a8bed17d24c147d698c8abb065e2b328e0c0fb06be24aa8dec68928b146a634492a0a1eb43d459551a58ee61acc3b64cc7998e02cc57751a38b1a066c8474e318e5a46a233dc0090cf61a1241bc83726da13ac2788a7285fb38d470f82fd1c6146562d9913ea27b408c80682fd1f4d44ee235927b27053ab67568e14a25f584c324492daae624b225fc4bf0a99449e23b8cc8a20b1c0482550e3a1961d1a866c00f010d42ce1418ede9d5b3ab47b450b18dea1bec60a509b84623dc2829c5a327313e362d18f238b3e2512756c19b1de13a7e25092f49d2b189ca6381109caf0f7c9404de79a9a379c2528dd69c9b35740ca8db29c2f0624a134e13893613542659633073600e41fb4dfb8d52502a2c4c5af0b12067c392913a9bef16dc8894d838ab21dfa6bfc19f28a9354e402886d10c615742f04d45901a1782681cd7f052a351265cc4d90996043262cc6bd0c9130ae01c963297ab16340c185b30bc12ece1dc808897531ab49c54915878624525ccc49f0936439a24ec035093a128404a9600971b2e346b381eb1aa52e360f981e71b052c966a481031a6129c6265955694db0604532c5b728622926b138660936b253c64549a789e248c24cec2ed05ae2a124c9c47308ee32ea4c8c49b0a5526362378477197125ee170897985c629e24a8c54309aa1104295494fa70233ca4a2c94526c63a9414d8edc928f)))) (q (q (ReplayFast.packedGroup 6 0x2134b078c3705e3321c63c82f11925146604494d71c850cfe099833f0a320bbc16a8aba8a3304cc19f94af139d0cfe4e08adf05ba2ac2182c13711c20cfc07985192b6a147408881131412488426087370fd6090412587e904d20c140e28a5502ce35e43848883015a032406282392072390c33c808109192956b128b74941333b41608d1c93970b8c58848e18a32577c3fbc111059617be60282c11835146658882e315b50cfe9f1892d15b50bc61d3924c823b0654799408b826a1464178851d022604c408e8d1d067e1cdc2f7808a85e32c4409889cb05e2595450442f193960bc45484519826a01cc0988a550fee14745ef851911c2306a28cc2c10a31295609889cb16222f7c504c2dd156d24b61b3944320452296089940a91330b04b01487b95c60d9c55893732045213651982c1147913c606f84f126d51fdea898a54886708647b8411da67233b462592e514a9022e811834d183501ce045813100e5022e039808b02662c4c9299047125a2c42045c08b00e604cc08e82c11a2a329468d8c5f049e0cc490b411d9906339c219902305960472045c073026656d4811876d03be51847ec808b19ce345c94a8c5c8117093c6418ca71a3248b2039c08b00e604d41a8876d8c9e2efc823474d99d60b0468d451d98960b0462f451985ba30120fdc49119b6118c81c411d86c23012088cc8305823292045c0730116047408882e3162d04460fd85190a3a044431390470c9e093c2378fd905de26fc74a85d904a626e2088c32d159a47d412781112ab2229432a888124b914660fd81370a3214764e882ef1639146631385372bda1fdc8cb81112a161d3456686f30a3211bca008ac883f727141778af6823b07ec160811d0a3a29ec4268c668a3b14741988c648a3b3194811919f0ed904760fd851d023a0cc4635411da0460474516836105aa2fba08ec113049e04741b095fc8a3b2264196833126321c74aac824f08de1954341925d18ae147443d48998a6e189c44c8a2b01ca093caf691cb0239226608888a90ff657b20fdc1fb14ae3134426c33105aa408c3b6c361142907ee21981fb14b6314412790a288670cb4198833517ce093caac8fd90d06087c9a58c4883f7408c0fd8a2106c20b545f341fb83f60b2c1b08a0c83f703941278de2811704dc0458add15aa11bc81c855515ba23248238dc71b9644b49e7859f08b6412a045c13701160b0465581fb19620cb46e28433091e30dc19d940917f9123e65b848f207110ce4158c370a6e044c2198c9283f732c48118c372706227487b9481241e0d84504408b826e371c6e58c85185a07ec196833b17e61c74aac876d0d0631fc23180b320723a242aa848f011608ac0618cd3227907ee519902306c22fcc16e8c8680e7546c44c80731fb207ec823884d1a322b2a426c1fb15062b1c4268ad119de29f46928c692902556c29b933c95a32b441608c650eaa227451782e114f52b461708a56958f32146578c3515ba4a846564a8383f601cc7ec8d19208d28be29b923e86034bcc59c41fb80e63f640fd8acb0602093c464cad50c4e2b82180cc530c4e30e46378331196907ee0398fd9204607ec4648301145e31341608c64945f42cc3f548c995ba21364e682ef162d0c0667782c11a4507ee1b382a70d1a4124119822f04523a247b88fa7009623f43eb878b049a0572039ca83208e193c0ef946100e62b2c8114073a08e07ec7d3864f03be09046e2825328c2408c18080891c8601cc42688c906662a640368a2e919352c4561484da9ae2702039c84d166a311c19c8073145d2136a6b8a41067e2872180c82b109a548c4648ae50a6e2b1c5828ad1060210ca563d15906662b1a572d47915f5232656a8ae325222b5a426cc5311920ff4572884d21e52b9659a833905d628ba426c5372b8a1d3444e94d9109a30ea541cb1b15062b2c811946103be54349498edf0206390a565cacb2a7252746574a8384822b9454150f3987232d2572d4fb0c5618a4a9a4a83963651848118ae504a62a0a572ca030c4e314c5514a838112390c5418ae50c4e2bb403789d095cb2b9403789c49507314c3138c39196a0b845414c53aa3a322c1988c52963720ac95a8b1b2046086ca308e8929f6543417790f296372b2c46495372a7232bc63485d31a492b2e56e8b1b06662b2aa9cc339067e30d2a9bd51d19dd4ad61209539256a189c314953728c2408aa9cc26703be518481195370c4e54e458e8ae105de2742a9cc2c11872349aa9bc9b52a3a2b141998ad4a56b4ad4a7d862b2a6b253c628922115f1548e5678ae106662c8261cc33f067230e2a30c367041e087410d8215054e3e9c8248e891ee251848b1551d86720cfc616551b826a226286ec2c116a5226609b88990c9e188412a8fd918ba34663278dc71b96028489695950b2e14ac82086910d36412486e903898bb34646738c5d161e345c950c5370eaa4a8268fc219257d22668238d1f24a64a546768c4b14aa22646745253961e189c57a4d1f94ea2c4c68f8c6101ca494c68d52958c4e0b0468a4bbf977e345c94a8ceaaa3329544e59513858229ca5ebc587278d2efea898bd70c4e2efa8b3c56922cd186e30d8742a8cf519c56a528795120b6c5584c2f9682434450a484d986a30bc4268457250d544e314862f19cd543e0c38ef8a74b15a49d248b78e3e) (q (ReplayFast.packedGroup 6 0x411c0ed865104b617c4a9247b383de3ccc01d94d486ab01cc04580bb03f6096c7ec812f02f60bcc6e38dcb06aa44ac3d98fa70ca217c42d085a3259240bc79988e326be1eec3e99355038e3a240468bae8f67371c6e5912b0eda371c6e5912b04b619442f8859f2592027c295830f202d1db62d1865086ab022c03980bb03f6096c7ec91e302f604cc17990470a320d5497e46678906030a28cd0471fb23e9c350884f0fae1efc28c8f33252600ec72180ab018a157e04a8e888a331bc454143559b8e372c3db842b06a907ee12d8fd90d0e05ec17981df039e3e9c0fd82510fc21f7c3df87d3109e071c0e490470006157c104908f1e6507ee12d81fa8177022c0398135017605ec09982f31b8e372c28c81df039e403c1298fa71fb21db433390470416213c3e987df04a21a3434c94a1209240e40d485bd299a436a3b6c253039e04cc179876d208e199e6e38dcb22563f647d381df02f6199cac0912d265e0ee4817814f20823ccc82a935f014a4af404280550f763a244388f708edb094c7ec8fa703be05ec310884f04161f4c3ef82510d2e1a348209049036a08cc9d8451980fa193ca7d9046817702ec0fdcfd90a3207ea333c1df02f6371c6e59581225a40bc0a7859f0b773ccc825890d08cb129476f4355844e08a474490490d1a08a4110833fa0923dc43028a64817704bc0bd813305e6371c6e580bb20460d5419f873d0f650d56811812f02664edc19fc92d06720b8c94e41fb8266288a05dc21b043a08541078e8920923dc47d3860b2862023caff40b7836206cc3fe40b185c643ba057ca431385022e04580af00e607ec0959247025a503405d80b701623beca068355054e1a1c0bd825b02ce3f647b8833f08ca0ee42fa90410b66444c3e8884317aa1784799858b098b222c8174465891a40e41228464867f096cb0d9301265a073c941873f0ce635eca4c8a2083f707ec05742f1877212320fdc12b025a07ec095833e811702bc03982f1281a022a178c073015e1db404583590182073c8548b84809f16ec02781608223385c7b840af80e602bc99b933505e213141a98110898b0bc499a87f685e34cd409b933705e23f6457a8adb162a2c4c29b84c5233a2adc28cc35325f91316374952709890bc699b825d05e21464088d02302220ce450445198d0e0bcc10d821d041e085474490491f4e3dc4047860b0b6e07343ed885501661982178c25d04b62b6c54882ed162102be03982f11fb2146409b883f015e4bf408840af9fb2199c0bd80730eda073c7d3808b0856077c17988831d1208cc11690491ee2182ca4185b722e61f5c42a878b28ae587c34980ae91073f6433380c9018a02ba41fcb0f049e2b6a333cb731946093459f451985e24cca182c0cb20710bc63b681cf1f4e022c21581df05e609541789023060a087c10b90491ee216dca4187db10aa199c28c8339022114665899253040e411a182c76d05e24d3c29481cf204609541298fa7201e022c21581df05e63a24a96808f26aa086434087d70fb23dc43c5879b009602d418282a7107e05942d990410bf2167495f4305ab7a32a41a08bf885e31db40e78fa703be0bcc10d821d042a3a248248f7126aa16dc305804b0fae44fc3c582cd02c902be81c8e4301021252039c073025e01cc1788883015e0d7c811812b025a43e407d8129016e02ec05883050a324bf47ec451984b6146419982eb165d14661758b78860b289c1998a7681630a9c3438c83191e116481c848d01623f64182817b02ce17d47b890410b66154c0ef80ab00764bd2182ca39167e01b472183eb0106410401b811c8163096c12b8ad0815f220c03982f116362efc28c9023024e3a245df8ae51fb21a1c12580c9018a40e4721803517ce02bc042848d02d210ac33c8f71209208e4532916b0c0a411a057cae51fb23b7c0628e43177e032481c824b0d0e0ee486083df07d640bc8bc904106f200c418282d505de24fc6098c0b0bca036c05880af171d2f9e59482d513c92efe09681fa963704ac0394afb83be02aa572c25704b6097409592bb15a32cfc51c806d1c8646d48f44ac7806a55ba541d2931c85220e17895df110528860a7820a910701cc0958365204604b40fd962d25fd20e60ef82668ffb415482042f180e604bc04582f100e514669b7851918c50bc609682f1025643e419fc3052c5a0cfa28cc32f183d0cfe16a8c1a860b58b453942f1825643e40fdcbf9059e28e2045c4912072022c673845919f5022e248903908de07ea039c07301160c1419f87fd0a320bc417091e30266220c08983311442290c41c8a6114b24a6454048398582253c41c8a529487290c5264a21a3c6120c33c90390ab6133c22680ad2996032c9c28e42913328c403889da85e3478c099884d01ca22646438c3718f20bc42348483207114668f181331442146228ec51d138601c44dc4a21826624b647082ef2731238617189ce8a330a9c3438ae313822b545608ad30e6e1464234806f02f6096c0b390391c863f6456f8f7109061c3456b83fd074e47842db855310f7077c94947fd867e2064182451d80da456a19fc33f27c624b443d433f860a20448f18133067e14743fe888305c60b545f6488394560b0451047fd8226220c177945505aa1ccc60387fd181d220e4418a6114b2174c53f488385821fa616b8a0c8a3b) (ReplayFast.packedGroup 6 0x3e9c30380db1ee208c482486cd286a16bc248885d0856513a06dc5b30bc2210c8b940d19fb2390c9d793c5092901267ec8e43208e0c147ec8e43275e1524721804907ce0f541dc9191205e00b42c78379007602545d480ab209207f47d380d11ee206a46a140d1827a181434680472c3e16dca6387c90f9e1f443e3885b10b21f543cb87df0e2218cc427807504a20ccc8ef4049a75e167401d8495091a2ea4343842b209218140228f71035244c2022d61f2c4e515a003ce43208e01cc7998591008a3f640c981ef0de21f14421800707720314744804920821a5ca1a8bd504cd012618281ef03261bc41dc80c51d121eec3e985491b8a37242289191205e228c486852f081e4b3c4228ba920921a3433280491f4e50dc0488ba5109d01260f781930de2031474487bb0f8e587c1118f70800f390c03980450a92012400388950929001e0398f331fb2064c82381ef0de2012422887bb10a61f4c3e385491b8a3724a49902f000e228c486852f081e4b3c4228495091a1a1c356842b2092587c3328f7101a23e9ca1b80912c1a198a003d493205e01cc799802b1fb2064c82381ef0de201243e287910f821e9c3dd87d30b22152406d8fa70c0e125434386ad1dbe18d48248387286e001c03780e081b73f640f781930de21eec3e380730a92125435690492c3e3dc4068c0c5073501261828fd8808b3ccc721904701a207a47d3804503020122022d0471e6603440f48fa70426412412085911c8600ac2a480450772036c81c9563007a3b7c817838d208224fc42f898f1002010c680838a871b558c01e902f0772084c82486c7092210ac3028211041a3a247b88a6d2862244c3e440db83d23e9c10880c71d1101261068f70808b411c10990490c0a164401581390a9237146e480db2072558c24a848d007a1a1c363842b1dbe40bc8208379107e0f0c2d7885d10be263c2b1885310020114024865d054a0e343888735051a13ac3c740db8426036c817811d807a558a06dc11d2092411c3458451082224145a48cbb100e1b2c3cc88831dbd034679985911c86152440a903901b61bc406887bb0f8a464401e885310864104ab18fa712860ee449f904912323a244388432928740e42a48495091a1a1c35a842b2156412206dcf33032e390a068d02f06f240e42c88e43005615240a587bb0f861f143cb8843107e12541dc890d01a202944ea8edf1106410449f90491232084c74480db1f4d24fe3449432910706b47b880472911034681790390a92390c2c8814b0f8a210c41f84950772558c0688fa681b7010ca31807501b63b7a068c90d259e21443d2814b0f761f4c12080d11ee2085c8dc8e8881a321c4068483f8d0e1b1c35a904120920f0ca1948159e66390c40a902f032e00f42c88e430de21f143c8840b88da11dcab1840b0c69205679985911c860efc2088905114620140c0886d1ee246ac10c90488fef00dc4a147b78b4608140aa47b3923208647448f71030621c43dd814a8edb08ac824464f842e3a222ddc1df24c514661de838a891f00dc02893c3036a021a232c5bd036a48ba205c6071f4d0e6e1118e8886ab087c744430183be193a088d039208e1b542088110838f168496b411d878a0efc8208111a92640ba05dc649265e4bea045c3b9036e06ac1ef90411ee240e434a8bd480e7022c0998073017604448f180891c8604740e38fd9033a275418088e511c604cc0448e43033a535401e95e7205e04d440a951529ad0c068238fd905e627543d98518838f047409991e30112390c6e38dcb04ba071c36086bb22564a9c81c904107360f1481783010eda4742180c81516a60bbc59b41c7823a04cc8f180891c860bcc82381c706023dc410b82150432083474490491f4e023c30281cd0fb61e441aa9107267e40bca67904b08ca28421aac6871e6647442c881e90d8e524c31a9039082240ba180c181031e3ccc4739040838f390c4ea81c71f4e07a47999111220e410482a8b550c5e2d220e3c9d50d0e371c6e581db03b2083410882131ee23a24824860514ca10ac216840b207214ac363830f20824034a0f902f220e0a04799411d8266478c0448e4305e6095c0e78fd91f4e04740e3819311ca3cca0e3c1df038e1eec065903904121ae479991a32081071e3e387d326aa071c0e48e89000a1584305816104cf426c824411d9fb204cc8f180891c86082c88b902f0f6e04cc0448e431dbe579c08188148223044409a826725da3f62088cdc71b960d547ec811122560c041dc932f225a123c82085a30239123e0ef8dc71b965604896902f0b3e168c2dd430182223f6409980891c860c040c9818703423ccc7b890410b46475a180c111026602246e38dcb22564cbcac0912d208240bc2cf9055209652d42328b4c82233f640e78fa7201e077c09982f3208e082c42780a50fae1e2c885848f0a0a04d4097855b06021fdc721956f01060fac7448055022241023fbc1cf1fb21ede0d092d120810c065bf8e790f6e0c045a0862716891ede127833913ce408c16a83531429123e0998089222e390c81789052072123c0c381a11ee241042e1922e891f04cc0448e43091e0314744843f2bce412440a868d2a650d5610181fb9e660a6476f40bb811601cc6e38dcb0176096c09a81fb06aa01f43db86a111c644ac3b647b784b63f6409a807d0f66))) (q (ReplayFast.packedGroup 6 0x10340d380870772102a026c305009e068400390472082161c7ec8697006e10346e38dcb08461074026813b03be1a8404b8225045618647b88e89045207740c493d115561cfc18790231ee24034157813f057e4ae450a85a71af504ee2c38fd90d2e103409d8f71031216cc1c78fa703fa08a4049413b806e371c6e58055034e51c42e480870106121c23c83d70862436a026d02f208e41042c38fd90d2e37146e490490d9a18142078f71009a077c350809720923f647b89041031200dc09f8dc71b9604ec744823d27a2299449a92b90856077438194cf275104ee04b8fd91b8e372c02882272426408c97e896b0552009450a8c2f155609b45e2404d831204ec2d7860506f2161c34b91a9237a0f041dd886710d61e443e388530ac621843f18df702c2197c38987350bbe094419b804d11624a3a207c037208e3f6402a81a7010e0ee4a12840b833e46a2182c04f05572a7c0d0426780a2021a024c3eb0091013e7998fd904ce41040ca804f208e40e434c81ef0b22001c20682ab1ee216cc18280c920920f56744822b1f4e0e3e303934122e50aae7998fd904ce013c823903903de0e3c112820b01920aac049438f9fb241040ca903903de1644003840d209246ac43587bf067f1fe40178ede84cf411c7ec804f20721a640038f3303de164420682671ee205f4182904901923a241158fa70c0e18d4433886b0fa61efca2d80030ff10c160be81ef0b2246ac433886b0f8e1efca1580010ff1099e8238fd9009e40e434c8f3303de16440d08007081a06bc1338231044a3a247d382b18c0e43f447e426783423f640278007006a024404a94e1181a461a048c5612071013e8238fd91e6607bc2c881a1000e1034211902f0066013c8208697032a1fe493f87c509461e44421855d0c72177c3799104809f3ccc01990471fb207bc2c88dc51b9217441338f7102fa1fe4451927f0f761f1427687c70fa61e448d9904905623e9ca2d804f000a0242158c45100ca37146e4822b1d12012ca16804f02ba16e41e5880b106a0ac4114902284cf01540d7839a834306847218fd904c20c12117d0c5045e19ea130c425000d068682382671fb209840ef86a11c860c147218007081a108c81781a1209208947b88915283241020d0d02f0b1e390c003840d283241040d082ada0aa2564406893e84c3390c7ec826106090aae1198e8884c3411c1338e431fb2001c2068423205e163c130941920821a5c0d090551aa62562049cfd925fa0ddc03e40918c0e163c3dd87c30f8a1f1c3e988050f220574a2d884f071e18dc15682ab0122024c29a87330a3d099e721800704ce3f64212830484cf001c2068fd9208e3ccc2c881ef1c8600ac0c987f90f8a1e448d9904904c24ebc7998fd903de390c0c989d5046206e2130c0a9000d04469de864e80931ab423240078092001a070c19501a316342d98bd510ba217c3e387bd02c20004847408ba6be1eec3e387d322ba458c7b88e89035e5382039d4a71d1101269ae81fa800f01cc00380492b42411c799808b01a2152479980e1207205ec01a95631f4e07a42c893f7205e00cc208811107720e2c402886d081504469fb902f082200d4ab18fa70c0e0e34a7086870d5e3a2431a86532091038607080d183324102045d047006a558c7d381e90a920cfc81c82672082034404589d504ae4822045c33f207200d4ab18fa703d20ee41ea902f0c0e06ac04580811ee2217442f85b30f8e1ef408887f90e2a0004167816281a3410481c9047006a558c7d3860717360e3413086cb29c208640688e88867f00d4ab18fa703d2164430380e120820cfc1dc83df205e1ecc0a590490f8a210c49f433f81c2410401a95631f4e125435a90490b5e0444a7080871d12015489f8f70822300d4ab18fa7035609847b880ab227e157a070c6c71195012600380731fb201240708a9f033e4102070d0471fb2152407090390d3200d446d8fa70d42181c08883b9067e410436a858701b648240d38f70867f40e482393f7036a40bc90484110da2118433c8b58822315240709039071a1b5408881b508e62d22070cfd9006a411ca08902f0b1e236c7d386a1067e0ee41f580e120823a2434b88fd283a1f5c3e98f7110c21f7ca1a8251209208bc97e433fa08e1254246842b091e3a249198687036a0e6c3568055067d01267ec8f33032201221cdc03528dd01268238fd91e6607bc003807300920ee41cd90390d320f5481793f70daa103c2368bc0881f411c7998fd900920ee481c820b081e15860648e88881f3f640f7903907aa40bc9fb904108da46a43b643d58822228a1cdc3b903de164422883df07d640bc820814b121a1a5c3e28791108617842f285610c660a6491e4049a08e3f6479981ef009240e413386d5071b11b44c94267a7ee40bc2088473114501268238fd91e6600d42a48495091a10ac919868703de4fdc356902f2092052c30287bb10a6515c7b8805524a9001e003803b0092080c133815182f60542133ce43208e239c82082030076558c0558fa7012a181c7448267071a3dc4a0f84c4871b080c01d81a502a1099e4ea81a501a346547b84049800e00ec72180731fb201240bd81a102ae4102024c03b0092077c9ac86a080933f64721854900920c147ec8e4301a20ee49d780e1a08e41042c38fd90d2e00ec04a80ab03fa) (q (ReplayFast.packedGroup 6 0x67c0ce8e3a82a307bc81d414ba552064c0be8e14822316bc2db8f68816f1644a0986f081170ee41cf40738196031473f404f8b6e2924a22404d82860fe45e24007809a013c03981fb0f6e0814721949b2082001c0c78432800f013403981fb000e1edc721840d084e239c472902f2082069405b858b005a25647b887ff100a201c02385b3287901ce027804d000e411c039808b208102363c588648117022c799803b040605440458f33081a023472182191ee216cc10181b1220e40bc0a9904b04323dc41098fa728823a2487d87c9100206b2046c08b1e66080c20682191ee204440469038822310342118915205d023662a885f10022564262408b84323dc40c182191ee216cc1098fa703d2181c89f835480e7013c02680731ee2411c4738d1f11ce3ccc1098fa703d216f4357821f1d1221c43dd86f10296390c81781b707ca4c92039c04f04320132027c04d000e4124039804f0f6e390c0459041011a3dc40c785af1c8610342128427207240bc82a868f0b1635144ac408d809a01cc02781a511c9022e0268073009e0814a4d404f80e641240038f33011641040278f71084a109c0469039205e201434783bd10c62f52046c58d081a10942139039205e00cc28c404fa092022c8208f330b1a01cc0268007081a013c7d38425084e40e48178033077a0e2c3ff88530221022e799808b00e641240268007081a45947b8808d084a109c81c902f0272390c0db947328820dc411f41398b2a00cc0c08047077e2fc4a15409196ce11dc5b2408d809a01cc35d808b0c26471a045c073040e0132039d049009a001c823808b03be02340398fa703d218b2039c1df27ae411c302840d1e6604e42c88211041a3a247b8804b0b6e0244820868903064f1c039942b205e1f241bc8859100220ec31888bf0dd6128c88240919e6608347b882111d124afc02585910c0a1034a1587c9012240bc03984230d1640e2048c8010b6e04e40d7408d8116077c8249047009a001c2068e43012200ec47390410b0e1a240d08151011906864739041220e108c0d290391ee20f148ea40919c86022c82490470c0a0134003840d1e6616440f48fa701223dc40c081a120821a240468073884608440399038834341242db8181208e022c0f48fa70c0a001c0d08e8928621f240fb902f084640e434594a683ef200482385910272181420681af86f222fc41d84a30dde1b5c873904a834308440264091a08e022c79981e9009e3e9a046ce43055a40ba045d049208e18140268007081a022c82085af0d1246f4433886b0fa6214c88580910342390c0d88037035e3e9c8b194370cc23a24046842b230d06be0fb85a70b52412c81781ada26e3b7a0d0c0912092001c20691bd10d6442c43387c712b240bc0d088651ee1068602681a50406441a048d049000e10348de88670fa61f1c0268f3301223e9c8b18e89042e3dc40c1915c8123001c20691bd10d61efc799804f1ee2060c19f408b8116239c026408ba08e412402680070116390c0db8f330b22181420680911f4e068474491630fb61e448d5863520721a1cacb41a18b220144a70839b07720f9481c902f235600cc401838a81233ccc2c88605081a08441068e891ee216dc04890390d1646ac216944f10cd02460db86c72b2d022e79985912092013400380911f4e022c0158591081a085c0d68e8922c61f5c3ed910b0f2246ac4819039084640bc45f838b0df60ee44d9904a81231644027808b9ee20604264404f841a0136027903901224104045804d0342001c7ec869b081a109c472902f02f6069c2c583bd1ee2024e2d985e110ba217c3e3880102c200041c540918556022e045804f207201347ec80071e660244820869b0126238c112822b084e3dc4744902f077a4f72049cf331fb202448208195009e40e40268007081a024a048cf33009a022c04881df11ed024600381a1009a022c7ec80911ee205f435285bd081a109c81788a30772570a048c6a50b7a165c3068141035e450c118822e8117013c81c804d0342001c5de808b03be49840ef90491fb210346e38dcb1e66238c213902f006616540489041032a0ef41c5813b901a50d2048c42122d624d43098143012e00d42138597012208f48ab91d90e7e17048e3872f0bd6461a048c59728be088c048408b809e40e47ec90490d2601340d0800701160aac820813b1f4e182c21388e5205e05ec0d383bd0b16036c7b8413b811601343fb81a08117013c81c804d1fb2001c2068f33011641040ca8093884e2494817408b9e66013c81c8fd901161582048c3ff22d5022e7ec9049009a0684003840d01223dc40be8427012640bc7d388a30772022a049c201044e024a048c04f177a01340d080071b8e372c0d7945f0b8605042cb8035012a538445083d907da17e4273863b0e321452027c261009b013481c9047060a41042c38fd90d2e001c206804f01223dc40c485b302761a841158560827703241ea4091a08e3f641188e89044a3e9c35082b0809f0c1402686d520723f6482390410d2e013c0d09049177a181404881df0d42025c9188f710312529c7448037027e3f640289213044e009481192fd05522854617826d29f9024682390490c0a013418290391fb2410434b81a1009e001c2068091237a219c429813b1ee20624a2b845d235104ee0289049006e) (ReplayFast.packedGroup 6 0x2b4341894503fa08ea4f3c131131a403c16788a3942e228c4e7498d825a04c44c693eb0262263416e8a2e931b0ba409880e913cd0d461a8812d026220dc4c693f1026220dc096835127da263657980a91afa153c42385e709e226344f944f19fbe2bdc4e784f1161526362a788470bce26349618d13179a305237bcc0d25790d46096813115220d44a8c82e927dd0d46807812d026220dc52b8af30a9e211c2f38351106e27dc52192c31a1a2c2c62d86f718292a46807812d02622a441a88b0095234fb460d8a911a352c0641b8af31afa153c42385e713ee290c9618069161527de6358c2513ee2c72579c0e905d2279a513ccf31a26289c6364ae593e62c72568cb1f15ee117c5804abd90fe42b46844ab78d2a3f42548cb111507467c62f49278be223c45f2892694ef4e8c86482b094db05fc7084a65839e0954a4c80250076082a0c2c1cf295208d43558679012a506c0c242fb9f920bec7c84a578a5e14b44f14a2788da3322509ca7f059e30924ecc53113b24c8c9bf8b8293b32ccc17489d884d709ac5f482dd18bd09ae5138a7704d6284a52ac627097d29269bc83211a1244ec4f14a43945629e4535912714e527de089833b0dee27dc6874a2f94260b44539457f8afe49b2511cfab202128865118a211e4a543a41dc83b1501288e5108e1102fa386a510ce2f1e4a3c6a1d2c0b307491d363a68b1293a7295454848e991d2274a508c96916b928265408a17277e29624f9d1ed14fd279e4de89ce83ab586c0a7814d2a9218e449481d50585249eb0d86c30d5617ac5de9348820f13dc072810727291f1649387c49387183434249bf8a9e21144df875523ca2fb24dfcacd11ee2aea238c01721990f2e23b824d00e2176c23894070795267691287729327098c946498f8ef64c121a8c77706a1263650b8bcd15011b864df82e91599075ea4c81d70dc1250e23b8cf69283415c17b8fb68a97118464844718a9611c42ed93d8927f1a247f7493189a21c5c86b46e1829e160a163c2710dc20b1a493c46b15e524962308b6a923726749434193830e064a219c17b086503460c180d081c3078407040b186d202c2489c4a32a012436ac68e56905f288c41745c183021702140c2930501157e2c3893e83f707ec88b41d78e82075a25ed5f7097906ae0d5855e855f069c15741c7884e071a2c0c5812601242e1a69568920b06044a049038182002449348fd8e824c3a47bd26f243523b657180e9196522c637988b091b722748fd88a6919b03a45f148cb8dd222c245fc531233122c62988b23272d22b625b90cb096e11b442388172485229629889310fdd228e8cf8a2a91371bec9a38a6a912b0b0453044a980de039406f84a923b5220e34195c890e30b8452c47998f3228fa436c35b276d1c3e92392e88a7f060c70d44f989f601bc2349240874b0e9c27c853f01da1c3c1d2927890d704bc49647f785d231e23a7c74f0fed219e072806f231d217e03784751ca5216e02b90e08f3332c408087988f671ecc53f48598a82533c48583d32289213e1748c86909b1a0cb1e84468f6314dc08987b0907f02cc558453d8a7a27ca405c80b147520ee4e982c114b920be417909c902b0ba456f480b85d232aa3d6c7ad147d1d9e3b38cb2900f2a24a258b2c8fef1fdca328c0090072b841a08bfe8fef23343fb472fa32e1cba3ffc06f15d51fde9b98ab08fc74534923865524d11f6e37989e28f6f1edc53c47c58c4e28ba3e1c46311d91f0619b833915791ef61718a7e8f6f27341608a568f67296c16089d08f57039445247a78d4e2ef23ccc2e9147d1e4644d92052ba91e3e0598c568edb04cc17194968ecf2b8c1608c8a8e6b21344e0472f8a6a56ea38acdfd1be6060c6f8471380da01c45264711a3fe27a2381d4b316ad19ee276867a8ddf02849ce46d78aca1b5a375c5a30412194236bc56f0ca11abe016891a8d5b080432e467ba06238e41e190248b93165c2e44665802a4c4a21dc43b013d197604b91e88b93479c2e4439f981a030a0a5c39f02963d5a329c46d1671193e2378cec8c731b6caa1415382a63f440d18e2486ab01cc1aa8e248c6f06a41f580372a8917060f485c08c6b1814a5f46339d060794736462d8b0e3154303929e8b93540c3b5435586aa3f3a2e2c3b90929170643887bb0de116e602988ac8ac700dc5c9439f82960e7c7854561a1a617143b386848abf00d4aa2455d88ea2632232c7ab256e05fc70543d987b211940bf8f2a8a3f3cbc0f48fa28a332d2403789de89db13b481383c51c6d13b61de83bf1c751326234846d169d102e205903a898b382c71e81e91c3d123e1408f1d05063a92140c28105323b22232c18d07b10f561ea90328867233c77d82e51479103e7cc8f2703d240721f6c3ed1d59102e79581e91f3d0fb61f68183031e382a1ffce6303d239b21f6cf2b1c7606047b443d99ed2066477843d59f3a07a479443c187864f721ddd0d325cd0e7e0c08e2486ab031c73a433f8216042427343058a8e4d82158c0f5025101ce0398e39019237e213ec30f0dca09f2157c03729190ab699884cf27b50aae06181af21fd098626b85270ed50946122896a845f135c29542059ede3d942528eb083f748441ee92a683ef1814a5341af80b2030a0d6c127026d06866e08dab094a35220cec7d322b9064e894961e82a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eea4dfc0e91079268641e8a03025a26824c9c0111742004441e88a317c5263e41e892781d22e7246dc8db00fa0b54493493f85a22e72493c2e91729236e5c5883d01d20b3c5ca41078076447485289fe802324fc00881071376229e1748aa8820f24fc008898f117220f4a9381310dd201f450192f70e5a264c45f88a709e6470c55084b72a0a2a8a008ca0311b601f4098872d107a03a44c788b9002244340834011907a03a42989323173a20f407488db00fa04c449380e3003e00444c788b9095a169401e935921ae499436f90d8924f1cb44c788b9107a45e4083cbbb140201bc08348db907a14c449f898f117215241b48339026e236c49349af903642624d3ca0313434dfc554493f825a01f449f812b05c6280249fc12d127d264e41e8531131e22e4493c9272a4d22de1a988b7234d263e4c7807d107a5294501490b92162a6a4c7c4a306d2356246ec52d11ba4e52485c2d11551237642385e72586280a41ec83d11ba242a4c6d0f711a9242e41e890b00fa04cc1708a00927f0b8403e490b826a20f641e89fd0262242a493c6e92311242e03e82e317b11eae18e87aa9213295c99148e98a62553221ac46109ee10d487848dd85c64c2a45cc8b9179e4c2c45c8bcf0266237245dca570a9d22e645d807d117204b455248bb917623764fd82ef17a522ee45c812b154922e60748bd291474dfc501455d84821574311488b83e207947cf87251f4921e635081e303e23f021f1c3d307c6139a40ed24f103a3d340f58f08903b079c0f98fc08fff118c22e8c768fdb39640c08f7c8eb73dec0c08e548e531a2434590728dc331f480190850d3641ea332c6651fd63fd43458ff68ccb199434a868f1ff9199649f8fec8c4741bc349869920fd1576348869b20e9143e56a80e9190d13c60f58e608757222c90e438d84260844640434d84925322083c4f70a62041c14a829d117d0d1e27b93b885030a0414a827f1d450b1e3ad948084c711d47f9425f825a273a0c2c50f29b905de1c6825e81f3349c1608cf4817304d40bb812d01720eac58e40b9817204b40bb83ab162102e60bb83ab01f204b40c280a915ee12dc42385e704c604c44e784f7251a2c7c39684f101722b3444f86e913fe251205cc0f9069a098c0988177025a0eac57b84b7108e179c278846d139e242499d928d01720d1c2468ad10ffe440432a8665283620720c2c0f9131e0eac096817716222c5c23b8131139e13dc8078acd0152295457b4177830a05dc1d58d1a84bf1574666846919cd095605294f283ab0294aee418581f24c1412f877b02ee0eac68e834d030a039416381d518be0c84a7c87ea83ab0eac07c9305069a09544d189a1020202a46748347199e01bc23480b9091a44040ea808881730d349c4826f04da095433c881d250602e405f817314c90d1e1a6938904de140486b42c79a12463c172806500de2dd48b085f5199d097e0bb81850756403c62f93791a121fb41728b74830b05dc1d5813114e505de1d580f902ee061412f82c718d64c8c29780a919e10b1e4d78751068e095498281cf27121dec13782e50dc22e0212fc185075605dc07c8d270e3a0d3c4c98d21212e211487b806919e2403c63581131a16425468280ad2a7d06161d58177026229fa0bbc18504be0eac07c86230e52098c0bb834d0a6204049ca884521ee211c2f392c305ca27640b390d110f2228c991895b2676029405088a1058e567a451c0e518da044c685811b29b6341a43cc53118b64c8c51341778e52188c0c283ab01f20d1c9a7872b271209bc13681cf11fa098c2989395108e179c96188790c42082c05280a12a9227fc4cc817705ca053c5b841d5a676029405088a1114607544ff48a3814a2514a9589270b4a2372311c25f0c451ca612f88a2830b097c29883ab11460614098940e830b098c07c812d068e4c0c098933b26a2073c39f81850dc3059ca548efd0d56053c9904185a71209b40e789e9030a4b2c0b880a5014232844a2462386d216d212fc62301f2264c1d580690dc2403c3f6825f09ee11dc17287288fdb242c07c4729966629545af46e18c460eac03480f9132614c49ca88470bce13dc80792c31a1a292462d4623875603e44c9813114f211dc29c8847232e403c5158321270602a452c43ab8756188c09895868c470eac098812d01d2539a1d5c12d075602a409889a6875704c407486e1131a02a417480f9025a04c407484f525b6211c424884105e6465c42291ad238614c4153836911d2271445c88bb0e5a1c3493a929b0dea1d2c394874704fe16bc2c3862307561fb24c6c12d026202a44c689a785d254624c6c13101d2403c370c12d26fe1b82485c34f0e3a4344485951f0dbe134c25948a3931e03e609a80f881bf1bec06f89a686a3118457f426b9c36065c77c40f9825a03e4098898d06a2228c60d8d1b1622467c13548a3826226341a888a301f213dc57292db0a6221144df90f7184e2c7c9078c6c86a304c44c693f101f204c44c6835115ca14c44f389f3059e2aea4f9c4f725b6038c1678c270e5a21e4310825526a2073c39f820b2a8627fa4f3c9cf01c62822451c8a314fd03e64c680f91836346c588900f150503e6098898d142604c44c6900f0a62228c27b80f925b6211442390f7232e279c55d8bed0226520468591b702360cb460786e904aa) (ReplayFast.packedGroup 6 0x7c18380ab01a601bc0468e59069a26c2069c0210012008c41585171301023600f80ab019e0c1c23a806f011902ae01181330e7623aa046c01f0012008c01081330026006c4158085019e15e42b58e531c8611ec3a286491cb9007e0048023004204cc009801b105602142b58573019e17dc00f857d0dfa0dfc8438e5f20d6412c1e1897d1302260c2ee8329049e004412990048043008c0048021011a120c3d3408d804215ac2bc80ab0c91008601188df019e023401095a6811b007c1b480cf0efa008c46f857d0ad61bf40048b91011a034c4be89811306189c28b9193208a0c744a440d38046237c067801f06d21df4046837f2326034c4d8899b1356175c1c38467107a4182069c01f06fe034c18e80eb0c4e47748148387133103ae2be856b0dfa0dfc4ca83071761034e4a9895b0c022532046c56b004600245c8801f0afa1bf44c580d31312261c4bb85d7207e0c748c9894a803f023400f8972811b023400fc0cf004602e42bc856b0c96237c00f408d811a0bfc4b740cf8fca008a046c02300121c2404680ab10f2257a055c0230af215ac26188de811b1034046802110f202aa010c56b0af21924011800906fe004c1c180212bde11fc85f8b91177a087c11595a9036a4462055c96f12c62574300896a811b008c004881109062ef432a808d01561de44b7896312ea257494d882d09dd02ae04680090046120c206857d0ad61bf41bf857920d641f4208908b0ca202e4975408d84f6008e0048383019e008c075808d12e625bc4b1895f0de624044ae9239019e02344b9896f12c61bcc075895f0afa15ac37e85790c921e148e6896a811b4b6401180eb011a1604055898901d223fa055c08d0046033c0048679070648e4055857d0ad61bf43f9877f023626644808980811b008c04689a901d2241c0958436811b033c3c2856b0afa1bf404692d9049e4012069c7db131102361c68241019e1e142b580eb0af21924055802304a215f437e8477268a214442587a511020acc0ef825305f2189c92e91fd0d463f0432a860b1902072410b80ad0fae3e0404680d285f326241768916856711dc008892f115a215c8458725131102ae07580cf0afa15ac37e837f002600844cd82b30f0a26ac12787e705f2094c05542f993620bb449042b381d6262c4cd802300120e0c91c898325b2240208dc02304a213d45de84510a9a211c8cb889105ae046c480894d229a24f208dc949229a24ea075c11b0af215ac26180ea84a314b4298899a81d74b6406787850afa15ac37e908b002615ac054801104a240141c68fc303d205647a84023819e15f42b586fd1346269401180eb0566267c3c282f90152422c314801085f3033c4b382b3133e093c4d180230afa15ac37e8785200a15e4103864a8567046c075c2f90b0226144d18023134a033c2be856b0dfa15e44cf86490f0a4732067c0cf01d6268c01180b90afa15ac37e80090af215cc43c811b0c96511c23c94ba81d7269405c80110c5218bc4cf811b1309033e05c85790ad60e0432580eb00220acc3bd80cf125e228a067c5790ad6192c2be86fd0012511c2288479019e225a1a6c5d70a2d0c1e29d89a8819f18a44d689a9132a25f4386891d0a764b3c2538655108e214464091970f4a02b45f581f1019d0ace05c85790ad60e0432580eb0022002443c9447060e114423c82b30c5226a44ca8953259e1ccc191872f108d0ace29882b3135226544a9853b259e1ccc87142b3869a2664159895a869b14c427a854d108e465c3f7834d129122963928ffe914715f42b586fd112f4b6484543818172004c010811b015503ae1c0899b1362002408d898b01d612044eb898281d703ac0044381870226dc4cd852d136202e400485790ad6192c4d58879288e11e44c192d9112d0e064cd8381135602e42bc856b0c9614b44d880110012092423b92cf1096220443c944708f2260c9118655190202b44a148798172007a1c0c7510172004c0108381015520f62ac90668fcb0024384c48301d50be617c89a2870300241c08aa7136d1a861de8e48883307cc78d43cba01e0042159c4eb11490946124825084d321e43508f9103d640020faca570aa1046e004847d01d719e45de40e5a93e126c2a2873d290901f6298935a80230394008807d01d604ac50240eb80fa04ac0728a0101ca03ac16889ee81d70394501807d107a42bc9bf89f080fb039441e811b079601f438e914d0caa03ac1348399026207d2134c131137503ae1e5811b00fa1c74075883c80fb106441e890b172a046c1e588a300fa0cd44aa8bcb01da15240718bc3096e211487b87e52c460b4c05689d506b6537c4368683262e1c243c2826904b642dc15948a381ca04c45004419937e242a1e5c83d0796269c54e43cb907a0f2c20c8a0326fe467c5ca4419927e2e1a1e5c3cb107a249c079811b140604c403e883d117a547ca8a43cb81ca20f450088a313e107d60fa89f886af03cc98f411b8022046a1a7d34322ee4b4a072c0e500220ba45f1411b955a233441e40e581ca236c41e8357215e046c24d90eb24e601a4453411b907a237445c40e585c201f4072812d131e2a72072c8db05c201f44c9883d09ee280c96d8849101e211487b89a101ca342c08989bf023602b45ef883d140614c438e834f0a922f2c5ee953f0832308c20189d50796)) (q (ReplayFast.packedGroup 6 0x175c2fd91150c0126c622689ad899e156a4d5c09500b600924d4ca15059e047a4d3cd2f1a5a14aa4d2cd971b3214aa3f2c5bd0fc9114e22990648ff330dc61980e9158110e621c8616886710cc15947bf8f7e1fe242dc10f00a2216a2b1c56302191d0e3728742934714b43b94191832238aa4d0cb2705a22d0a4ccd459094249aa4cacf4320fa0a9477049938c8652ac33748ef931e23bc4ca854b181a264a2a5c9790a95265645b8c83181a25e21c4c53b0711264e23b8c84931f11b423788b692f311dc2318c8e918b1c0485a949f0dba253245ac2cb05c62aea181c7330a620c0a459c0e914d50e0e1c189e2915344ac2d08650904f03a462d47b781d231aa3a5c6130ca11a7606c80248ccb1ba4a938fde8c4718640ee455d8b46192a29acfff1fe21a547fc451b8cca157434b8622898f508421444c18b160ef42d788c484cb16043664121ac26194208fc11f139a25e40968a3a823f047c45b8135131d047e08a8265023e29f453d80b9065629e49bf82d12a221bd45148a15108a460c53791be823f29ec0908a29023e14d426041218a3628ec9ff8a7b023e14d428d8a3b0d3a273419c8327294a1bec45b917b2316227445484c721ee1fec1a9812106de032480c44c18e5a1a744e6851b1476130418e91970e961bec08f469d932a04bc45b451b94f6264c46d411f8ea2266445b88db026629ec5348a3b09fe29e43be812f139a1edc19c869d27b642ec45988b514be292c413918101662fec28d811e933f01740124999933229a44cf812b1611267e0748d0c933326644ca499b9a4203a458c49998262266465682e31a41266609581311332549c37485491336230c17191a1162d266ea9386e90e5a541479088be933315241908327025630d446180e315b9265653d898f132702e419591f914f1263e4bc8a3a918732144b48caa83bf077c461498b83be2ed24c4c1df2281123e0ef93a48703077c247434f83be0d3a083c1df020d07560ef838081cb077c072401183aa004212ac25500210eae0ef83aa930f4e2400841d783ae004205cc0b9002126160ef92d29307077c97146ef8dde00424c0c1df1b3919760ef865c92fb077ca3d497783be459a026c1df00991cee39d80108c7f18fc008497583be4e7a4b9d32d002125be0ef922892db077c88e496b83be48c24b3c1df238d258e0ef92ec8837077c20d495f83be4df2337c66f002125760ef8aaa8c9b077c326495b83be4ed20aac1df02a9254e0ef9440929b077ca4244bd83be12f24a5c1df25b925260ef911a9287077c900493f83be2f1249ec1df214924ee0ef9370925f077c93e492b83be4d62493c1df2a9d24860ef94fc923b077ca3e491783be51da489c1df2221242e9a680108b27164c0084907a8d6004247fc1df27a923ae0ef8b9691bf077c88348dd83be440a437c1df10dd09d60ef827484130824008414d829a00420acc1df02b107f60fe80108407080c0084207840e0042100c201002102a60548010814b029400841ff83fe00420fcc1f90021074e0e9801083a3074400840a18142004231ec63d0021095e12b80108c8b1914008465183be19420eec1df03b9053e0a780108c87190c008464b83be192a46dc135116d233e05c80110656001a45bcd152a8204c445b48cd8b3e13ba461c9f5046d22e65d58010916f328c1718d14914f0d4c30a88a586a6559a450c12b1141228e0998784914322840988adc914304cc1b48784912f292c63b887f85de334243ccd0310f2078c0f08d5c90f3361c0f38d5690af0fcc2438784907b279459482dd16e920b60748a9285b70b6c16c8a788e271c4c38847f38e4a40ea3f7c7f30fde3fd23f9c1e303e23ee2253c4a70fe607aca5b81168fe73e3c3928f888fdf07ac7c4419d8f8e06723f3d0331e5207bc7e747e58c3213ba004c009116d075600481d48fb7002446147a7801229da0ebc00903ad1e7e004896c8ddf002437745c980121722026c00900990c16004830485630024158473b80124d22397c00924cd1c2600492a48de70024671463f801218fa36bc00923811a8e004892a8cdf0024a4c40f5801203d227ec00909f918560048bda8a2b002428a46018012286a2fdc0092c9917de00491d88bbb0024b2845d780121e7a2c1c0090cdd160600495028afb00244504579801218522b9c009263515ae00491a68a7700248f3452d801246c21fcc00907f1145e00490d889df00242c1402580120092261c72d01bd12be0f194fe894f22947fa448f8ada581a21bc4371e8a079c7dc443783e607ac7814411a0da06347bb415188223cac0a88fd0882310440f681f31fe910467a281f11e2510060f18e06871b07ac7c24383960e0b0468443818dae10021bfd0b1095e30921a6cf311e9607c478c42cd859a0b9c5fe41cf839e0042183c3b90bf50bfe195832516890be62cf8cc28567233c77d8b4285031e1485e427b89ae13748ab426b922629aa129c26b031629b2105c20b053a0a0c80942518d061dea105cee7050a3b3a08dc87f215903ae6b08d630a55033e06980cf08b2118467340d388c611bc23b8cda819f33ec2368cdc81574724481408d84a60042011c77f1da50086140848e803f082c5db801080374d3c00840138012050c988400980120dfcad784b48013002401180210266004c00d882b010a15ac2b980cf0bee) (q (ReplayFast.packedGroup 6 0x3c02447cfb303ce3cfa438ce0703d6383a278c4f11ccd10de01981990981102e7de904303ce3d2200ec4370815003e00e800f15f51fae3f588e290d700f4a4f485b90b607ac0f38f3490b73bfc0f98fa8906315f490c802488ab115491d47eba6ba09a23f2c09f2742007a3dac87926ba0ab23d9c3532a6115d60978aea83ab02a40ea44c18d1e130208dc4a302350e9622e83a4813715d404d40fd81fa22923ccd43f01711e4605c890a8bf71b942fd478f828226aa3bcc1430fc91dc64a180b88eab0d4cb0d83f9062623f413784ee871f051436f84ee831307941c740db8312036a377c0a50ddd1ceeb0d873a88a70e1c22946f78f6a2352338cc43058230f2323c12f00261d5432383390e5a1dc437b86710f22073a3b8c2e30dee19c432383390afe04cc3b8872d064e0b2c1708a170f220d4c45c82571f961cfc125876d13d11dc6009812f0eab04cc2a487548edb095c0b3809b1dfa19bc0a7801e8def04bc09982e30ee2191c00986710266152418c86f70eab0b843d946f78fd61d5444e8285112119c6009813305c621c2323c13310d5004e097801289133c1470442ad9a060ab40f181eb1b350ab66c381e51b71026e2b8856504b64a12009c09b0cf20ab40998489080649dc2448a2510b6100c3388541272619e427184d500261afc35b81c70dee029c29593c10de61f6c37280d88027281c37b80a90026096caec8507a8a22eda04dc50705c6026a283c1330136141c09a82e91381141e04d82e90912191c09986f701360b8c09a825b146a02cc05486f50656028c28387011fae3a1c81b80cb28363902283c541093613fc25895f1260e253204dc133026a026c4968ade813704cc09a850701364a74659409b826604d437b86470e5a1de43b68c93147a1e3c05980a904b612241958e7f26f640e464e855707561f9c28586b70136506c418476d84b61db439687988ef3191c3968133026a1de43c7879985c229845d38a168f1f324c5d38bfc8ef31cb409986f704b604d43b68c93147a117463c80a906564dec8bb8c9c8edb1db4054477185c228aa3b6c339048a0ca49ab8fcb06a61e3c19c82452baa4d5c3fa898d1455191e09981350eda1e622e4cdf903d637d2283c6470a0e12243ba92a72b9a1bdc3b880a70b92159c1d0477189121dd432385070dee132c2a091690b9315fc33b825b0da21724369471180c60092383c945299e1c0237bc1350865180ea6b88988bf70c3c30d45dd8e02251228cc2b31aae10266b381f11ab90ace15981ed03e6366a159cdb903de361a0f4cb8d1a0636e40f48d5c84ab0fcc1f7923709c216e20eec8dd0a55075627f8254830301c4945414d83023fb2087c01329a6120c33c844d076a112c099810f03aa096c4d88779081218741d984e109c6053446e95b7105d053612d8143137620bcb1a8d79029a09c401241d583aa19e4241801313621de40ee41df8ad609142ee8469136a2a345b0932b16bd077609982b283ab120c33c8013026605ec4d887790865061e0c381d50c0638220eac1ef03e2382a0c3ce2d1c1e07b471e418183e63c42009c483044608440ef8181026a2ee433c821103be004c0c386f70bf6060424191010182088c113809b0372120c0a194ef03ba075438389bf0c01075609981d50a3117ee2a085fd2bde1494294894c83ab04cc40885490a3a1c0c0ea8f0d06720b045a141878302120c09986790422004c0ef80c1044602fc04d854902861b3c3b886130836273c0c381bd2a2e440428e851905821c420c0c483026619e4108801303be088c05f809b0286060436792c90c26106c3bc89cf037a21a4a8b81870ca216842b585dd08d213b41948b608bbb2d4c17789dc8ad72cdc2348b38830f100c32085dc8303004c33c86f7030e06040f681ef1332032c71e4181830e19e400985fb133219e410880130dee026c241842b0da21de42b581811c5a180e0f98e248ad73f540f98ffc830306043438143009e180c30281dd1fa60bfc15082870bd617c47ff8fc70ad6223a0c3c6790422077c00986f70bf610ac34381871c123c5c78d86b71e2a18140c5804e830f19e40ef80130dee17ec2158687139a382c7978187009e181479686b71e651bde09980350dee19724e6c1f11332032c70749998c261adc2cb82ad0ca117ee00981df0422088c33c85fb133227347788eef03e23bdc35b82ad0cba032c70249cd939a3d5c0f98f5f0d6e3d8a4e6c1ed03de3dac35b8f7093333d7477a81ed1ed117ee24186790422004c0ef80c1044602fc04d854902861744367841b139e06f44349517139a26642fd83bd21ba2a2a4e7c6130266273c96285a1181a19424e7c1430c0219724e6c5d1037a21a4a8b89990bf60e141de86011691266670280cb1ddd17ee2fd81c71eb117ee0f681c71ec90b262cb86508027004c05c85fa802726640e982110cf2120c0a189cd13761c6405f82270446050c24186790422074c4cc89cd1376029404d8143002615f416449cd876605ba4ddc66f09de17c4367416f8bd605ba4ccc1cf03a6077c1088223044e02fc33c89bb22d6120c36886cf0286155c052801100261bbc13889990a2a521c4a249bf876644d24ddc0b9136f04cc5e441df83be07f22fdc133105d077e24182110cf2026c2fd8223044e077c49f92a309aa2e240e041ff883607fa2fdc1430382) (ReplayFast.packedGroup 6 0xffc362801d03d20f5412d840d0f96029c051802511ae0bfc0d582e7294610c429483b685cf27cc095814704ba13b416f82e713e913b600486bf04ae052436483d5028e096c329842d966a0b8c33542ff87da433c1e281a313ad00264fc82ff13e603cc12b857f128a167c01086df085a003c0049108885b167c213949f0df90bfe4fe814984ae0844216814905fe1b143638630898b34a4a1742ff829210b410682110426095c34382ff0d9604741e042ff828e025c26289f8829327cc109825713f203cc35d842d041a084436c892b10d627cc12b82130422083421686bb0d7e27e407986d90d82051c12e825b07460fcc381859f132a05240c082ff09d905260a4818e8e07184c32882568db345ac04b81430c82029c3aa87110e3e23442e7830f09b6455a216c20d041e084c12b825b13de10b435d916b0c8227e436c8754885b27cc216949f0bb9180e54a8b8316862dd44ab8b68885b27e4109842d023a1b2c04b8147098b095c12e877f2b72469449f442d84ae096c107820d042627bc10889f30d8a1b1c21683e513664f4a216c40d0d0e527c21488dd085a48520efd12b22ae4b9a0c0cb4f08da2d220a3c25704ba096c0098981025e04cc91b8a13028e1b2435f86c5098a0fb48808211041a24ac087803d07e6077c0c087150c8e253c2348cc6898b004c2a484c50e6a01b41748b42898b004c2a48647107601b41748b82828f284c12d8257002604cc4c09237025e09748f18a1b0d82120ca14814707fe0fb430186472966331a1f6c4c510e207cc0f38e20828f286c36386c10026095c8f195e7241a284c12d8133130248dc12e820d1402289430186470e06051c1f64a259c8607cc72e4a1b93f2156c26884d329e2095c40e854104ae004c2ad84cb22563c8c3284a13903227e2504cc7f01662b520c0c451011215ac504818108ba31fa504cc7108b231ca502cb6308d22d5a287c50f1905246e48d80e92672326464149ef8cba27ba401c8031969280e6e38d6b03e637aa2e4ce811cd61724a0f8e7c90e71edc56743898286076c1c446619de607cc7bb46318c62198472e8e9d018e41e2330c1f31e8639a40638e108c6340e474480c71c8510b6874842d208e40e48248e891ee2181495f94a6885b1a1c50181f31e9e3cec7a18ef91cd23d44302858f0b6e10b43a2866110e618c2501cf4d0542422a1e0ca01140607cc72e8e9d1f02420c1e09068823b108c08e4a03a08e41048178f71283e390a500cf471e763be4708941f1e991d6e79b902303e6417a146c3250519051e0f98147041a1d6c0cd81831c31051e0f981e7028e00740cd8e2093fb207412b465384ba096c59f846108e6194c59d8a25166d147e28f840a93f71cf4187877f103927e612e825b05990cde19b83351531268659f85b515110b3616682df05c60b2c59542cd859a26824fbc46d01aa1e8442584b693eb329456f85b5190d063e7a38ef9031e3842147c28f08e64082329c653167d27ce12d825d086527c654282d1152927be4a9823e831b06340d18e0491db23b46544915a076245481449e9812e083c3b790bd127d279e2b490d6907f20fc5fa428d8656305a143c28d050e351c14f8d5a850f0a241438d4093c703c4077936d004927767e68e251fa224547ab49d9864e0c64516460d8c32183400f49d7951602cc5a5428d9b5235741468d4893ab004c08f487780a2009213cc4a10a55055610193df1972080c473803b027e09e40aa81eb1a06083404b82110e210556473935d02aa126c0b691151bae378469b8d4d0786040c523427982aa126c0b691151b5634c45928db30786291a0aad35d02aa149c24f84a109ae136474f82790076229a0aac13f0a4e00ec0aa95a1062e0c4c106809704361c420aac1551a06080c01d849b02da445443b893b1bcd21de10181eb13a90556101803b027e083404b88770422159c0aa871093ab080c01d849b02da445449d81a08313161c2d98188939f273c34b869b1bb1273e6c886951b35273624d9211284202a2447c377111e1dea4dfc49b07460ab20b6c16d284226fa4e4c375289126fe24d816d01524842496c9bf1bd51ed60d489128c3f028401245738ae6092c1268c9a8ae72cf41278b6e82db1354265816d11ce080c9ef83f482db24b40b687b5017105b69ae803b027e149c292849f09aa132c4e483f51a8616742b981a9129207f430f8cb90942135c4e68095004a08cc0b6882e939b028438849c9925a132c54f87b5027e00ec25080a1004a01e4abc84328f6b07043da492d827e128426580a9007650fc4a4859d2af224b24dfc1f11b4926ee4f48b7500d22a52459ca67116627224d5c375000d12266b58d6d0a55100624481ed080126666b581ed1b4910062008e088e434d7439089449287340c0f18d908db31c7c36c85ce8e43256c05c44c78b76131a289c1a30a25123e1ba80b91286251443c8d550b3e454c4949157091d143634d868f0a1a3f540f38f1685730ae4390430b8616455a135d34704d52636053892c92870dd400f492d81460092485c3c312b200b49e6417788a2033c86f817691fb482445b846f16b523561da80bf08912296309864a9133109418048918b72020a447c54911b5216e49f852a8e23136426a84a10e2113c675c852a881f216c20743ff9cce0ffc0f984f087ab0f5444781eb03e6)))) (q (q (ReplayFast.packedGroup 6 0x182c4bc803713f61954133839b07720f7c81d84af12d740a42c5809301b610340a342bb92f204fc4fa8a130c6e21dc02880371fa627ec6dc8dbd034e0abcaa2850901de0f5cad584e7045a0aec80e83111f2a0db4596463793ea284c7d08979006e3f4c4fd8e83011e58e47b581a72a8a18dc1dc83df207640a42c5943510ba1f4c4b59436942725e40fe8979006e27d47e9891d207616bc50981a71ed6286c7418a27208a162442e87c7178e4dd2513c979006e24ea50dc9791c2e1f44421858912764112509d40512f128460d8895293eb27ec4bc89f5036206cc0d28e3d20763dac02389fd288a1f3c3cb8a1120520f0ca448eda942350844bc49fd840625e24fac9f512f127ee4bc817b13ea3f4c0cf903b13f349c44bc49f592a2102c1014479806a197428f895d061e4724a76941b08f24e124f9c52b061e147a4f7c223003d275e2289506939f108c4ddc03d130926cea2287cf0f2e182c023807508ba11d402749a1819640ca4cfc0c51d051c4e389823c932b040c76d49799e5a0a6476d4953881625461ba9046929f16641c74927864e1bec81b4921893e21e40a1861309dd19a69d88fd883cf35ac0f38dc68993112c4a88446830313240c0847316b518ce3bf88e28a7318cc73a437d80122dd45bd847706ea090405c8b810a7214c4423884b232e22041be9491166619543348b830e5a3a8246dd45112da40fc14e8ed8809b1664026838f0625235e07885b90219234628c8d690a3d03e607c8b20918b3d3c0f990889187187429548a78a064e6c27e4877806a025443b4897a16a1c02447c12b12f5222e1718b1c90d721ac84290830d1a3fea2eac5470baa04a2438c03b012e2482435ceed20021a2434b900290b73ba477586891dc920e675f82971d8920b62b6857b0c920b9a3ffc4d125f11f9e76a8eb11db2507c76d47a3884600f44954779812e14ac96a87a28ee3167c452475798522c8238fc5450a551c5683c90730d2e3fca350c6a11c8e41341e190508d431a8472283c5209d1a861df86a08e2724d442d470f812e257435886310f011c2e6f28c191b2e1a246cf47039a6e07c469846fd9bc207c46d946d99bae07c46d546cb9f0e07ac7e7469b83e207ac75941178d36045a363c1e31c410aae04a82aa8d833adc0f18ec28d77194c3f781f103d61a547c346538ca61a6455b4653a0621a5c7e744af9fa640ec3489042894f129c34d888b095e1fca08bc1170ca63ffa34dc11703e2078c7df465383d63e3a28ed35d048d123e34a869b1fa5091e4a293b3128a0dd4123848e81230244a118463116d131628e80e3169d123e05c83750a3235a4247851f061e253429581db026204b409a8373128a1b7c32e8187098a16641c787790b8606e411e843b029a19ac8bc865300da1c2c24c466ba1d22512262c945026a02e41ba85191ad2123c28f830f129a19740c38131025a0544a928513098a194e38989d301d214722bed16b061e455a0a2c14504da15f4453434d869a563a318c73d127d0d361a681f303de3f5a278cfdb09e21a5c346905a89e313c482c45bb806e16ea21ec5430879180e30380da831b4fa40cc818c8a97152c4bc88b684bb097465345119cb60a7470144f18d2241720c2c7570a220612262d1790e011266a8c8a5901d227121a8c53b0ee50ace004878484ab4724158899f0609091e36f80a912da4ecc6b48519003e147c187894d25aa0534932857f0e5e16640a88499048e53ac1de825517120c3c18482b30ee613442588700856725b411281bb0eba0acc8bb870085672d2c2318b5084ab4b545c482b304aa04b446d80e306a109563c181330aae225c12a931d1351126636f80a912da4ecc2bf8d690a32007c28f92650e5e166418792d517120c24367867704560894387801303761d7424c81310e0226ec86b910f27e912664d082e30c050ace28d89cf1712436a123c2410566007c6b4851f048e04d40968349049222dc26280e306ee13c420e840306a20532123c2410566007c6b4851f0ca618c424c873d25aa2e240a6866b116e091c4bc466b84820acc32986311ad2007c28f84990e7a4b540a68b89048a152a24cc24504820acc00f8d690a3e194c3188249116e038c24c8adc8ca704cc1248245101518c612484c48a3f025c276c8dd10b5131612184c512c62dec09a812d105a22da262c241003e19740c380cb029a070c120801f0cba061c12284c5056635a404b84ed0bda17cc026852b11ba10e43f2838908fe230c00f8d690a56187404b8771111d13b6122824312c62dec09a8a10898b12545e8813300de047a218c43103de07c47974499825e1e0400381f12b11102607a86a285670acc2044431a08607b47a4440fa7f6249a205c00910710ede6e68dd10d12373a17fc297050a3f12173c13f0286007a0a6c7e7029a07c40f68f3e859b1ffc648847518e5096e3ed84990049095ea3480828013002412d943f04ad09760748ae083571f6c9d3414986b6560a0a3c03b1309003e205851f03d607cc783400984ba096c1668009028e097400783610efd003e0a4825700121afc12d86b3001e08fc12e8953081e051c0d584c513e607a4462894483570b9c188400f84ae06ac007825d028e052400486bf042a2514010910905cf27ec18a41ab93e6095c0a480090d921afc2bf80f3042e08540b8812b081e) (q (ReplayFast.packedGroup 6 0x7c33b817b0ea21a1c014809f0442067c0008fd51d0a06ec36180c9206900060bd86870c0a058c73a8e631cd607bc2db94bf0cbe00040d7c7bf10e9058e0bd868702c63d5c0648f670d8606ea0cfd0491d123dc40b1c04b0c69027e00482e70cee027c132876e813f19dc004801f05ce04643bb81630a5218743b992270a761c5c2f886cf083a027ca698137115e225c2d541638eee19dc004823d02d2574c00f809705ce04640ad87390e7a24fc0528025056204dc13b94ec82b715141178772808b38e481a8f67008a3f3a08cc7752bbe04160998135105d02be2a495cd0266004c024c2ef015d00de358938a8053067c08c80291fa6058c74180c51c7a00dc8218979009240ec0ad90470d6204141218249048a258c0d38f6b1c2e1f4442181af092a32141dc89690bc906be4bc80291fa6058c74180c51c7a041401b90430232056c82386b112c6069c7b582490486012481d840d084640a42c580930772487c3c1419f806e410c08c815b208e1ac40828db901523f743c04163806e410c0ad8119208e1ac49c5843f015a04140148fd31b7236f40548249048a22dc64883991142047c96a84350ebe32ba0adc9d7023304140148fd305ce00dc8218db91b7a40cc06480cb1d0638f404a80350466407408c8133025e4af456390d32836141411586810886111433c8683003e06d481d83ef091e16a42fb8aca823300a47e99033020a0464124824f08ee11bc0548c82823300dc82180291fa640cc0648e83046600a47e99033208e032474182e7019638f443b8051020a00dc8218db91b7a40741b681190d5640ec0cf867928520a3c08a91c9045608c41dc801f1ed60aa42d9855322261f343e887f110860d0c2f282f310de129a08cc54b088614ac3af8780820b00a47e98037208602e412481050456007c01d8147012a04b408c9033019638f4a0d8443098d046601b9043087e0254098812d208e506c3588e3d132a047a082c0291fa602e41248243026200dc8218db91b7a3a0c06280c91c7a40cc01a8135025a25748238edb0e561ac43af8373023e22dc80e81050c122c645be8d25068201a450a865d2a6100a64a881af1ed600dc82182131f42046471e8047031627f42058979036600ec81d81630b66261474190fb1db61f3c01481030f2e01d41dc83c302b5058e08c8e3d035e3dac01b9043081a087c7418915018e108c819413b8266047a08cc037208604ec82389fd039240cc01b904304263e840d78f6b1b6e36ec205821d043e05ec0d881b7203a3a0c796903b0552012c047858d0b66058c3e787d10f36210c133846308ea02d41bd85e302321fcc3938723106a411444e8749055e1df43418c10855f00d499d82bf221e1b7c3be867f2a3e44942d284e300a60fbc0424267a07616347b5901d055200dc82193dd1d2228541de87f326760afc81490450b4a1b7c33f877c839301940d78f6b048200dc8218451043e27f42ac80d51d06102c48b87a10f4a06c481d884b110e3cb434f93dd27fa22da0d7c0370432410a09dc6b3208d00de4bc813b035e00dc0d28952835f3dac0d780379fa604ec01b903312f2195406480cb048a00ec7418e3d012a051c028891d05761b3c4778133025e0e7c95e41af835e38f401b903313f6031c74182111db63e840148103136506be09d8a1112f1056e88b9028827700dc819897904063f4c09d80c91d0504ee4bc82031fa607f47d0860b006e40cc349803b13f6195409d8e3d02b640ec36785af035e069c7b5819d22e61f7c42e88551afe42ac171845d0bc906beab780a9026623f20adc979036a27e209dc97904063f4c4d0803792f227d47e980371c7a031474182af02b63dac0d4822d207640741b6813b03fa35fc7d087e10fbe182c43087d30b12072482282f31f2a059c63d413b92f20abc0ad8f6b035240ec01b8e3d13ea3f4c0628e8313f6051c4e7840d205225642c583c30275056e01b8e3d13ea3f4c0628e8312f2056c0a389cf081a514448a415b93ea3f4c01b8e3d02b625e401d80c51d06099c228813f0caa07f421e81af03261a1ca8381ad13c602a449c41af806e38f44fa8fd3018a3a0c21e897903fa3e84305826708a227ec127804f0856541c04a8127035e06b405490cf091910f64fa815b0caa25e40fe8236855f00dc71e89f51fa60abc7b5961f0f9220044bc8edb0076055c7289121207640a48a49044855f25e4a1f897900762e4c82282af04ce27ec05489ff1db6394459e84a520510abe01b8e3d13ea3f4c0628e83045a0db480e4267826202e401b8e3d13f625e4096904704ce0abc04a89cf028e2654814840d023e1b0c23e903b0186010448542af817227d4a5c426793ea3f4c01b899f1c7900de4fa8fd312f200dc13380b9123a40ec21e8e8302620abc50d8f6a887b19544bc82bb04cd0e6e2c58092857702e401b8095028e0aec606812d28350aee09892bc84cf25e401b89f51fa627ec32a8a131f4218dc15d8f6b0b6e099c0da903b095e0e6c95e88af2052162c21e819d0fbe21746bf82e30bbd10f64bc813f13ea284c31b8877006e0e6c95e80ef0caa0aec04a8db91b7a051c099895d208e04ac085941b087a08dc23e87690f010e6e4fa865512f2099c0da84af20760aec7b586371fa6284c7d0860b13f60ee41ef896a84cf0aec7b5863700a227d47e98a131f42) (ReplayFast.packedGroup 6 0x2e4186837111c5077603481a305b606ee04980b90e8206ec40e830f1da506ee4978944834701a4096809303ba06ec1a4806901720c5412381a31f1a22920d1c069012607741bb8315042602e4106813104ee34d450192d5129a068c1f9923700ae0fbc887813100d209dc20680930506097c15d428381720f64462834b1e9a3d0c3458282869707cc2089083086e41a212fc13100d2097c1be41a3826201a404980b90112094c50082bb03462892123c06901264cd40eec373048e0c4a0ddc259017206ec1bb822111c507260e481dd0a550d0673281f31d250b6e99a8068834701bc262415382a61fbc0d182ae820f041c014428385b6285213bc34b217a560c109837684bf20f407182dd1509024e0498798841724b46e341459b4e372c0f88dec820f410434490488127024c1a4810681274c240498107826a01a2049c0b912da4d741ba80930622070475e820b03e2041c80582831db9041e05c8107025a04d41a840938172041c4b6935d129216142b494512842051401d8375027e09dc12f809312560d0a08bc29d022d024e1368687025a04d40bd80b9081a028c3008351004a36841a0817122c221dc1b4809301923b1414a8fd681273a6474783bd01250da67bf8f6f03e23d8212fc131025a04d405c88eb06a20da49f9837b231a26f412f437b91660ba4585436981c64fca1a8cfdf01c62af21a0c1170bf60d043bc90771fe207c481b43419bd2368c0f88dc284ef04d43bd814580760dd405c8545026a1ddc39e83150382025c47d94bd025a04c4aa49451127a09dc32a87630d0605148f8895d06a20d0445b92cd023e46346724341868214d434c90808683118c23b834086a326a417f8fdf049243b4071834199fe1bd467e42ff8a6a41c434b907684ef04c40ad95e1083a146c4d44069817201a416482ff04ee09d479988e31fb245ac18fc1ef005109de05c827705ff01a405c89ab05930cac18f8c6080d302e4034837504ea09de9ae894912da159c4c5834284eb091c0104069919e01a4098812d0f522742034c2c905fe03a4635837306ea02e418f80690e4200a41a08277007650fc13a815902ce25bc0a3823485ff001c16480b9063e1eda164c2c905fe04b405c8acf063e00a40038375007609dc0ac893b12de0d0e08b829d051d0bfe16480b905fe0c7c1a0c0b906120dd46e58dc70a3e2072184c8d1003d0b2616482ff825a2b3a164c0b9063e001c28e935d00410aee1b489e50b6a26e2147c28f00523ad40f28ebe855f0abc3638e2c855f07ac0f88e1c851f1a6c36042898352237a13ec1f1083109de01d81590ace24ec4c5811705fe07941428f9284cf0bac1698a0e84cb0d6418a4233885a201a117c1330f05079e212801e83bb359424441c983ce340a0d7d007035e3a9c1448f1e835f0a7c765419f856a00820bec299052a3ca20b1c2f7055224da0aec8e322d606d40d7819f266e4f840ae87210d5a28840e4859f05160c2418781630d5208f421d817d0a550606097866682c7238c495803d02c60fcc2b581810c8e28120e4c8e30c26057432841b591c6184c0ae82c882c7058c81c41af91c6088c0ae865d0cd20574471865d044606bc1498f1a835f07b470880c51cd1067e471815d033e1ae40d7865d037906be0ae88e30c263b4c0b386510ad223aa0cfc8e30c263b4c9dd819f044a1b4c4a78944833f238c0ae874b0cba414a0aec64511c645ac21093e102ba190431d8143084a067a0aec64511c64f840be857d02b9067e9dd85f682fb26646e341638dda3fca0aec8ff1da504664928b76816f027c05b83bf1c46078c71740b79fd2078c7d7409f9fe6078c7db40418a5a1dfa017d3e51fa205f4795400180021d4434380290cee002400f809f008206d40b1822702322b1c0a580b7005e3cbc7058605298900be343815d1c7e37fc30285b7005e06bc32f415d808e1bc43dd87c7288a0574154901e816f052c3438f711eda3bc470a86050de202dc3dd88530cc6197c08884590d863d9a0b1c751047a1d847ec8f331ee205f40cf411982320024173801f012e027c0e78041000206d40e487390a52074c05c8677128a0084374827d002e0774054812b018617f4861818102c50776232875d0a2a11c20e4c71d06c2568a022d0350c0a01120dac11900120b9c00f809f00821ce405c80970442088c05282b1026e225c4a240418cee002400f809f03a602e417381190152010436781b5039204dc05480a50cee151497384fd035653b44a2859921d214ec96f94f4839315148a792e6836b2e644a24041813e0024052801f012e0b9c33b87510d0e00a40da84d70942371c6c38dbf0ee6009436182210082393431a8d72836b027c00480a9003e074c2a281b5004e4b9a0dac5450012007c04f80a9014a046405c81370bba53d4240877882c7274c0fa8a57108e465c48d8b81272e2cca04fc009003e025c0008545128a1464318809f02c60d6c0ee41638cee025c31895e10012151411e911f0ee6134427295ab1302281c3bc92510d9d027e33b8009003e025c3188519128a089c3b988f10d9e19dc04b8631044e151496a843b02b500062a2867700120b9c00f80970002088c11381630a3218c40da88c3013d06d628c801f012e0b9c36781bd08f221da0b1c009003e089c11182e70cee074c0dd809f8be216041a840018012))) (q (ReplayFast.packedGroup 6 0x1bc1a2884e81f3004c2a48647064e03e20b7c0690052144403789d90e6903fe16d848301fe1adc35289b102de02fc953855b09a615fc33586ee85b708240b7c48301fe1adc2cb80130ca226b495140ff81fe002496440ff8d4e1afc0b795170906004c0e380ff021e0b6c37586110c1e132207fc557090605bc09781330d4e10ec223852510221afc104842f076a190c2a0843d087e1104273805901fe035c01044418dc6008221fc0110e12139a21ec2090c861bfc4a2443b902205bc35f8209085e0ed41d9866f088213542a0828b0a5510be0348141278221a4488864712450ed60348209090605bca8b8049038e19ec35386bf089a112c1da8529085e050469593c110d2243c48f831d122110be27182090c8610bc3774437871e0362217d123128905be2418035086e1a9c0b78133010905be21b86a7085e190c00986ad0876204490383ad172217f4028812f0a5204cc91b91cf087a01a4353816f01364ecc2558366887b190c31e838f004110be01a8013085e2614903443b8026082437588f5085d10de21b8643105610ba042c085257a0ed4226443789064a9c0098b91085e081c964442f802604cc43d442da842007a0dac6b70369104617386dd08021b542bc86d0880301a43bf4339a842100421380090026007c04b8339127d10060348427083e108c01e8a7108021354250849b139a14640f48143012e25142058025217201ec9d54401884e107c2959421001235a21ecc0690f590ea6217849086fb00241804329865200a216dc2db06e70fcc0244081810201221b8c40301c74b1c02440b18ffa1af433d40afa9de14cc2e1859d09dd012621680b1009202bc216813306fa04ac5618aeb09ea2bb418e80e315d2232ca9340e382660df4024812b15d613d40578ac3085a0c74458404986e60124071837d01d23342071c04906e61002024c0e3075201241b840e380920df4074842d075201241be80e319ae22f4122824b01522d4c65e9125096e4ca460143a980920df405780e918850dc61be80e919ae10b4198804906fa4d4c526404980261524057867101c620441b880130a92045421683a90ba632f40998048875310b466b81330821038e1d4843b19b102be21682e3015e10dc57540af87b210b417180af06fa10fc45680e319791006099811f05d233421ecc42d07b20dcc099887f023d0f661d495f307b102be057842d087a0f2c200443f885a0b8c66b443d86e60ea421e40af86e60ea4057843d87963352057c43f087a004c2a483a9015e2bbc1608cbe815f02bc216443f87520f2c66c443d875210b44b9873d05c633621bdc0ad05610dd605087e486e710b4165842d06ea0dec559812b06e50dee21682cb06f60dd4505813306fa03a4601437b885a0dd41bd82d518050dee177842c86eb0dd421e837d07520dec57780e919b10dee1ba83a9085a04ac1bd443d86ea0ea41ecc13314a20ba466c4375885a0b8c1ec857506ea2baa1ecc43d02660f6221ec0690d0e10b43c291ef188610fc198836120450dd6091842d0d0e10f49c684931112093c2228465188a0dd46214465863210b2222cfcf042e352a221d1af24b510fe2168cd7063a310a21ec37d08c243e41b843d9816210b21d4c42d086e0f6421d8aeb1886044c21e837d0752335a21ec43b085a0f646218319086e2bac323941519a110ee171842c87b310b4171842d07b20df409980b087b310dc5758751085a152407183d9197a335c66883270f8910de216812b016110d6323813a885b01a4216812b086910b60348ad3085a0df40748c78886b1fdc518442d80d231e409982e9146110661918028850b0a14806441185de293a200c2e307b30df466c83d915d6255c1b88401108a195c75591e5015a1954601906305be2d4a200c97f213e12dc66585d719790f66095806921dd0df6034837d18e90f067f882a11e210e7e052861e86fb0b8c667437b85c229421bbc0690f0a001a1bac3270dea0dd4395873d230630fa1bac06922e247dc960437385c2282a1b8c069198a0dc46608133148a0bbc639437180d23314639837115ce04ac1778a4486e303a4662436989b21464108878886a3424c04b816d03d1098635b86b904c10d2e7e78e25077e3f321a4c02f1eae0654778433980d21cf43bf809285171b9436e828a863f1af444c42db8a164f9c1e284010cf50aee4c5801e804701a40114283871e145a13ac127046d09868178e43077e40e212cc297143104de0348136848f0804a70823883bb01a46188321193d06ee0348bc8834701a40d189b71651068e0dd81a3150906ee095806921ea2c9a0d1c0e9165505760818ebe81bb037475f413180d20ce43bf81311a4e04d61938006826303a419c82e31a3904b609989d514b502e62a282610ed644ac29d409382ba09da034c09304ea024c05c81a3103a04d40349335012604d403493330172096409685ff026248d44a24131a2ee45e41cb892a825b024c0d1813500d24ccc05c821104b208341098131025a0774495865d007a094c50083c113a60df4512885b01d248aa0d1c093034604d40dd93b3128906ee0348311048e0c5a0d1c13501260a0c00486130e4202e44b381bb03450a0e05c8377291e238a13bc27704fb09f418f8f3284fb09f4ac442779fb2097e13e9000806700cc26041bb837601a2123c0690126) (q (ReplayFast.packedGroup 6 0x545c04882aa803304cc91b80890762024407f95e3084e44b2005c7790d4e002c00c8133002648dc356946880171a9c35e877901621ddc1aa8427007a204c4c28e13099e138c1d683b1040250a40058274803323942bf8019038e02240108945293e0be200cc6bd0032024489588e5005e042401089450b3e014c3bd91388123135424d83a307dd014e2cf912b03be0e3c29483af218e1002017c019006a1af45639237236a04dc1d8805305620fbc2138e1300e60f8a00cc0350d4e1af4265810b158e48dc8da8089026e437c00c80910561005600a8035005e132c266855702162b1c91b91b5011204dc00c83e90562154c35390df012310043b081de805f00543bc81e1038a00bca7095bf002a00bc3848088805f1a343bc88e503c200bc05d80d101220eb4af183ef084e0952048c77911ca078401780bb01a2005401a81c501c2109c05483ef10f2142c270809102662242070c77911ca078401780bb01a20ee400a80e1026648dc1d880ff2bc60956709912c81c31de447281e1005e03440678fcf1b5e40c47948f6703be038422086910ebe40d2068c5410a8602446d840bb877207843bc88e50d0e02ec6af8d891b6a03846ba40bb91ca02ec1f7949509aa0ebc0ef912b051615fc466894481771a9c00a80350ef207840e284271c260f4c12b823702660cfc039c765080100560f081c50ef202c400a8255017601cc33d83f72336109c70985a109b60ec4a14912b024e4a2432440bb8d7a354421b401581621de447281e11b12361c7e88f0b1eae005489580b1077210dc1aa867b012a109c01e8afb01761a1c0684437884a1af42ac8ba307534f3c1d141e183c210da12ac0b1002b13442ab85090a0204dc1d1867b084a1af41d48440801702c4895814104aa002c00a80170762452c1fa84e70d7a15642d0853b088109568ba80b10ef244ac0a095ab021a1df4097924506be43e404a8255084a1af424842558cf61ffc213803d0746168412a838f2b251df609b95170ab250a41aa443791ca1de414ccf0b05323afa0f0c141038a10dc01a80552a8a48dc085810903c21af41eb86ed1aa20e7c37784a122be56aa0f0c8e503c23ca414c8ed683c3071421b8055246e0424095810b006a551447280c90efe1df421380a9014622140f080c31cc51df602a9237026600d4aa2877911ca1df41f783ad00c2033ca1486a7033f067c11d477d9c261df23bfd43b1a751df661580552b56067c5fb4437828202c43be8451019601cc33d8d311a66025402d8427007a10da3bec0b10ef22394346814100e6142c33d8db11b5e025402d80a5015210de40983a30b4244ac01284e3075e10dcac9468d8d7a15642a940b18092071c058867b084a251a345c68d0d321a2c7ea468d8d1a3f3a3bdc53b08011a36346903486930f0c7e6402f805e0d247b447798816081a3bbc0b106e509867e78fd1077a3f32058c26101611dbe34686891fa11dae71f902b078640f239dce151eca0f0c7b4438d9f9a0e347f3467b87e619ec02443b38e760ecc00d85290fb901ee03d80488ed30eb402447678882001a3b1d5e108011d3e19c8644865318a4194474b815244b2282c505009108be899804882ff0504005801500b60ac2087c17f1ee903fe28283ee808b043c02280ff0012007a034c069045d010603480408c6701a4319470f80d21c3a3a0c06910050ace03482b284bb01a412e428d80d20a3239ac069291515ce0348572859b01a4166472780d22822391c069107d143e034850e8e4301a4476471780d21fe2219c06908651c2603488a28de301a442b428180d20a02376c06912c51bae034874e846701a411946c780d2213a360c06910291ae6034880a8d6701a441746ab80d21d9a352c0690e691a7e03488c8835b01a40d6469b80d2519a22dc06908b51a4e03494fa8cff01a4955467180d2360a335c069136919a60348e708ccf01a4adc466380d2537a32fc0692899195e03494748ca301a4a3f463780d2435230fc06912e1187603489608c1701a459f460980d223e22fec06912c9102e034840a8be301a45ff45eb80d2322a2f1c06918fd17760348ad48baf01a464345d180d22fca2dac069190516be0348c928b5701a4646458d80d2325a2c4c069146916160348b3a8b0301a456b457980d22fd22bac069191d15ae0348a368ad301a464e455380d21e122a5c069192914ce0348ca68a3b01a4658451580d23222288c069168113260348a88898b01a45a144c180d22d12257c069168d12ae0348a32894f01a451e449580d228fa247c069147112260348a40890701a44ed447d80d230da23cc069165911c60348a1c88cb01a4619444580d21df2220c0690f0510fe0348cb4887b01a456f443b80d22b6a217c06915b90ed60348ab086cf01a456c434580d22b8216dc06915c5077603489c083af01a41b341d580d232ca0b7c06917f9055e0348caa81f301a465240af80d232a2042c06917f101160048045090603fcaeb40458b3a00ec02285f5226101160878679001204fc0228239035202ba022c013021e524c33c8483027e00ec0d5859d0ba203044c281d5026602140ab85eb0352011409f851704e6075a022c679001203fc241870102660124408842b00261524343816f01f20d2c02280cb1bfe0a7472040f980d204cc02480130a9203e4738873503ba) (ReplayFast.packedGroup 6 0x21bc7208dff0e4a44dc3158bd680d3014c4a480050426014c01688e70816069410f80290b92010c2d3806900a6001401688e70816236c0d2817b0f921e54432873b29123ac2034c02911b62004034902d053a1f9a034d41f040a1aba029c02f000a001c159802d0cf61564003402f928a451c0104015884a0052016c02d000a00f40588009083e108ca108075009200bc02980070196084c10782110baa056c034813680a715fc2a080c7012e083410887110a5500be03a80492842001405880090846107c205817b005a00a42938523005e031c109820d042227cc92c81331d9a012423a88d900de014a063c3ed07aa01bc23a813a805f01d402494210162108c0028009005a001c01783d508ea11cc45b402f812e00ba03ac0c700e903460048376819707a438f8766818f5084058841f000a00f4205802d0a82031c1a8852b094207a41b481430049031e05880050012001c1c9840b0afe031c2f6852d0889031e2ab80c68163508405840c78ab211148aa852c816300f457d8099130a24ac002802d07da0ffc06383d5001202c42ac849104a24a02058c03d125600b440e40918052428410983d50d2a007203ac377009f0024002402d884e00561be8005800a00b41d1849b038e109c180804f002a204c35b85f51226024a00ac005005a109c00a404f89b622a201bc3f5009100b6016867b000a165c01b800500ea013c6c48d8712e901d60028d311a6625d2027c0cb1b6236bc4ba4037800a1adc7ec90390196390a016c005084a005444c8004802b1af400a4005809e036c01d80e101fe02443da8037016200140248075005a070428f8487090a08840684075806e036c04887b501620014024804f028e12143788006805b00dc7c18539011e3894021813d0162036c04887b501ba054c01b8e25008602c47e6802d01b602443da800502ba01d206ece251f9a00b41bc8fd10f261e543c3880101ba1aba058d42101b500de06d80910f6a013c01b89cf08461e8c29c80c5016103fe06d8d87139a03fa070c0db1b125144a1080368123038406d8139029650847e88f5700520244a0f8fcc8297514406d41398052024406d804f018a14e44e780ffa8a200da070c0db009e1e8c0e0840d28a200dc4ee40db809e00a40c3801f0f460a64124824303de031401b8e63045610c430282231de2011ca5f875104fa1b0c222404f86aa03fc06d8029069e038428c8d69030e007c18480cb04563afc785868b1faa088c302814b1eae013c22c81391f9a0a944dd8393129a0d3439f87048307148426340db8092036c07fc14d01c35084a28867a81b700a407081e501b60d54065845d1c3e08ac71f8223044e181470a8e350b6e515c43a878b178d038606d83551f9e0d2c7128473137601bc19c811f026622da06dc24908ea3f3a048ce2503ca387a01bc091006d0346003870f05021102058c029030e07940e08e1e8123091433d8091016238dc0098045091604bc4c08049285237e4af387270d360e1c05985aa816319ec0488d311a66390c35e8029030e079401d8e1f012e257431884008123090c33d80c5000e000435e802903de07940588091028e27ba048c4870446024402440b19cfa3a0429c8e6307860704044c487009100de00385530ab219ea00acfd91c86024c06281471d11000e00182030002055401d80150cae15644ae875f088100560018203063e00a446d94210d1238fc7b6941f2055000e2288001011200540fe82090052000c01b8fd11eae3e0c2d98607227e39d40549509271500de0008089002a082401480030d2e38ec0628e810ab202a401b4015837a0052044c249011206f40058029003e18ac3d189dc81130924044803b049226144e7840d13b9022601d8d871b1215644ae852901124a047ee84408113103421189dc80071dbc7ea86972079000604486bd0006000433840038112156400140059c4a0d247e8400381121ac40018423090e01243b5873b083a1af43438005016234c46998e1f03fa27cc2078670816300a4302806701a252fa048cf9f07863e6a002c0890846121c024873b0d621dac20686bd00521b2434381c501b60242001c0890d7a00a435886c90d0e070407083b901fe000c7ab8f6d1ed23d4c2af81e510ba218c75887d30f2e516c00294888007000c7e88fd50b0e4752001c0c50162181c00140b181b63e8a001c04703ca02c481e8e812c3e18d40e5819d03261f2400187930faa01d4a418101066606b480d40b183ca02c207fce251c2a38ec70f858703ca180a070c049222e123439d876b08561814088804f1c4a387ca2b885503ca45ca06dc0470c6a03463a8840081771dcc20040b18b0e036a044c0090cf60d5401e809501124d7409f85a90d9e02c488b92110a020fdc8a584e301b2443436f8d7a816319ec9ae80290d0e103419c81fd012202c47e88f571f9e18b47c140b181963d9c81881891f3902467128e151c76062470f408980120d540de800b0d9e08ac00f40539c2a38fc88081f71bf100662d98183271d00562a981330865002e00586b70b2e197c00a89750b2e1adc3a540158d6e1de424d8d87074615cc91a81a080171de44728015001615042a18d5f1b1236d46c0819504021bb412286bd0c1616142308db08017002c00c8552805f18c4220401980161de409785570ab2006405883550ffe))))) (q (q (q (ReplayFast.packedGroup 6 0xeb443987af0df60c9c395904b0cce10021eec3db05960f721d0c3d707b60b2c1d083dd97da03a41ee43a187be03cc0958cf907410f7e1ef83b102560f8407480a915890f860548c4e87bf11b42a484a307b61c041ef812b10e61ebc19389270e560ddc82586b10ec50f7e25186f9132d0f760958aae87b71524095871687af11c41718a2a87a70234a8443d18d0e1d9a1e7c769089a0f1633c8156877f0f0c01b43bd8c8a055a1dcc1df09cd0ec61468002875f02a404543ad82560e864138ac8873b045409b43978012055a1cac2a50ed20ada1c9cc5f05c611920cfc7690899055e0ab888f033d072e02494e30555067e0ab812b0d71055e0cf88b70396055a0e6c7690891072e0e6819f039507360cf81cc83d71ccc3d84091812206820b1c1eb02c50e4626d85c686fb050c1584015802a13221bcce8d06e50d061a08e7e86db188435d43698eae10fa1aac6611ecd0d4610989e885f70bec7ec434fa02a00a206dc1db01b50abe15780028697250c6d743498a5e115215cc6e305710cce32e81f8829700f40a5431fa70217aa043c3b9010d0bf61dc849285f30ee41d042cd87720e72163c3b90bfd01261fb8048856f0fbc02442ab87e20122153c39700910a96240804885330f74024428787be012213ec391009109e61f0804884eb0f4c024425d87a2012212dc3cf0091095e2fa804880ff01fc02442558bda0122128c3950091091e2f98048840b0f9c02441f787ca01220f7c3eb009107a61ed804880f301e402441e18a0201220efc3b10091075e1d78048839b154c09a419f8266067a0abc42f01d2055a0e5c99b116d071e0a88e52831f063c3f6819b0a7d071607b963e83831a1c2a941ab891601220d2c485009106863298028833f25ec35c419d8a8a1c6c273417d82fa3aa41498ed6832b040c23689d283271fbc0148fd103ca3e7a0c8c249106505b648e84d502da340c24e84490092064412281e3059a36ba0c8c5271b1a36441de89a48313237427689cd0851060636c8d8c82ef1bf46cb40b7816e000a002c3f3009205dc0c080051c5106061de83c51c4d05de1f980491fd638ac1df8fe482bb142c9f383bd04c23e2c787415386d60aa43914151a0e60f0c832414b884638ca0a3c4d9025104f618d8002813f027c81c413b8d96530a09cc47f0091005e0e98016823f02cc8f586f710520db43d292ac822301143ba8d068207274c54680e916bd03fe14982951d5d03ae004923281c3142402440b984ba147202ec0092b81005e00f80db00ba183c30880170a8214ac24b8286802f03742bd856f0aee007c31f866f01b6017430786110c1a159c00b823b250205dc05c81370a8e4b8429584411bb902e600f812b0171005e00f86110c1e037405280a10af615bc2bb863f0cde036c02e860d0ace038409580170f1e08dc05cc1d70aa602e200bc017094250a42a1912c81c306b409b854701ea09e435140db81b6052400f85770af615bc31080dd0cde03842a085430882033c69c40e18ade15ec00f86110c1e159c28b805d23e214aa06ec01f0c1e18442b7856701c1036e00f856f0ace02a421381e7124235548b4405d8ade159c3aa801f0ade159c307861100ba0384054405d803e03fc306857b0602004406d857b003e183c308805d093a50ec295405d81fe159c00f830101ba15dc2b7857b0f3e0a9c30786110c1a017400b84a10a56151c2a1942880bb29c4052839f03561e3c02e80eb196e033ca728541279d03ae310910101d6040c2a084411a71040e538852b279e35dc6ed83a3120a16546ea40ff803e183c308856f0ace18f4070c9211aaa14aa06ec01f01ba18f435e88e281bb007c30786111aa214ac2bd801f11320294050856701ba10942bb856f0f3e0a9c30786110c1a128424d839f0dae096c1d1817128d21244099810301fe45bc07040ff82e208dc1969469049e45bc07f41039ade355c6cf8d8d134e165448240ff88f2120c2c284c9058e12ba070cb670a222df45ae8b310ba62a4a06ec0dd003e15dc2b785670af61e7c306863d01c2067c11c40e1803e10944c08095030218ca06ec17b003e18342bd88991aa2029406e80e1046e03fc1239469246e127443b83d70a120adca7640ff82f615bc8b6886881c3183c30882790f1d037600880db847208ec0b882b50ddd032e22286e0818f144c90181911c1902c651094311ec502661e183bf02a21b0c0a64053a9d607c402940758576198c034c40104ed019e220827680a753ac0f68f38809f1a841b9402d865e0cec2644015952e0c7454340059fc60f0c7f54003809e0ddc0298005005a239c33d80690b4e005420684850092000c04c4015809e01d2001c02d000a014c473840b034a0054014806911b6169c001817b0e76019c1e18bd70e4a40b2034c94900a5000e00a8069000a014c01688e70cf6102c0d2817b0006041a04cc015005201a40028053005a239c20581a502f638dc71f8e3b1c8237fc2c781110d121c9489b880d0bbd01d6002802d00a6239c33d80690076261457d8099250204cc00a840b034a156472187e70206041c08f4015800a00b402988e7002a19ea034c02d000a014c473867b0d6a01a42d184250c9901a6002802d00a6239c10e821f0426102c0d2817b005217240348e371c3e385471d8607011e012ca1387c90faa20040e682f305fa) (ReplayFast.packedGroup 6 0x6b6854927a81d7274c081852f0aa2211c40b834908262da46108b6c818b058c062842305e206b40fd91910352190c0758209004e19c2104d527026d07ee2d281a8835b031405485c4835300f41d74163807a02a416640f1811a10ca062c423016b00f404ec08b059a1694af8408f807a022a039c2550209011e082838e807f1c74200402f81e2394401f85a9139a02a4908808b0412080c0238257005e1b5420782a504fe058a017ce510b5200fc054808b008e095c0508203041248440f080f1139a027405a802f04b604fc09b80f5025201cc182402f84ae0284101820903c204fc1ef8137011e03d4094861700e600ba05ac541035601140b183de813b39442d4803f0152022c02382570142080c04e812f0356011417f80c2813b39442d4803f0152022c02380a12422078407889cd027e027412d8137060a18e44ff409d84ae080c10483df013a023e12b83df04fe14ac4ff875f0821011e0d485530352011c0ab8203041202a443580b52716023a05ac1a1062e1c52047c1a9008e055c10480a9011e02d401481ad062e504483c40b58d2e1a648398e9b2822031472c408f8352055c10181fd041202a40788fd920023e4473d8317011e3fcca2d941109221f64717842b0f36010c1ce80b4835b3a740628e5c8353028405492110b5200fc04581e101e2394409f81a9282201ec13a86b30ab60e4c22241a98a82011c1018209015248442d4803f011607844e6813f03520f7c1c880490ed20eea0d4c9cd0b5200fc0549211011608241018157008e04e42ac854110d6058e1dd892913fd011e2d4803f0152022c90880f11ca205ec09f81a9053209749fb804703f6111449890e500221aca023c157040607f4104855306ee0c5c7008f791fe641e47db804702c6031482b81ad1d2d0c5e237847719d60c9c2da42ff83be01ec0b483f684ff151c1b940f1815204cc2d4803f04fe39444e6813f2422022ca9380811dc607f4050801d295a18e4494869d062e03c416285450f2210041a8429785fe0a5c0d043b9854a055a1c8c10500920f7c296876907210ec628b82c486f306ac0ab43738a8204da1b5c1570aa61b821aac64b015219221a8c30f227907660ec82c4861f0c3c1ee434182ae263c23b83190b690cce23a82aa861f288c17b82f51f2d0bf627687ea82b7056c16242f98a0a13fc17c42bf88c6054a140c02104063af213fc0e10a060be213dc06506e5075e345802883930d6c16241c78a0a1da40e541bf87960b120d9c04502ad06c62c6921b0af1056e1ac898682ab06ac1b94151839e0b1208ec55b10be1412078c0f1077103be2d1897c81231414097822f0c8e156c58282c102210076078801c805f1da4182401d81de0e7a007c40b005e04740048445001e05240d883b0801f05440178155003a04740ab8553088a15640a483d501220b14231868f06460c6c00786830a95055608e802f081606dc362844502920ec20a8c11d0d7e154c1808427299e252c9ae8944828f1da40a9411d805e054408e8147103a10942109307039104762058809036204720a8c02f028e20744ad8944828f102c0d8803b1276047612c8002820b075c024404f807a1852017c105009e102c106802f037d0416109800902ae102c0db8151020a0ccc1eb84750422083c097804f041a05540a3811d0e0d051e92c855b221e051a0aac42502f905461098211020a0ccc92c820f025e102c0db804f0012055c10685590aae0544222415386560c942a54147828e02420a8c0970c6257843b9815b09c209ec20f8091056e11d40a3c6750682054c1aa41058816025c1078211028604141998035036e0ac409b8109010201dc34e802509420acc004815708ea084c1a885fb17120bf46ef907b0e5215f483c4105809e025c10782110012084c0828afb007a054409b85470252051c28f84d309c60a0422081b302aa27cc01141b382ae00dc23a85c5038d054604b810515f600f4004804f293e154c0a84155801204141808003009e083c10988dd0502110413f875b06d61a4a082c04f0006025c10782110012084c0a180a7056204dc1468553020a0c4ca5681518e022022082c20f0012000c1468281061e008a027c40b012e083c108820d0012084c0a18155036206cc01d8afb0562013c291852913e6041409b92f129da53a44c64105841a083c20581550426002410881b10366013c294852313e60afc082404f812e00ec0a182b115f6000c0ab8b890862107420f88dd06e6013c23a8e0106f201bc1b581510266162405981dc82a30a042208150886329c429584df0a82043409b427f84fe000a217c2f3076109fe14994c104fe0a542cc91231d45103e43586cd02ad0ffe26984e3056d0fde0248373037a078490843f588d211cc2da43f3865a0bdcac182c487e3109c00f43ef85ee0b121f6c73d08010fae36a815687d308ac1ef43e784ae055a1f2c319064213021f1c03501e6020a1f0c31d05890f7e28d86cf02ad0f7618882c486f70294050837b15710f6e40c8156845f1dd40d5822e87af069411743ad8ed204e442643938e3a151441842c587260b841624393858a0ba423e41cd8806073201cc0390599021e02a8086858b0f5c162813307250e860098156858b0f5c1d083dd01e60eb4a93850321ae52b438c82c50042069c2b143ad87ba0f6c2a487010256)) (q (ReplayFast.packedGroup 6 0x11c07b82e7003103de099838501e3188408189d3032a105c40d84b6808f02a400880bb03524f2c0f0849b005e005c09b827f254e03c400f86490d6e011c01040f18152073c113819f25ce1d84abd40d7805e06e2031c27f27961b74973404f81ae4d9c1c7402d802202ec0178017007a00b4110801f07e2022c027946903ee1924369802f002e08841f8803d011609d412b81e1093605041cf93cb00420e3c06b85cb033a2164200404f805e004401e802d0442095c05d83f10116078400b804f01424f2c03180eb8b860412031c49b028213bc031838f0db605c43c8829080c705041cf817901ee0ad434e404f845a0044017803d017608841f8808b033e095c24d8141002e059c0b584ef06ea4f2c36e838f0f2214aa016c011017602a4017802d002e4f2c027816b00c5013e054801101764f2c719849b03520784016802f002e013c031c38f035d013e2e685cb0b8604141ef948d040251b419f402d8282004405d802f002e0cb4016804f02d613bc0a080a1015200f49e582b10dbe02aa027c02d0a8e0cb40a08011017600bc00b80a102fe02a402782c500c603ac2778179093e43e497340eb865a172c0b9877303460cbc19e84ae80c702a42a381410a4e4f2c01e81a92ac21b7407a81e122ea13ba027c02f0152151c00880bb002e073c00d801f04ae08ec9e586490a4e1cfc09284ad132500b6027817302d6068c01680630589013e1968141002202ec017801709de0314075816702d21bac0e7831107f209cc02740eb865a08cc068c3f90035031629d89a2817716842cd83de802300042ac801080c70f2c17f40418e821f041b4401180c602ec02080c5000206ac0ab8139034a150414c825b050e07a401780d1002e0b9c435801f25ce08942b081bd00224892068c04101e1004600881ba80c7034406280010942136405d81ab02ae0a6412d8287005e04bc07582e710d6007c1cf822b044a018a075c5270936135c26c80bb018a00040d581570532096c14381e9011a03ac01e80a1029607e42b687110436087c1db8315133a08ca075c52709ae53dc10a820d04320edc18a823281a302ec29380c5000206ac0ab8299050e00bc126819b01a208541068219076e0c5468183ef020d0346062802f050e0a640c740bb818a00040d281ab0a8207a41d440418266000200cc01d19f100060178001084600f471985a51289000600c81f9018a0a1c14c802f008206f413e80010922055c0f4818d003207440e78251054e0344162814304b6080405d8227018202fc2788233005a0e4c0d140bb818a0a6401781e9050e063400c81d1039e0944153827d01a2080420781430002010424d825b047a02ec09b8637060902ee01780c5050e0a640f4818d003207440e78251054e09f406881430002124412d844f0a520432020c0c504fa00042488543005e07a41438299031a00640e981d1039e094415380d10936050c12d82230442113c3d38529038604da000c0c504fa0a9c1288019031a0a6412d828703d200bc0e881cf01a2010410081cf03a6002420782c502860004110877b01750006004800080830024100840f039e0b1402080eb044200060de83e5000101060e781d30286088c02084ef0b9e1c6cabd894481d7148c004849b03a2074c0a182b1047a03ac2779175003a04da075c143008315c402040d18286084c1128229045610e40de82b101a21ac433b8d7b0466374c145899081a30b14248868307ca1d9a00cc0eb005e108c0fa80d1018a00641288209043a0cda0fac00903e90826248857f0cfa1a0434184ef0882408c18786df27950066017842301d6095406880c505320a1c12b8009043208742488683041211047b9801920be3a2c72585c11e6d0826211820884af0e8c00f4255a71624640fac6a9003d03ae075800903ea0954062828703d215fc1a841f58afe031412d842301d60024248844f0a52023414381e903ea052c12b810d914e043212bc137248a06ea0fac0c504b600bc21180eb0012124422783fb02ae0634046829908a20e142d085a504a207d44e48107211a1d1495941f596ee2d844d781f48387549c453917509ce1b6c27740eb805e031414c8287038600bc00f85a108464f2c017801f0c42005c0688423031a11441c282570a8e15142a180ea84af0e8c24d85a1018a0d54152892925cd0346017842304ae034400b801f0b42316400340d181a2095e0178423053e095c19bc209003d095e14f8257005e108c0628299050e002410f821909221a0c22080199e12388c7dd8e731eaa00ac0218018853f095c14f857f08460024248832d007a0cdc062828703d20d4609b8349803a043219bc00904aa1e9a14fc02f0846005c00f85a118b23c2414f8eba84af095c19682f7058a586c4838987005e108c06281e907e60c54293873f066e007c11d82372b0200f43c780d713250cde19683150a52586c4c38423031a031412d808d0012124422780c1017e0e7c13681a305ff0cdc39a425785ee0b141f9832d005e108c104801f043e0c5439f800909220ecc2d28441101108262d08dfa831b031414c8287005e08240c642558182108c24842098282082410b821504aa42a40bf839e84ab082406281e9050e096c10c8217001205040548491089e14a401e813709fa0432104c02f018a0a1c14c80c68337365c6ab819b1a59) (q (ReplayFast.packedGroup 6 0x198c02c8425001e019c96a84010289019e212800f0802082a030c4d700c1016602a80a7001e109402c800f084a029c033805480d321dc02894ed270d019e39e85fb12760fb41a78ec703e20a14825405580a6029c0078425083a079c6b4851925aa24d439e808900d21cf400780db002611ec0998bb3270e0154028823d0d0a482ca294053884a108c0078003010e061c6b4851900a64b5439e808900ce004c0ab82490ab2097a033c2770132019a044c00f011206940334087814e028c007842505ce10740438547007a0d6420480ab28a212844f9809c810f029c007842505ce10742119451013a076ca1f81591276159404380bb0bf602fc09b94ed2a42263205fc01308f61564342840e817710742128423001e29c405d800325aa19c46a782a31bdd021e39e808714e202ee26a8181018a0efc0bb409d80061094211800f055e064c0a480bf071a02ec1e181a50139032e3148418818f0bcc14640c58e06269a05fc4230492078c0f881571f5a02ee04483c304d21b0c0c9409d888209a2043c5450e7a14aa038c0291eae07947a9406189ba4b5202cc28f1276045a027c839053a3f5a025c50506d500f61ac93ad056100b636a80ef01250076179930d06420d1200bc5b9270d00560548009800e00f404e80070a82005c00a803d001202340088505003a04cc097956f005a01240e5849b2852166c02c85bf0bf100b60ef9428803b005c00a80110ed2111c0038505080e149405f803d011a04cc0418049038e166c00380150a82005c01e8009011a0904af895a50fb6013c14040078022005c0048157009611d42378477002a086c003801d019e16d43b48447040e14a467590a100360f8200ec011002e00240ab804b08ea118c23b808d06e200b2003c01d002e005410d801b0096002400382b3002d001e162800701520d0200ec0170012055c025847504ba07dc23b8463003a0234008802f0a52111c5b2855304a5012e00b82b3002e0054108821b003a00440178f4320723de483d90571f6e42443eb878b02bd00560088015005e05f2016cb650012055c23b84630aea0bb467e4015802a005c0048157002211d4237846308ee067c0548cda802b00f40088015089a067c39884cf059a022c2d284b2802b04bc00e8017002a07e411f401580c2005c0048157011a09041968015005a161403884c8805b005400b8061003a00240ab808d002200bc0168e651de6012c79e85d9087a02cc2d7404b858e07dc0c59100802b005c1078061003a00440178015005a3d047328ef31e0216dc02591630fae1e2c1698164805b018400b8009011a004401682c703ee065c880402d833200740088061021d005600b808d02660cb4030800902ae0904016801500e226e200ac017011a0cb4030800902ae090403880150fea474c54c836113e1005619695ed05aa068c1a9801480e31f0c05995ea805b04cc0164061803a005c0048157011a0904008847508c6067c0998061047e04bc03882c506a6021c13389e105aa068a043c5850b120b642bc407182ae11d4231846f00e2178c2c4827d0b564de42a5407188c601c454789e10f562daa038c2eb05da2982030c1f9002d00b617089e0803b018400b8217002200240ab801d08ea067c099802c80c3005c10b80110012055c00e8475033e02340ab846308de0182031c0470bc50186030858505ca1622030c0a9008f0b84529402d8152033a00ec017041a085401e800902ae02340088207005a534402a808701c207dc13a8061058a241c18883150a4e0074a2e83e322bd0076a688141003a45d2016c017040e083410a800902ae0234008802d058a01842cd85c3060e004400b800902ae08541068207005a0b14030808d008e17e2030d0a10cea0bdc7d98fb10d123ed202fc941000d011e0b980eb01c206ea016c0a9002e0044880802d042a050401e80471c66078407580d0808f005c0089101005a02342cd80470092038421940478282077c03081c5073d00b600b8215042e00240ab808d04820044038806f015206a40b1801b079616942949527089652cc4ef89e1252227aa00bc03d008e00b401780c7005e00b402394170022011c05d802d02f6005c2b8805f02e6018c2e581750b9a0cfc0414063805e128424d859304ad017e017875c808b1b4c0ab4017808e00b4017875d0022011c1ef802d02f602ec0178017028213bc02284e10e3251744094045805e00440168047008a505c0ab80bb002e0504277849f02f60dac17c829100be0314065405f84420af41f884e7018e022c13a4045802202ec0178017028213bc02383df005a05ec36986451c66022c0f0805f0ca2011202fc4e10e32517402440458022011c1ef8645008a02ec719808b03c200bc00b814109de127c01684e704ea031a022c011017638cc04581e1005e005c0a084ef093e011c016817b09be138c272805f05220f8c024402d805a011411b8011008e08041ef40478152004405d93cb005e3b440d4827921ae1b7c0104045805a004405d802f002e01142a3836506b2011c24d812b015206a40938239033e018c30d92e6808b0114023c011017600f40548e32808b00b400880bb005e005c050804701ae02a40d493f703c20f7c8978201047251a40618045026d035e0238133002202ec1c280a903524fdc04080f107bd011e01680d70152) (ReplayFast.packedGroup 6 0x162c1d0840d2ade01440bd93870716201443185e50bc22afc2d88a7501ce307202ac2150026029c09580a307420134122861f092a14cc0bf82b124b6152c05688510f4a4d9413d80cc807f012c05183a100aa151c07d80a7025200fc12182450982187c48180ab035612840308401047d00fe02582150026028c1d0804d000a3f3c7f98051007e588443b869d018e018202ac04b074208540268013026e15fc0798055010e00146c88d951fe6042c01f95a30586235c2109175131a09c40c3408780960e8402b405580960e8409b805500af091405c405580960e84009804d07d600fc1ef83570275012e009824900aa11d47f980590492015423a80130096053401d813b012e01341ef822b1d8206442ed8e77044a3d6ca1387c9100236546c8840d0c6224ec8a88535226e3f8a02ac0130096015402b94210299015e009804d00960f7c02b822b039a0afc0d04057809610b402ac013009a012c0d0824900aa04ec1b684632002051c04c40558096004c124804d000a00d49c883df05ce068404b822b037208a40e6803d03ea015401280eb02a6118c0a69543052d0156009804d000a015c03c8054809709240268013032a109c2108005010e03f404e805711aa02dc15b809909a2012c0828156816f004c124804d084e021c105817308ea0f04130409d802609240268427000a00d4043809702e6067401284a1013a11d49c38d850afa53b204ec0870c2603f42138195009a004c05b82b70132134402581050456073404e40b7884e013400983ff0942021c26d857d01b1021e0098249009a109c0ca808711c605746aa88790a164f9c28680990ed2055c3af91568133013400982570381021e0098249009a109c0028035084206740e5818302da45a202ac257026d01360548055081606dc217804c80ab0154043804d0152004c124809904c60f5a04cc24900263f647f984770445015604380990152067410480b70146015443c80a7123a1ed43884055816e021c02a80990b2e02a410481790346004c06e8239051245a205bc08700aa02640548209033a02fc05b40558a82151402a40bf8026132c26a89bf0696127419940b78132021c0b580a8813302a4043804d0026028c04c81b9018e075a04cc04d010e032c1248013003e0ab409d891d08c611d409e854b00b20dc43af8b88810f013400983970132021c054821508521014a28821681330e5c00980b7013202fc05481af04d102de1cb8013046603c41de80a303a2247405b83e711c90136054818d009a0e840098215036a021c214840528a201d44788944836b5144049418d809a0e5a078c1b507790136054818d08ea118c009824901e2082404b81c3041e000c0eb891d0b7a08a430c8f0b009a0a6c1a6420f8026083c11581cd02a5083e009837102a5070e078847508c6004c2058213036e0dc40a9800281e303c4007850681e3003c2cb819d032a03c40bc8421084e11d400980a70762070c06e8a710306083c48e84d50555063600980a90492003c6ca8d9104b6142c09d813f0b3a06340ca821e84b702a412d82098b2e082212dc0a90026003ca28814c84af141415b4013802602a20abc6871385012e343804a807b00f4162402d805a055a12ac687225d094e34385c483130bcc0c4416d8d0e05b2048c09102ad08be117815684a31a1c248424da496055a11fc2f305f908f61f682c484671d3c0ab415582aa055a116c39502ad0446088815684470bcc164405d80ba055a10fc72f0589087694b82c484330a0c162421785e60aea10ac33902ad024e049815684231a1c1bb420f86160b12026c04d0589083613282c4836b06d40ab420b8d0e1dc2104c6871149080617984ec83ff1a1c41641f987120b120fbd615058907d618982c48293052416241e98c8e055a0f3c2f30e85077e3d982c48137026c0ab41c5838a0b120edc7550589074617981fe839f1db40ab41cb8d0e15720e3c9730589070e18a82c483730bcc31141af85e6262a0d5c4bd02ad06a63438300834b22e416241a38d0e26220cec6870701039607282c4833740241624199930e0b120cbc86d058906563438982831f1f8c162418d8d0e25da0c5c6870d25061e379815683031a1c33f417f97c2055a0bcc68712cd05de3e5815682eb0bcc20d41738d0e23ea0b8c6e7058905ae343895e82d31a1c997416586ba0b120b1c2c52bee055a0afc2c5266e055a0acc1570c020b120a5c8c702ad05162fb82c482834ac40ab412582ae57941624117858a160c0ab410f8d0e5692086c1572be60b12083c6872a51006e00d82c4820b46141624103a48e0b1207ec2f322d503de8f782c481e30fe416240ef8e7e0b12075c2730589036e39e82c481af18ec0ab40d18eea055a067c6a702ad031633b8156817f19b40ab40bb8ce6055a04ec6870d0902663688156811319040ab40878d6e055a033c26f0589018613682c480b31a1c22240558d0e1102029c353058901061ac82c4801b01449c3800d0185005e18c83210a39004e0098425001e0c24053893b10e20d0a009c0a7001e10940298055123a01642a08013034a11ec0998bb3270e069c02080fd002e0d6c39e931723e24b5200bc157025e04cc2a08555002d0106028800f09ae01842b09469061a08f200bc249270e03f400b82ad0e16366c11486290082362a02cc05900c2)))) (q (q (ReplayFast.packedGroup 6 0xd402581e90a39012e01a800d1a4d00d6006854900720174160804b03d200d416a8c26806b003401e854900720174160804b03d2011c08f845903d602cc01a910100aa01b45c1404b807a152401c804700ba11640f582c1001a02cc0ea8e3102de00d4880806f00da012c02ac505072e00f402a405d800a003433581e90d8d0156039816707ce076c0de85a902a900d60028397007a04cc02a8e7f1cee017401a81e315f60764737405d80a60e5c0a881df173e08d202ac12f036650e2006c047007202cc01e8133025e06cc11780d108ba01bc729800d1d2d00e60028047007a04bc01c85dd15ee07a418f822f01a22be422e9039063a0b740928ab4807300e409786c0807304bc0f4805d000a011c22c803d025e08bc068806f254e40e4729803908a62c3418e810c808f001401e812f0366152402380550b022bc40f48091160a11a403780d1254e394c57e80392a8d0156002803d0366152402a85af19be07a404881111a0e11a481c815f063a341202ac005008e06cc2a482c105de178a023c005026604bc0d98549138e2254529403d826604bc0d9854900aa00f403b8895138d00f60028055007a04cc0d9804680ab015401e8133025e238403bc2e1007901761778b1e80ab0de41d3803d03d21524059805510fa0b0408f88290f7224ccb1181331502049450b4055800a00f40f48379026619ac02e805507b6283202ec005007a07a433582e905aa0f6c603403d800a04cc01e86c7095500f60d9805d0a9204bc01e405d825e0de402e91eb00d304cc034407185ba0ed202ec00506f204cc097854910521e94038805d0d4901c6412880f06f20e9c099812f03ba13ec03784f92c3235c41b340698d82077202ec06f2805015600283a7074a0cd4076882314b1013600280b480970ba4262404585820d12009c013087500f62c082c10b5d00ce2c080e90b5d00c60028cf101d22be2017c325000500b61d5802e802700142da933901f1002e04681ba800b02a400780130096013405183a1000a002c0448175005a01140fc8400805b001402580a3001605d406b80890afe00b406780bb1b4e10840a2400b8026012c02683a100150016009804b009a0e84002800b87be0fac0628400800b012c10a804d002600b400285bb009600b4018821507420134009840d0126355443c93e70a16033c0058323047a455a005cfcd00163c2c7ea817b006500b602583a100260914016813f02860b9c2fe80930a16033c239846106e21872016c031009608540268013005a0cac33d402d848a090c02583a100d200b43058081026e0154034824500960e84121802d0c1601ec0098215014601fc01284a1009a0ffc0188547056200f48b483650656080402e80c90d3a14e40f3915680ab01a4122804b0742090c016860b00f60854051807f004a128402a80310186151c03b832300e100b60538069005a00c402a804b042a028c02880c30256020c03b8323120612842a38071840201c42108127120612842a3809b010a02aa038c243009608540268013081a0f7c0c9802904620794038839b1f35021600991690a56061c39c81e680ef240c2508547009608540098041015603ac03b821d0136061a03bc04d002614a421083e9041900b602a82450486004c02580a3009a029c03b802d0b0a1184042803d0131021600980a300620c8c6d8800b029a00a40c481e51f3901de018853100d20154122804b01460e8403d8081004a128403b84610b1204dc27b82b1248a00f41b2857911ee163203bc0810096028c1d0805d026e151c100803c80bb012c1d08013013e142c0d3805d080101a60258243048a01540098215014601a4042809d0062189442291ad08e600d40438415065616048128077056249141b281b0810f0214121824500aa021c04ecbb30256026620a84c8810f0214239804b00621894424880f00ca13cc1d383c910a21e940098035042a028c02a8069048a021c059832b1b5e01dc32d81e51f3a36c4100407780263b5c05183a1007a04dca4f807702120d9c34e817d094a492481b408780ca0332042c0130096028c02a8069048a090c1d0860b0aea117401a80851cfe34fc04381ed034e3992042c3a708ba091402583a10026028c01880b3087604ac1589245007a123c1b28085064613ec0578dad0a79021e025801301463a5c73f8d3d03e2078c7498e6f0842033c389406980a2030c09580a7270d0156009804b042a100c1268087030e029c0bb83c500d21b940a5403180960e840188055048a14cc2308473010e152a02bc2d518390156025805700aa0e8429982e114e9021e009804b010d015e009804b006211cc02b8087878a0dc202bc03108c201542a582e114c50156009804b042a013400280310256042c02a822d00ae118420a8b0280af004c0258215009a001402a808100620e84085822d02320b7c2994055809608540188013009a15fc1d0826108e61174111815919fd00c602a812b00aa012c1d0803100ae004c10a804d000a01947e780d50f42212c043831b0446496c24a4087824e029c051803c80af0914299836500820d7c095843f0be21254221921a80ab012c1d08057002600fe7e782951d8100c601f801300960854051804d0256029c02a80051b26363c7f58fe31d82019401880d50f3a1e84425808706fa0ac409f850a810f) (q (ReplayFast.packedGroup 6 0x144ef402d800a12aa012c00514b5008e00289c4802b01640004007800a0bbc678400380020014228846f08ea11dc0038015004600340018cea80470014000846f000e06a4011401580020014237800703520054011c18b0a2a00861958028802b0004002800708ee11bc0068ceb00020014003800d08de33c401182d718110036002800103520ca2003c001000a11bc23b800d026616d41278021180a04ac57a80ed000e33ac3c681be801b00040028007001a034c0138136801b0004002800708ea114428280250ed21a0c00a80e3033e095c155840702d200b401a800d044e086c54f801e806b15fc29d402d848e2b1a006c00d0ee50086000800708ea008409983ad004b0004002846308de018a011c001000a11d4231846f075a3382010c007000a0004228847501a61a0c92b800d8a52038a004c0010382220a003c001000a11dc237800701a616d467482d7180a003400285b502620022006c001000a11dc23780070b6a193c675824f19d20c5c8be4009a1f22bd2003c00108ea1144001c50500b2156a000c0010202003409b8005000e008c004846d0006175a004c0050002001c363800105d20014011852f0002496c4239197004a126c00486e9000e14748db952f004205940ea872d0e8e0e5c0a8815b0c42552400f40218afe008408180bd038a0e7a012c70100130024011c0070002003417480f880130024010c00102021aca004c005000e0004004806f001a0fd427b80550a9e21443d280cd0002040400680ad248a04da00cc2e90ad1002600c8009000e0154003800109ee153c42385e700064b0c2b44019800e000c28e400983c212ca003c2e10001000e1748001800e00140048751001a100400084e90032000c0108a7f094e2964396832708da0b2c81c88bf142e226c87c82f103c1008600280090ea20034200800109d2006438680250a620b8c37a84ab08da4f2447488470d660cb48cb957d236e2fac033956d2a8603fa000c0070046000437a80248003001401080230dd2471400380090ea20034200801914fe129c52c832708da22b400090388047001400380090032008c53f84a714b214c48c490cb096d008e0038023004b0b8c24a4023800a0024386801909ea008400380030a620b8c39684ab08da4f244558847065a1acc8cb80fb236e066c86b4021800a001c0048751001a100400c8a570e020084423919704d6412c01184ab092a15ac23682951181008e13591890f790086002800d106e22ec00c4009800a001c0048489092a0064255846d0a5e129c27a86f50a9a211c8cb952f236e06fa004c0070f7a001401080090032297445689ed11e6008c01e86b2804700140048a810032297403584b68013006401184b7108e465c45680190a6206fc8dd80050dd2031400484b51135008e00280190a622964a888847232e47cc00281630fd10086010800505da2962010c57f003222b41258531064e006425b88510ff611b4001836f065a0dea00cc00d000e29cc171848e800f04ac001c0350046001c00183270032222a001c0030032222c00340038032001c0018025293e140ca56802d004100961718b0a8007006433280070afe003425184eb11261c0444f800320964d8c17188b505be10040b88a95029e045a00cc005000e0064012811312120cc418c82df05c60b2c1818b811a4e44946124025804a001c00c8701000600340df84010067412c14e8ede804b001c00c87010006003412c81bf0801000e1228325000625149ef804e803300142bf8007293e549c28189e721ae1ba49329577295a03a436d8033043253b404b939b004a2bec0458079003100ce006833100fa25546828397006600e2011c03500461ba4a938005001a046c1c14023806a0034003802313960b2c002800d0bdd00ce00283ab024201d2011c00d0066527ca93850313ce24a40a094ad005a008a019c005072e001c006874d0e020c9c8258fd70802092c89289d2800f00340098005006617740038345008e0b6c029804b108d014e00284b70bb9011e0028033000e0d142ee846d0a5e10f427a854d108e465ca97955101ca116a003c033068a00140198007293e0d9c2ee846d259e211c8cb88d3000a00cc2ee846d000e527c1b392cf108a46b40df82db008e0cb402983b525de0d12023c151006618241cb8199008e0f1411d80a50fb601841da82d10879011e002801b0e56054401981bf05b617741cb858108be195402d4007800a1774236852f001a00e400385810caa03141fe84b927f20b6c3a987590e561cdc196801a8067011c019805d293e07eca93405d8066017407485690cd22402019c05d096e21443d2846d008e0384019803907721da41e792af055500ce02e84b7108a011c036803302a20e5c1cc8c410caa0cb402dc2370476016ca14406d800a0034287852f264600343908005008e0314004949f08da003407480b9199215a2023c005001a143c236806d096e211c40b862f175a465c023406d801a02e2025d1970e5a012a02ec005001a143a02ac0050a6214bc28a404b8c5e011e19590a6807b014c0a881a501de073a01cc00d078a001a01ac137001b00142a4812f026600f4023800d0d4a10d441d822f01a2117481c810d063a29fc099812f0a9200344e882c10259003600285490072003401a804b05820c7c0f485148097) (ReplayFast.packedGroup 6 0x1944fb80b68017003409c803d018a003c10180fe800b0054002800f025643e400540058002000c05e8015001a08140f7807b02721da42a180c1004e10046d2888d012e007c800803b00f2028400281fd01ea0ac418282fb26ce0ae200ac001001a07bc0178015011a003409c808b026e003410281ef0691005605e800d040a07bc09c83508027000481c8ff3064a080c1498f42802300f47f9400d801a0044007820280230004001804f00f600fa006c003009e05f2003c003009e000c000800700ee0c9c01440078002001c006807b0022081ca844011864e0002003c013000500160e380c10a52040c02081ad02b5000600180050a92004c0038011000200f40cb843e800b000c00282c1002d001e0018005002e0b040018007002e152400980150be1001e0018005002e585c00180110002004c01e8883087d0016003800103aa006400883ad0a3a006c2b484ff13ce0014258401b8a92005c08a813310ce02b200cc0070a92005c08a8133015a0b3c0b740178006005c00983450006004c0088001004e10fa00bc12f00d10046008801700d2000c00e8019002215240008017015e04cc21e851d0b5e129c00183fd0a6e07ac059808901b6006a00ed6170021006600e80170022152409980ad000202bc00c843d06c201c200cc0030042005c00885490266006405640218006005c0088549008a147200ec0110a92000400b81c9015d006616081eb0b5d005e09780118022005c095800300260f6200bc0030026152c00180130a66000c00b83fd00b2004c25b8845104202e401e83630246029c0c780cb0456017a00bc0030026000421f401580060cec99384b68003000c00080150022004c0958494802b152409781330159004600180130171000600082e9000d00260248011006d0006000812f0ea2005400b8009003a006409c82e9087a16bc05980511d39006609786c1000600243a88015002e04bc00e8001079a006499c851d00560044a67401d800602ac03b93390a39002600180170ea20054027812f0ab641e495385050156002400c401780021d4400a80170032188417484c30a39005e04184ff254e584c04286ff00650006001875105d20074037851d002a03240108077002e15540088e5d070e006401995770001008605d80a91cb9007600182e9003a04e401080770e5a16bc05280df00310086174851c803b1d4400a80c8802f000c2ac802b0022393a004c4a90005001e00180130a39000e0018039000e000e00b83270006002400681bf018d000e00b8327026600740358003002e01eca84800d011a024a00ec2e1002d002600b8009003a04cc097802305de01b200ec017063a0312004c017063a0cc4089801d020204cc047803101320b2c03980470012009200ec021002e007403582ed0069008608a8017063a003400e80bf00f6000c1e9401d802e01ec3d54017802e018c09982e90059005e02d804b0a62018c01e84f524be21144238849235a465c42086f505a247cc03f806101ee0272009c013007a04d2009c017002603e409582e9091d005e010801d096e211c8cb8016803b4ce400e4021803a4ce4010803d008605bc07b81d50e5a01dc29b84b7108e465c3a386e9003a045409b95270cd1010e010801d00a600f403b818503aa06fc0e4814903ee02ec112905f05523e02010c077096e211c8cb8021064e0b2c35980290e920dfc04190b48043007401e80f7026214dc19380a2803b008400e805d00ce14dc029925f108e465c03b87470e56212c4408043038d019e37a802080bb014c01084f500ee12fa00ec53700a6008492f8847232e017400e808080bb14dc029802124be212c44088491082211c8cb8845235a13d402180870a6e06fc16d86f500fd010e04887252a5d0086010843d001a027c0df8b1f064e02d2010c03d004100ae03b80bb00fa003c800402180a614dc2bf8021001a027c03d804106f50086029853700ee00840218847232e005c0e3872b0e8e1ba40154043868e04ac2534017802e0202010c0bb004100ce8e294b5019a0782015c2590065007e78d805d003e074c0a88e7b200216447ec8e2f0056010c03a8f631442423c3dd87c70162058480185ad0452019a03ac05d03a605447ec85c30442019e7f082f51f92253c150900480bb3f6405d81f32001014604a8051025e030a018c07b26ae001a012c05d0266019a003c007004a04cc03a812b0061023e089833101350016002808e800300040028254819b001412980008197000400282508193047400040c787a20002062c211000102fe0028498817b000400281fe817700140d48000816f00143a640b58f8a0002057c0050d5502b600286a48157001434f800081530004002818a814f060400040a58cb20002051ca1f0001027e8fe8000813b0014335409b8976000204cd3770001025e00281690001024e00285e881230f1c000408b821e0002044c81f0001021e8bf8000810b00144864083800a041c0004081a706000203fd315000101f6124800080f7093c00040798c56000203bc627000101d60028cea80e70014676406d800a2bda035c00514b1019e0028a0c80c700142eb4061800a174202ec0051809016e00285b480b3115c000405588ce0002029c46b0001013e2378000809711dc0004047800a336a01ec1c1000100e60028514806b))) (q (ReplayFast.packedGroup 3 0x4bc005c005019a0032002c005025e002c00281330a92001e00b80030029001601e80050196001c00882410025004600280070002032c008400f803e02ec0078028800f012c00e800680070b040014021870e000a000c07b0001007e03c8002803b0164001401b80aa000a003c00719fd00660038d10802f001c4e84015800e29fa007c3250001002e17080008013001c5864005800a003409c8769001600240018001000e01ec007813680130034005800502721da487c812b002a019400440158006001c000807b13ee015c53a400980120384359400b80060004005800d00f604e405d8079007a4002007c0e10012) (q (ReplayFast.packedGroup 1 0x2c099801b001200040468bb32202156472780210005000600480010016001400d800300424da2004d4cf0015000e006800b0a9200240018018801b) (ReplayFast.packedGroup 0 0x7800b02661524006800700160014026800500de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37172 : (runProg 6 (evenMask 217) (s37172,get4 s37172 0) p37172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7684 u64 64),(R u1 Z3 1)⟩,⟨(R u70 Z1131 70),(R Z4963 u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1905 45),Z5671,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2680 u124 124),(R Z6758 u74 74),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z187,Z3829,Z7844,Z187⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5055 u124 124),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2081,Z5762,Z2081,Z2081⟩,⟨(R u87 Z2832 87),(R Z7140 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨Z1480,(R Z5295 u124 124),Z1480,Z1480⟩,⟨(R u107 Z2270 107),(R Z5847 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7417,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z992,(R Z4612 u124 124),Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5415 u124 124) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6416 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3314 u126 126),(R Z7563 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7774 u94 94),(R u65 Z30 65)⟩,⟨(R u87 Z1185 87),Z5004,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1979 70),(R Z5702 u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,Z6814,Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3875,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1325 26),Z5213,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5778,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7190 u74 74),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4308 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1526 26),(R Z5312 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2319 109),(R (R Z5869 u124 124) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u124 124),Z7438,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1008,(R Z4698 u124 124),Z1008,Z1008⟩,⟨Z1781,Z5463,Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z6486,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7601 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R Z7790 u64 64) u94 94),Z88⟩,⟨Z1201,Z5020,Z1201,Z1201⟩,⟨Z2035,Z5721,Z2035,Z2035⟩,⟨Z2772,(R Z6854 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z346 87),Z4061,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1408 u92 92),Z5258,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2221 43),Z5797,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2882,(R Z7232 u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z5378,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6174 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),Z7476,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z1040 u92 92),Z4927,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1851,Z5484,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z6594 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,(R Z7629 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7818,(R u65 Z130 65)⟩,⟨Z1240,(R Z5039 u124 124),Z1240,Z1240⟩,⟨(R u8 Z2058 8),(R Z5745 u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2810 u23 23),Z7069,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z481 u14 14),Z4101,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5275 u126 126),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2238 107),(R Z5821 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2930 113),(R (R Z7282 u64 64) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z959 u23 23),Z4562,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1616 87),(R Z5395 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2495 49),Z6326,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3241,Z7510,Z3241,Z3241⟩⟩,⟨⟨Z1096,Z4945,Z1096,Z1096⟩,⟨Z1877,(R (R Z5506 u124 124) u126 126),Z1877,Z1877⟩,⟨Z2651,Z6674,Z2651,Z2651⟩,⟨Z3547,(R Z7666 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7701 u94 94),(R u1 Z18 1)⟩,⟨(R u70 Z1140 70),Z4992,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1931 109),(R Z5685 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2693 49),Z6781,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3833,(R Z7850 u64 64),(R Z192 u72 72)⟩,⟨(R u26 Z1313 26),Z5198,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2089,(R Z5766 u126 126),Z2089,Z2089⟩,⟨Z2841,(R (R Z7144 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z596 80),(R Z4244 u124 124),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1503,Z5299,Z1503,Z1503⟩,⟨(R u107 Z2277 107),(R Z5854 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R Z7422 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z996,(R Z4640 u124 124),Z996,Z996⟩,⟨Z1745,Z5444,Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R Z6460 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7573,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R Z7778 u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z1189 87),Z5008,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1990 u110 110),(R Z5707 u126 126),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2749,Z6823,Z2749,Z2749⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3879,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u28 Z1365 28),(R Z5219 u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2177,Z5782,Z2177,Z2177⟩,⟨Z2869,(R Z7196 u74 74),Z2869,Z2869⟩⟩,⟨⟨(R Z776 u77 77),Z4330,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1534,Z5358,Z1534,Z1534⟩,⟨(R u109 Z2325 109),Z5972,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3073 u64 64),(R Z7455 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1019,(R Z4712 u124 124),Z1019,Z1019⟩,⟨(R u43 Z1802 43),Z5467,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R Z6498 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,Z7608,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R (R Z7795 u64 64) u94 94),(R u1 Z92 1)⟩,⟨(R u8 Z1217 8),Z5024,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2044,Z5725,Z2044,Z2044⟩,⟨(R Z2781 u126 126),Z6858,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z363 8),Z4077,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z5802,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2886,(R (R Z7239 u74 74) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u26 Z894 26),Z4520,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1600 87),Z5382,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2435,(R (R Z6198 u74 74) u94 94),Z2435,Z2435⟩,⟨(R Z3180 u64 64),Z7483,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1064 u23 23),Z4931,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1859,Z5489,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z7642 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3811,(R Z7829 u64 64),(R u8 Z152 8)⟩,⟨Z1254,Z5043,Z1254,Z1254⟩,⟨(R u8 Z2062 8),Z5749,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2815,(R Z7081 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z525 43),(R Z4110 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5279,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨Z2242,(R Z5829 u124 124),Z2242,Z2242⟩,⟨Z2946,(R (R Z7289 u64 64) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z968 87),Z4574,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1625,(R Z5400 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6336,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3250,(R Z7534 u94 94),Z3250,Z3250⟩⟩,⟨⟨Z1102,(R Z4949 u124 124),Z1102,Z1102⟩,⟨Z1881,Z5658,Z1881,Z1881⟩,⟨Z2660,Z6696,Z2660,Z2660⟩,⟨Z3591,(R Z7672 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7711 u64 64),(R u65 Z22 65)⟩,⟨(R u87 Z1177 87),Z4996,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1955,(R Z5691 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z6792 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3859,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1317 26),Z5203,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u72 72),Z5770,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2847,Z7158,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z633 45),Z4274,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5304 u124 124),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z5860 u124 124) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),Z7428,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4664 u124 124),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1768,Z5449,Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z6470,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z7577 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R Z7782 u94 94),(R u1 Z44 1)⟩,⟨(R u87 Z1193 87),Z5012,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z5711,Z2017,Z2017⟩,⟨Z2755,(R Z6830 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u8 Z307 8),Z3883,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1377,Z5248,Z1377,Z1377⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5786 u124 124) u126 126),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2874,(R (R Z7206 u74 74) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4356,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1575,Z5369,Z1575,Z1575⟩,⟨(R u45 Z2332 45),(R Z5994 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3113 45),(R Z7459 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1027,(R (R Z4724 u124 124) u126 126),Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R Z5471 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R Z6580 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,Z7618,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7803,(R u65 Z115 65)⟩,⟨(R Z1223 u23 23),Z5028,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2049,(R Z5730 u126 126),Z2049,Z2049⟩,⟨(R Z2785 u126 126),Z6872,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4084,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5267,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2229 107),(R Z5811 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,(R Z7246 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R Z930 u90 90),Z4538,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1607 87),Z5386,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6296,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,(R Z7488 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4935 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1866,Z5495,Z1866,Z1866⟩,⟨Z2628,Z6618,Z2628,Z2628⟩,⟨Z3506,(R Z7655 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3818,Z7835,(R u8 Z160 8)⟩,⟨Z1296,Z5047,Z1296,Z1296⟩,⟨Z2066,Z5753,Z2066,Z2066⟩,⟨Z2819,Z7103,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z547 107),(R Z4116 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1433 28),Z5285,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2246 43),(R (R Z5835 u124 124) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2957,(R Z7402 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u87 Z979 87),(R Z4582 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u80 Z1659 80),(R Z5405 u124 124),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2512 113),Z6356,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3262,(R (R Z7538 u64 64) u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1110,Z4955,Z1110,Z1110⟩,⟨Z1885,Z5662,Z1885,Z1885⟩,⟨Z2667,Z6733,Z2667,Z2667⟩,⟨Z3610,Z7676,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R Z7770 u94 94),(R u65 Z26 65)⟩,⟨(R u87 Z1181 87),(R Z5000 u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1967 u6 6),Z5698,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2720 113),Z6802,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3866,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5207,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5774,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2856,Z7165,Z2856,Z2856⟩⟩,⟨⟨Z741,Z4296,Z741,Z741⟩,⟨(R u26 Z1520 26),(R Z5308 u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),Z5865,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),Z7432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4684 u124 124),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1774,Z5454,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6476,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z7597 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R Z7786 u64 64) u94 94),(R u65 Z65 65)⟩,⟨(R u87 Z1197 87),Z5016,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2025,(R Z5715 u126 126),Z2025,Z2025⟩,⟨Z2760,(R Z6850 u94 94),Z2760,Z2760⟩⟩,⟨⟨(R u87 Z342 87),Z4053,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1399,Z5254,Z1399,Z1399⟩,⟨(R u43 Z2213 43),Z5791,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,(R Z7225 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,Z5374,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6028 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z7470,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z1036 u92 92),Z4921,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1837,Z5476,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R Z6586 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3467,Z7623,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7808,(R u65 Z125 65)⟩,⟨(R u87 Z1232 87),(R Z5033 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u8 Z2053 8),Z5737,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2795,(R Z6877 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4096,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u28 Z1421 28),Z5271,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2234 107),(R Z5815 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,(R (R Z7260 u74 74) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R Z934 u90 90),(R Z4543 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u87 Z1612 87),Z5390,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u80 Z2481 80),Z6304,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3236 u64 64),Z7505,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z1082 87),Z4941,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1873,(R Z5500 u124 124),Z1873,Z1873⟩,⟨Z2646,Z6658,Z2646,Z2646⟩,⟨Z3524,(R (R Z7659 u64 64) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z176,Z3825,(R Z7839 u64 64),Z176⟩,⟨(R Z1304 u90 90),(R Z5051 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2076,(R Z5758 u124 124),Z2076,Z2076⟩,⟨(R u87 Z2823 87),Z7113,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4214,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1469,(R Z5290 u126 126),Z1469,Z1469⟩,⟨(R u43 Z2250 43),(R Z5840 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2962 26),(R Z7410 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z986,Z4600,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5411,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z6384,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3310,(R Z7556 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u70 Z1124 70),Z4959,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1889,Z5667,Z1889,Z1889⟩,⟨(R Z2676 u124 124),(R Z6739 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3618,Z7680,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7686 u64 64),(R u1 Z4 1)⟩,⟨(R u70 Z1133 70),(R Z4964 u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 Z1918 109),(R Z5677 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z6760 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R Z188 u72 72),Z3830,(R Z7845 u64 64),(R Z188 u72 72)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5056 u126 126),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨(R u87 Z2833 87),(R Z7141 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u28 Z579 28),Z4232,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1489,(R Z5296 u126 126),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z5848 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7418,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z993,(R Z4616 u126 126),Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5416 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6434,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u124 124),(R Z7569 u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R Z7775 u64 64) u94 94),(R u65 Z32 65)⟩,⟨(R u87 Z1186 87),Z5005,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1982 70),(R Z5703 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2742,(R Z6817 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3876,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1326 26),Z5214,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2155,Z5779,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R Z7191 u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z750,Z4310,Z750,Z750⟩,⟨Z1528,Z5317,Z1528,Z1528⟩,⟨(R u109 Z2320 109),(R Z5870 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u28 Z3061 28),Z7442,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4700 u124 124),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1782,Z5464,Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z6488,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,(R Z7602 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7791 u94 94),(R u1 Z89 1)⟩,⟨(R u8 Z1213 8),Z5021,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2038,(R Z5722 u124 124),Z2038,Z2038⟩,⟨Z2773,(R (R Z6855 u64 64) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z348 u72 72),Z4063,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1409 u92 92),Z5259,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2222 43),Z5798,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z7234 u74 74),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4502 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1593 u23 23),(R Z5379 u124 124),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6176 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3153 u126 126),(R Z7478 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z1041 u92 92),Z4928,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,(R Z5485 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6596 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R Z7632 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z7821,Z139⟩,⟨Z1242,(R Z5040 u126 126),Z1242,Z1242⟩,⟨(R u8 Z2059 8),Z5746,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2811 u23 23),(R Z7073 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5276,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2239 107),Z5823,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R Z7285 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨Z1617,Z5396,Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6328,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,(R Z7511 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1097,Z4946,Z1097,Z1097⟩,⟨Z1878,(R Z5507 u124 124),Z1878,Z1878⟩,⟨Z2652,Z6678,Z2652,Z2652⟩,⟨Z3551,Z7667,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R Z7703 u94 94),(R u65 Z19 65)⟩,⟨(R Z1143 u94 94),Z4993,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1939,Z5688,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z6784 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3835,(R Z7851 u64 64),(R Z193 u72 72)⟩,⟨(R u26 Z1314 26),Z5199,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2092,Z5767,Z2092,Z2092⟩,⟨Z2843,(R Z7151 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z609 80),(R Z4248 u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1505,(R Z5300 u124 124),Z1505,Z1505⟩,⟨(R Z2294 u124 124),(R Z5855 u126 126),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u43 Z3002 43),(R Z7425 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u28 Z997 28),(R Z4644 u126 126),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6462,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,Z7574,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z7779 u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z1190 87),(R Z5009 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,Z5708,Z1996,Z1996⟩,⟨Z2750,Z6824,Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3880,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u28 Z1368 28),(R Z5220 u126 126),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2178,(R Z5783 u124 124),Z2178,Z2178⟩,⟨Z2871,(R Z7198 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4331,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u26 Z1537 26),(R Z5360 u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5976,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3105,(R Z7456 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1021,(R Z4716 u126 126),Z1021,Z1021⟩,⟨Z1807,Z5468,Z1807,Z1807⟩,⟨Z2574,(R Z6574 u94 94),Z2574,Z2574⟩,⟨Z3433,(R Z7611 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R (R Z7796 u64 64) u94 94),(R u1 Z100 1)⟩,⟨(R u8 Z1218 8),Z5025,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2046,Z5727,Z2046,Z2046⟩,⟨(R Z2782 u126 126),(R Z6862 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z372 8),Z4079,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5264,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2226 107),(R Z5804 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2887,(R Z7240 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z906,Z4524,Z906,Z906⟩,⟨Z1602,Z5383,Z1602,Z1602⟩,⟨(R Z2456 u64 64),(R (R Z6200 u74 74) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3181 u64 64),Z7484,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1065 u23 23),Z4932,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1862,(R Z5491 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R Z7652 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3813,(R Z7832 u64 64),(R u8 Z154 8)⟩,⟨(R u26 Z1255 26),(R Z5044 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2063,(R (R Z5750 u124 124) u126 126),Z2063,Z2063⟩,⟨Z2816,(R Z7086 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z530 43),(R Z4112 u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1430 28),(R Z5282 u124 124),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2243 43),(R Z5830 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2947,(R (R Z7291 u64 64) u74 74),Z2947,Z2947⟩⟩,⟨⟨(R u87 Z969 87),Z4576,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u28 Z1626 28),(R Z5401 u126 126),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2509 113),(R Z6346 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,(R Z7535 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1104,(R Z4950 u126 126),Z1104,Z1104⟩,⟨Z1882,Z5659,Z1882,Z1882⟩,⟨Z2661,(R Z6698 u64 64),Z2661,Z2661⟩,⟨Z3595,Z7673,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,Z7728,(R u65 Z23 65)⟩,⟨(R u87 Z1178 87),Z4997,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1964,Z5693,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6794,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5204,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R Z2100 u72 72),(R Z5771 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2850,Z7159,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z634 45),Z4276,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5305 u126 126),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2306 45),(R Z5861 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3015 43),Z7429,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z1001,Z4676,Z1001,Z1001⟩,⟨Z1769,Z5450,Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z6471,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,(R Z7579 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R Z7783 u94 94),(R u1 Z45 1)⟩,⟨(R u87 Z1194 87),Z5013,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,Z5712,Z2018,Z2018⟩,⟨Z2756,Z6833,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z309 8),Z3884,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5787 u124 124),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2875,(R Z7215 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4358 u124 124),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1576,(R Z5370 u124 124),Z1576,Z1576⟩,⟨(R u45 Z2334 45),(R Z5996 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),(R (R Z7460 u64 64) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1028,(R Z4726 u124 124),Z1028,Z1028⟩,⟨(R u107 Z1827 107),Z5472,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6582 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,Z7619,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7804,(R u65 Z116 65)⟩,⟨(R u87 Z1228 87),Z5029,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2050,Z5731,Z2050,Z2050⟩,⟨(R Z2786 u126 126),(R Z6873 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4088,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u28 Z1418 28),Z5268,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2230 107),(R Z5812 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,(R (R Z7247 u64 64) u74 74),Z2891,Z2891⟩⟩,⟨⟨(R Z931 u90 90),Z4540,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u87 Z1609 87),(R Z5387 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6298,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7492 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z1072 87),Z4936,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1867,(R Z5496 u124 124),Z1867,Z1867⟩,⟨Z2636,(R Z6628 u64 64),Z2636,Z2636⟩,⟨Z3517,(R Z7656 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3820,(R Z7836 u64 64),Z161⟩,⟨Z1299,(R Z5048 u124 124),Z1299,Z1299⟩,⟨(R u8 Z2067 8),Z5754,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2820 87),(R Z7106 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4118,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,Z5286,Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R Z5836 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,Z7405,Z2958,Z2958⟩⟩,⟨⟨(R u87 Z980 87),(R Z4584 u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u80 Z1661 80),Z5408,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2513 113),(R Z6366 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,(R Z7545 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z1113,Z4956,Z1113,Z1113⟩,⟨Z1886,Z5664,Z1886,Z1886⟩,⟨Z2670,Z6734,Z2670,Z2670⟩,⟨Z3613,(R Z7677 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7771 u94 94),(R u65 Z27 65)⟩,⟨(R u87 Z1182 87),Z5001,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1969 u6 6),(R Z5699 u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2725 113),(R Z6805 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5210,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5775,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,(R Z7166 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z746 u16 16),Z4300,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1521,Z5309,Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R (R Z5866 u124 124) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R Z7433 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1005,(R Z4688 u126 126),Z1005,Z1005⟩,⟨Z1778,Z5458,Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z6478,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,(R Z7598 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R Z7787 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1198 87),Z5017,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2026,Z5716,Z2026,Z2026⟩,⟨Z2763,(R Z6851 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z343 87),Z4055,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1401,(R Z5255 u124 124),Z1401,Z1401⟩,⟨(R u43 Z2214 43),Z5792,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R (R Z7226 u64 64) u74 74),Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4480,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,Z5375,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6136 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7473 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1037 u92 92),Z4922,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1840,(R Z5478 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z6587 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R Z7626 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7809,(R u65 Z126 65)⟩,⟨(R u87 Z1234 87),(R Z5034 u126 126),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2054,(R Z5740 u124 124),Z2054,Z2054⟩,⟨Z2804,Z6879,Z2804,Z2804⟩⟩,⟨⟨Z463,Z4097,Z463,Z463⟩,⟨(R u28 Z1422 28),Z5272,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 Z2235 107),Z5818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),(R (R Z7261 u74 74) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,(R Z4544 u124 124),Z936,Z936⟩,⟨(R u87 Z1613 87),Z5392,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2482 u110 110),Z6306,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3237,Z7506,Z3237,Z3237⟩⟩,⟨⟨(R u87 Z1083 87),Z4942,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1874,(R Z5501 u126 126),Z1874,Z1874⟩,⟨Z2647,Z6662,Z2647,Z2647⟩,⟨Z3525,Z7662,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z177,Z3826,(R Z7841 u64 64),Z177⟩,⟨(R Z1305 u90 90),(R Z5052 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2077,(R Z5759 u126 126),Z2077,Z2077⟩,⟨(R u87 Z2828 87),(R Z7117 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z557 107),Z4216,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,Z5291,Z1471,Z1471⟩,⟨(R u43 Z2251 43),Z5843,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u26 Z2965 26),Z7411,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z989,Z4604,Z989,Z989⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5412 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7557,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1125,Z4960,Z1125,Z1125⟩,⟨Z1890,Z5668,Z1890,Z1890⟩,⟨Z2677,Z6742,Z2677,Z2677⟩,⟨Z3619,(R Z7681 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7687 u64 64),(R u1 Z8 1)⟩,⟨Z1134,Z4965,Z1134,Z1134⟩,⟨(R u109 Z1924 109),Z5682,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z6779,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3831,(R Z7847 u64 64),(R Z189 u72 72)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5196,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2086,Z5764,Z2086,Z2086⟩,⟨Z2834,(R Z7142 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u28 Z581 28),Z4236,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1490,Z5297,Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R (R Z5850 u124 124) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7419,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u28 Z994 28),Z4632,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1731,(R Z5417 u126 126),Z1731,Z1731⟩,⟨Z2522,(R Z6448 u64 64),Z2522,Z2522⟩,⟨(R (R Z3316 u124 124) u126 126),Z7571,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7776 u94 94),(R u65 Z34 65)⟩,⟨(R u87 Z1187 87),Z5006,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1985 70),(R (R Z5705 u124 124) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2745,(R Z6820 u94 94),Z2745,Z2745⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3877,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1327 26),Z5216,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2175,(R Z5780 u124 124),Z2175,Z2175⟩,⟨Z2867,(R (R Z7193 u74 74) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z755 80),Z4324,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u26 Z1530 26),(R Z5324 u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2322 109),(R Z5871 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u28 Z3067 28),(R Z7443 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z1016,(R Z4704 u126 126),Z1016,Z1016⟩,⟨Z1784,Z5465,Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z6490 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R Z7603 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7792 u94 94),(R u1 Z90 1)⟩,⟨(R u8 Z1215 8),Z5022,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2041,(R Z5723 u126 126),Z2041,Z2041⟩,⟨Z2776,Z6856,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z359 8),Z4073,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1410 u92 92),Z5260,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5799 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2884,(R Z7236 u74 74),Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4504 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1594 u23 23),(R Z5380 u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6182 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3176,Z7479,Z3176,Z3176⟩⟩,⟨⟨Z1042,Z4929,Z1042,Z1042⟩,⟨Z1856,(R Z5486 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,(R Z7634 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R Z7822 u64 64),Z141⟩,⟨Z1245,Z5041,Z1245,Z1245⟩,⟨Z2060,(R Z5747 u124 124),Z2060,Z2060⟩,⟨(R Z2812 u23 23),Z7076,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),Z4104,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5277,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2240 107),(R Z5825 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),(R (R Z7286 u64 64) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z962 u23 23),Z4570,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1618 87),Z5398,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),Z6332,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3244,(R Z7532 u94 94),Z3244,Z3244⟩⟩,⟨⟨Z1099,Z4947,Z1099,Z1099⟩,⟨Z1879,Z5653,Z1879,Z1879⟩,⟨Z2653,Z6690,Z2653,Z2653⟩,⟨Z3572,Z7668,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R (R Z7704 u64 64) u94 94),(R u65 Z20 65)⟩,⟨(R u87 Z1175 87),Z4994,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1943,Z5689,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3840,(R Z7852 u64 64),Z194⟩,⟨(R u26 Z1315 26),Z5200,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2097 u72 72),Z5768,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2844,Z7152,Z2844,Z2844⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4268,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1507,(R Z5301 u126 126),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z5857 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3005 43),Z7426,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u28 Z998 28),Z4656,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1755,Z5447,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6466,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,Z7575,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7780 u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z1191 87),(R Z5010 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2006,Z5709,Z2006,Z2006⟩,⟨Z2751,Z6825,Z2751,Z2751⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R u28 Z1369 28),Z5221,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2195,(R Z5784 u126 126),Z2195,Z2195⟩,⟨Z2872,(R Z7200 u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4332,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1572,Z5363,Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5982,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),(R Z7457 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1022,Z4720,Z1022,Z1022⟩,⟨(R u107 Z1815 107),Z5469,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z6577 u94 94),Z2575,Z2575⟩,⟨Z3434,Z7614,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,Z7797,(R u1 Z102 1)⟩,⟨(R u8 Z1220 8),(R Z5026 u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2047,Z5728,Z2047,Z2047⟩,⟨Z2783,Z6867,Z2783,Z2783⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4080,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5265 u124 124),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2227 107),Z5807,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2888,(R Z7242 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z921,Z4532,Z921,Z921⟩,⟨(R u87 Z1603 87),Z5384,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2457 u16 16),(R Z6218 u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3182 u64 64),(R Z7485 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1068 u23 23),Z4933,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1863,(R Z5492 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6610,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3503,(R Z7653 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3816,Z7833,(R u8 Z158 8)⟩,⟨Z1292,(R Z5045 u126 126),Z1292,Z1292⟩,⟨(R u8 Z2064 8),(R Z5751 u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2817 87),(R Z7098 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4113 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1431 28),(R Z5283 u126 126),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2244 43),Z5831,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2950 26),(R (R Z7292 u64 64) u74 74),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z970,(R Z4578 u124 124),Z970,Z970⟩,⟨(R u28 Z1630 28),Z5402,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2510 113),(R Z6348 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3260,(R Z7536 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z1106,Z4951,Z1106,Z1106⟩,⟨Z1883,(R Z5660 u124 124),Z1883,Z1883⟩,⟨Z2664,(R Z6700 u64 64),Z2664,Z2664⟩,⟨Z3608,Z7674,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7729 u64 64),(R u65 Z24 65)⟩,⟨(R u87 Z1179 87),Z4998,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1965 u6 6),(R Z5695 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2718 113),(R Z6797 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3861,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5205 u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R Z2101 u72 72),(R Z5772 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2852,Z7161,Z2852,Z2852⟩⟩,⟨⟨Z724,Z4280,Z724,Z724⟩,⟨(R (R Z1516 u77 77) u94 94),Z5306,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2307 45),(R Z5863 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z7430,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1002,Z4680,Z1002,Z1002⟩,⟨Z1771,(R Z5451 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6472,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3352,Z7584,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R Z7784 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1195 87),Z5014,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,Z5713,Z2020,Z2020⟩,⟨Z2757,(R Z6848 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R Z326 u23 23),Z3885,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1397,Z5250,Z1397,Z1397⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z5788 u126 126),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2876,(R (R Z7218 u74 74) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4360 u124 124),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1578,Z5372,Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z6012,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),Z7464,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1031,(R Z4728 u124 124),Z1031,Z1031⟩,⟨(R u107 Z1828 107),Z5473,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2586 49),(R Z6584 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3464,Z7620,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7805,(R u65 Z117 65)⟩,⟨(R u87 Z1229 87),Z5031,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2051,Z5734,Z2051,Z2051⟩,⟨Z2787,Z6874,Z2787,Z2787⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4089,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u28 Z1419 28),Z5269,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2232 107),Z5813,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,(R (R Z7258 u74 74) u94 94),Z2892,Z2892⟩⟩,⟨⟨Z932,(R Z4541 u124 124),Z932,Z932⟩,⟨Z1610,(R Z5388 u126 126),Z1610,Z1610⟩,⟨(R u80 Z2479 80),Z6300,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3234 u64 64),(R Z7500 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1076,Z4937,Z1076,Z1076⟩,⟨Z1869,(R Z5497 u126 126),Z1869,Z1869⟩,⟨Z2642,Z6630,Z2642,Z2642⟩,⟨Z3519,(R Z7657 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z165,Z3821,Z7837,Z165⟩,⟨(R Z1301 u90 90),(R Z5049 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2068 8),Z5756,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,(R Z7109 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z551 107),Z4192,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1467,Z5287,Z1467,Z1467⟩,⟨(R u43 Z2248 43),(R Z5837 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u26 Z2959 26),Z7406,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u87 Z981 87),Z4588,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u80 Z1671 80),(R Z5409 u124 124),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2514 113),(R Z6368 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3298,Z7552,Z3298,Z3298⟩⟩,⟨⟨(R Z1119 u6 6),Z4957,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1887,Z5665,Z1887,Z1887⟩,⟨Z2673,Z6735,Z2673,Z2673⟩,⟨Z3614,Z7678,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R Z7772 u94 94),(R u65 Z28 65)⟩,⟨(R u87 Z1183 87),Z5002,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u70 Z1973 70),(R Z5700 u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2726 113),Z6806,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5211,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5776 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7169 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4304 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1523,(R (R Z5310 u124 124) u126 126),Z1523,Z1523⟩,⟨(R u45 Z2311 45),(R Z5867 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3044 107),(R Z7435 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u28 Z1006 28),Z4692,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1779,(R Z5461 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z6480,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,(R Z7599 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R Z7788 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1199 87),(R Z5018 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2029,Z5717,Z2029,Z2029⟩,⟨Z2764,(R Z6852 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,⟨Z1403,(R Z5256 u126 126),Z1403,Z1403⟩,⟨(R u43 Z2216 43),(R Z5793 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2880,(R Z7227 u74 74),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4492,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1585,Z5376,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6146,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),Z7474,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1038,Z4925,Z1038,Z1038⟩,⟨Z1849,Z5481,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R Z6588 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,Z7627,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7812,(R u65 Z127 65)⟩,⟨(R u87 Z1236 87),Z5035,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2056 8),Z5743,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2808,(R Z6880 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u26 Z469 26),Z4099,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u28 Z1423 28),Z5273,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2236 107),Z5819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),(R (R Z7263 u74 74) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z957 u23 23),Z4556,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1614,Z5393,Z1614,Z1614⟩,⟨(R u49 Z2490 49),(R Z6314 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3238,Z7507,Z3238,Z3238⟩⟩,⟨⟨Z1093,Z4943,Z1093,Z1093⟩,⟨Z1875,(R Z5503 u124 124),Z1875,Z1875⟩,⟨Z2648,(R Z6670 u64 64),Z2648,Z2648⟩,⟨Z3528,Z7663,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z181,Z3827,(R Z7842 u64 64),Z181⟩,⟨Z1306,Z5053,Z1306,Z1306⟩,⟨Z2078,Z5760,Z2078,Z2078⟩,⟨(R u87 Z2829 87),(R Z7138 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4220,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,Z5292,Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R Z5844 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7414 u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z990,Z4608,Z990,Z990⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5413 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z6404,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7560 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u70 Z1127 70),Z4961,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1892 45),(R Z5669 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),Z6743,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3620,Z7682,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7697 u94 94),(R u1 Z12 1)⟩,⟨(R u70 Z1137 70),Z4991,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1930 109),(R Z5684 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z6780,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3832,(R Z7848 u64 64),(R Z190 u72 72)⟩,⟨(R u26 Z1312 26),Z5197,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2087,(R Z5765 u124 124),Z2087,Z2087⟩,⟨Z2840,(R Z7143 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1491,Z5298,Z1491,Z1491⟩,⟨(R u107 Z2275 107),(R Z5851 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7420,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z995,Z4636,Z995,Z995⟩,⟨Z1742,Z5443,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6458 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7777 u94 94),Z35⟩,⟨(R u87 Z1188 87),Z5007,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1988 70),(R Z5706 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2748,Z6822,Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3878,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2176,(R Z5781 u126 126),Z2176,Z2176⟩,⟨Z2868,(R Z7194 u74 74),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z758 80),Z4329,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u26 Z1532 26),Z5353,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2323 109),(R (R Z5872 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u28 Z3072 28),(R Z7453 u94 94),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z1018,Z4708,Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5466,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R Z6492 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,(R (R Z7604 u64 64) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R (R Z7793 u64 64) u94 94),(R u1 Z91 1)⟩,⟨Z1216,Z5023,Z1216,Z1216⟩,⟨Z2043,Z5724,Z2043,Z2043⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z360 8),Z4075,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1411 u92 92),Z5261,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2224 43),Z5801,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2885,(R (R Z7237 u64 64) u74 74),Z2885,Z2885⟩⟩,⟨⟨Z883,Z4516,Z883,Z883⟩,⟨Z1599,Z5381,Z1599,Z1599⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6190 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7482 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1063 u23 23),Z4930,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1858,Z5488,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3810,(R Z7826 u64 64),(R u8 Z148 8)⟩,⟨(R Z1253 u72 72),Z5042,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2061,(R Z5748 u126 126),Z2061,Z2061⟩,⟨(R Z2813 u23 23),Z7078,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z522 43),Z4108,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5278,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2241 107),Z5828,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(R Z7288 u74 74),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z967 87),Z4572,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1621,Z5399,Z1621,Z1621⟩,⟨(R u113 Z2507 113),Z6334,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3248,(R Z7533 u94 94),Z3248,Z3248⟩⟩,⟨⟨Z1100,Z4948,Z1100,Z1100⟩,⟨Z1880,Z5655,Z1880,Z1880⟩,⟨Z2654,Z6694,Z2654,Z2654⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7708,(R u65 Z21 65)⟩,⟨(R u87 Z1176 87),Z4995,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1949,(R Z5690 u124 124),Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z6789,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1316 26),Z5201,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2098 u72 72),Z5769,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,Z7156,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z631 45),Z4270,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1510,Z5303,Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R Z5858 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),Z7427,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z999,(R Z4662 u124 124),Z999,Z999⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6469,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,Z7576,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R Z7781 u64 64) u94 94),(R u1 Z43 1)⟩,⟨(R u87 Z1192 87),Z5011,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2008,Z5710,Z2008,Z2008⟩,⟨Z2754,(R Z6828 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z304 8),Z3882,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨(R Z2202 u110 110),Z5785,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2873,(R (R Z7201 u64 64) u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4340,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1573,Z5368,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z5984,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3111 45),(R Z7458 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1025,(R (R Z4722 u124 124) u126 126),Z1025,Z1025⟩,⟨(R u107 Z1818 107),(R Z5470 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z6578 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7617 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7798,(R u1 Z104 1)⟩,⟨(R u8 Z1221 8),(R Z5027 u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2048,(R Z5729 u124 124),Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R Z6868 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4082,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5266 u126 126),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2228 107),(R Z5808 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R Z7244 u74 74),Z2889,Z2889⟩⟩,⟨⟨Z922,Z4536,Z922,Z922⟩,⟨Z1605,Z5385,Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6232 u64 64) u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3184 u64 64),(R Z7487 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u87 Z1070 87),(R Z4934 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1864,Z5494,Z1864,Z1864⟩,⟨Z2626,Z6614,Z2626,Z2626⟩,⟨Z3505,(R Z7654 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3817,Z7834,(R u8 Z159 8)⟩,⟨Z1293,Z5046,Z1293,Z1293⟩,⟨(R u8 Z2065 8),(R Z5752 u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2818,Z7101,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),(R Z4115 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1432 28),Z5284,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2245 43),Z5834,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2956 26),Z7399,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z971,(R Z4580 u124 124),Z971,Z971⟩,⟨(R (R Z1649 u16 16) u64 64),Z5404,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6354,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3261,(R Z7537 u94 94),Z3261,Z3261⟩⟩,⟨⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1884,(R Z5661 u126 126),Z1884,Z1884⟩,⟨Z2666,(R Z6712 u64 64),Z2666,Z2666⟩,⟨Z3609,Z7675,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R Z7732 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z1180 87),(R Z4999 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1966 u6 6),(R Z5696 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3863,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5206 u126 126),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5773,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R Z7162 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z736,Z4284,Z736,Z736⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5307 u124 124),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2308 45),(R Z5864 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),Z7431,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4682 u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1772,(R Z5452 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z6474,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7587 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R Z7785 u94 94),(R u65 Z64 65)⟩,⟨(R u87 Z1196 87),Z5015,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,(R Z5714 u124 124),Z2021,Z2021⟩,⟨Z2759,(R Z6849 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u87 Z340 87),Z3886,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1398,Z5253,Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z5789,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2877,(R Z7223 u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4368,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1579,Z5373,Z1579,Z1579⟩,⟨(R u45 Z2337 45),Z6014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3121 45),(R Z7467 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1034,(R Z4732 u126 126),Z1034,Z1034⟩,⟨Z1833,Z5474,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6585 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7622 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R Z7807 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1231 87),Z5032,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,(R Z5735 u124 124),Z2052,Z2052⟩,⟨Z2793,Z6876,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1420 28),Z5270,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2233 107),(R (R Z5814 u124 124) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R (R Z7259 u74 74) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z933 u90 90),(R Z4542 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1611,Z5389,Z1611,Z1611⟩,⟨(R u80 Z2480 80),Z6302,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3235 u64 64),(R Z7503 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1077,Z4940,Z1077,Z1077⟩,⟨Z1870,Z5499,Z1870,Z1870⟩,⟨Z2645,Z6638,Z2645,Z2645⟩,⟨Z3521,(R Z7658 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z175,Z3823,Z7838,Z175⟩,⟨(R Z1302 u90 90),Z5050,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2069 8),Z5757,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2822 87),Z7112,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4196,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1468,(R Z5289 u124 124),Z1468,Z1468⟩,⟨(R u43 Z2249 43),Z5839,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u26 Z2961 26),Z7407,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z982,Z4592,Z982,Z982⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5410 u126 126),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3299,Z7553,Z3299,Z3299⟩⟩,⟨⟨Z1122,Z4958,Z1122,Z1122⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨(R Z2675 u124 124),Z6736,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3615,Z7679,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R Z7773 u94 94),(R u65 Z29 65)⟩,⟨(R u87 Z1184 87),Z5003,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u70 Z1976 70),Z5701,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,(R Z6809 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1324 26),Z5212,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5777 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7172 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4306 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1524 26),(R Z5311 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2312 45),(R Z5868 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),Z7436,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u28 Z1007 28),Z4696,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1780,(R Z5462 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,(R Z7600 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R Z7789 u94 94),(R u65 Z71 65)⟩,⟨(R u87 Z1200 87),(R Z5019 u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2032,Z5720,Z2032,Z2032⟩,⟨Z2770,(R Z6853 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z345 87),Z4060,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1407 u92 92),Z5257,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2218 43),Z5795,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2881,(R (R Z7229 u74 74) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4493,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,Z5377,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6148,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),Z7475,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1039 u92 92),Z4926,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,Z5483,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z6590 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,Z7628,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7814 u64 64),(R u65 Z128 65)⟩,⟨Z1238,Z5038,Z1238,Z1238⟩,⟨Z2057,(R Z5744 u124 124),Z2057,Z2057⟩,⟨(R Z2809 u23 23),(R Z6883 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u26 Z475 26),Z4100,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5274 u124 124),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2237 107),(R Z5820 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z958 u23 23),Z4560,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1615 87),(R Z5394 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2491 49),(R Z6316 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3239,Z7508,Z3239,Z3239⟩⟩,⟨⟨Z1095,Z4944,Z1095,Z1095⟩,⟨Z1876,(R Z5504 u126 126),Z1876,Z1876⟩,⟨Z2650,(R Z6672 u64 64),Z2650,Z2650⟩,⟨Z3545,Z7664,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z183,Z3828,Z7843,Z183⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5054 u124 124) u126 126),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2080,Z5761,Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R Z7139 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z559,Z4224,Z559,Z559⟩,⟨Z1478,Z5294,Z1478,Z1478⟩,⟨(R u107 Z2269 107),(R Z5845 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7415,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u28 Z991 28),(R Z4610 u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5414,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6414 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7562,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1128,Z4962,Z1128,Z1128⟩,⟨(R u45 Z1904 45),(R Z5670 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2679 u124 124),(R (R Z6755 u74 74) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3632,Z7683,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37172 ok37172)
