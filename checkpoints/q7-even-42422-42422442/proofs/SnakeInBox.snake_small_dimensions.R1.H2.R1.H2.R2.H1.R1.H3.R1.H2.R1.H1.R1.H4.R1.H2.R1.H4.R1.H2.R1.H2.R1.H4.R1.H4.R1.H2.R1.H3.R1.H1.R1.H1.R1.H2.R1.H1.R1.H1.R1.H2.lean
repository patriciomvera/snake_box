import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 57349) (lf 57349)) (node (lf 123158188458128) (lf 102265856147496) (lf 123158188458128) (lf 123158188458128)) (node (lf 117111747322053) (lf 6272640657369000624136) (lf 117111747322053) (lf 117111747322053)) (lf 876645)) (node (node (lf 110512261111943) (lf 3506497) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 9297996781644673400884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130305886871749) (lf 8560081973902582349860) (lf 130305886871749) (lf 130305886871749)) (lf 7315742763)) (node (node (lf 26939175854089) (lf 3441021) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376620322962) (lf 8265096220299510841420) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085524113) (lf 134154378182736) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107241)) (node (node (lf 10671562903) (lf 105563317338136) (lf 10671562903) (lf 10671562903)) (node (lf 106115288703145) (lf 1044957719029415956) (lf 106115288703145) (lf 106115288703145)) (lf 15101272265) (lf 16980599019))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164148775) (lf 131952670539816) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 13893181639) (lf 8707691939896383438856) (lf 13893181639) (lf 13893181639)) (lf 7315693637)) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 11879620749) (lf 9298239976024551850036) (lf 11879620749) (lf 11879620749)) (node (lf 100949364644899552838074382) (lf 6789194543922755797030) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68726792429645)) (node (node (lf 14026940559) (lf 9371657637358869921808) (lf 14026940559) (lf 14026940559)) (node (lf 134702322573461) (lf 139654083887216) (lf 134702322573461) (lf 134702322573461)) (lf 102762974726248130400632852) (lf 8255332403)) (node (node (lf 10268893333) (lf 100066161770526) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 1004410480183771174) (lf 855786745484361882) (lf 855786745484361882)) (lf 1810587) (lf 16980484317))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 105565599039546) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 8707691942095406694412) (lf 128106595147913) (lf 128106595147913)) (lf 7449944167)) (node (node (lf 5167521805) (lf 3408225) (lf 5167521805) (lf 5167521805)) (node (lf 1369155863667154984) (lf 112162668904506) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 44535523155985) (lf 7010591507102250238000) (lf 44535523155985) (lf 44535523155985)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 102264245534736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1071979315988381704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 974931) (lf 13724904574675183108148)) (node (node (lf 12550660251) (lf 9371810767442782191646) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 1044957720908464176) (lf 69823216672799) (lf 69823216672799)) (lf 8389369941) (lf 17114833137))) (node (node (node (lf 1122313) (lf 3277107) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 1687630) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893197963) (lf 101165002326036) (lf 13893197963) (lf 13893197963)) (lf 13282160193960349040680)) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289668611578937106450) (lf 7600977402648716738632) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 62128917192721) (lf 129754720993336) (lf 62128917192721) (lf 62128917192721)) (lf 1144046262788341966)) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 1004399483456716814) (lf 35737953558581) (lf 35737953558581)) (lf 2023647) (lf 8523800631)) (node (node (lf 8191210140077751713934) (lf 105564391079976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 1062972120760156228) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 778271) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 3440913) (lf 155659) (lf 155659)) (node (lf 1315106069458231300) (lf 7527172394363048755240) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 125908377247941) (lf 8560036922513145774088) (lf 125908377247941) (lf 125908377247941)) (lf 1594336947366314084)) (node (node (lf 110511187370117) (lf 3260741) (lf 110511187370117) (lf 110511187370117)) (node (lf 163834346430474) (lf 109963242962996) (lf 163834346430474) (lf 163834346430474)) (node (lf 8707854109071898132676) (lf 101166076067876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040960235)) (node (node (lf 44533509398541) (lf 3359103) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864371) (lf 138552156323916) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855446076609906966672) (lf 130857722298476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175194345)) (node (node (lf 12282159251) (lf 8855364980474223640600) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992472) (lf 1004393987374891044) (lf 864792845495992472) (lf 864792845495992472)) (lf 761931) (lf 17114816699))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 116560312827956) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 8560226073697495678984) (lf 13893165191) (lf 13893165191)) (lf 6778560549)) (node (node (lf 2885804043) (lf 3391829) (lf 2885804043) (lf 2885804043)) (node (lf 96768433094796) (lf 9371783759039157452854) (lf 96768433094796) (lf 96768433094796)) (node (lf 113813078204559) (lf 7674674288259443916838) (lf 113813078204559) (lf 113813078204559)) (lf 16980484331)) (node (node (lf 14026940557) (lf 98965710602256) (lf 14026940557) (lf 14026940557)) (node (lf 134702322458773) (lf 1004380791356112904) (lf 134702322458773) (lf 134702322458773)) (lf 134704738771093) (lf 16443662515)) (node (node (lf 12416393353) (lf 123155906297886) (lf 12416393353) (lf 12416393353)) (node (lf 1126002723126591642) (lf 1004403883382341674) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1728715) (lf 14093884496544902398014))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 1523770) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 134149814779916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 6912794663)) (node (node (lf 13758472331) (lf 3514795) (lf 13758472331) (lf 13758472331)) (node (lf 11879653521) (lf 131953878499386) (lf 11879653521) (lf 11879653521)) (node (lf 62128917192783) (lf 104465416306736) (lf 62128917192783) (lf 62128917192783)) (lf 69826438324303)) (node (node (lf 1677893637) (lf 112159850332176) (lf 1677893637) (lf 1677893637)) (node (lf 135802505339063) (lf 1004384090159480844) (lf 135802505339063) (lf 135802505339063)) (lf 581655) (lf 139104664461525)) (node (node (lf 1279072873453092876) (lf 9371864810638310735902) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691372703) (lf 1004407182856798264) (lf 106115691372703) (lf 106115691372703)) (lf 1024093) (lf 17114734785))) (node (node (node (lf 40133852274697) (lf 3408183) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289447) (lf 131956428636256) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 134150351650836) (lf 59928551710789) (lf 59928551710789)) (lf 128108608430249)) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619602099) (lf 8265069196502723313736) (lf 102816619602099) (lf 102816619602099)) (node (lf 132505178595533) (lf 8781587028970692018232) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946257)) (node (node (lf 954862087250813074) (lf 112160387203096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772715033) (lf 1004410478573158414) (lf 31339772715033) (lf 31339772715033)) (lf 2023575) (lf 17114783927)) (node (node (lf 12953313425) (lf 139649252048936) (lf 12953313425) (lf 12953313425)) (node (lf 1441187619047669808) (lf 1071984269629177960) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1826975) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1204357) (lf 1204357)) (node (lf 11342749829) (lf 9298086847040151207976) (lf 11342749829) (lf 11342749829)) (node (lf 954875284611965060) (lf 9002776794681489833992) (lf 954875284611965060) (lf 954875284611965060)) (lf 1925351)) (node (node (lf 110512261177481) (lf 3424585) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167022219) (lf 9298077846437966217268) (lf 129205167022219) (lf 129205167022219)) (node (lf 8707854107422429315212) (lf 104464611000356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846282987)) (node (node (lf 10035389090457605750792) (lf 3473791) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 942163) (lf 9003083072441500418116) (lf 942163) (lf 942163)) (lf 132507057856721)) (node (node (lf 6715326495144419672198) (lf 138548666662936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957909018) (lf 1004407181514620964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1007691) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3522847) (lf 11074084997) (lf 11074084997)) (node (lf 126456052383911) (lf 138550545711156) (lf 126456052383911) (lf 126456052383911)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (lf 15638241445)) (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 129753781928076) (lf 112162400469046) (lf 129753781928076) (lf 129753781928076)) (node (lf 8191291231262545068174) (lf 8781587019075087368230) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104396091597)) (node (node (lf 7674638247921714299016) (lf 116557896908816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002839869819446395028) (lf 1004393985495842824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8117540287063797563540) (lf 2007157)) (node (node (lf 1269787) (lf 7379508364282998194206) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 1004417077522071594) (lf 35738356244511) (lf 35738356244511)) (lf 1663131) (lf 17114816759))) (node (node (node (lf 11208302727) (lf 3326251) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 1572928) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 9003056020057410568204) (lf 1663051) (lf 1663051)) (lf 15638257831)) (node (node (lf 13758472325) (lf 3309923) (lf 13758472325) (lf 13758472325)) (node (lf 16174686353) (lf 109964048269376) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 8560226095687728234544) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735783)) (node (node (lf 5704425477) (lf 131951059927056) (lf 5704425477) (lf 5704425477)) (node (lf 135802505322675) (lf 1004407179904008204) (lf 135802505322675) (lf 135802505322675)) (lf 1827033) (lf 1135041812513980628)) (node (node (lf 1302559) (lf 131951999451166) (lf 1302559) (lf 1302559)) (node (lf 140200551866551) (lf 14966980688) (lf 140200551866551) (lf 140200551866551)) (lf 14832804045) (lf 16980385985))) (node (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 138554572243056) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 6789149506826970382372) (lf 44535388872717) (lf 44535388872717)) (lf 1080992019110461640)) (node (node (lf 927820697673220230) (lf 3277173) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213615283) (lf 8855446071655795523656) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858284177) (lf 129755123646526) (lf 114912858284177) (lf 114912858284177)) (lf 62129856716849)) (node (node (lf 1677910035) (lf 138548666662936) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 1071979316391034894) (lf 35737953443865) (lf 35737953443865)) (lf 5973385289) (lf 8523849851)) (node (node (lf 15100747921) (lf 7822239234749645635624) (lf 15100747921) (lf 15100747921)) (node (lf 12953575601) (lf 6789032397843495747592) (lf 12953575601) (lf 12953575601)) (lf 1585320401457348696) (lf 3547567)))) (node (node (node (node (lf 80273610948740) (lf 3522841) (lf 80273610948740) (lf 80273610948740)) (node (lf 12148056197) (lf 9371900844932887904296) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 8707664918298619166728) (lf 1630279) (lf 1630279)) (lf 1876069)) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906250923) (lf 9371873829932193398836) (lf 15906250923) (lf 15906250923)) (node (lf 100949364644900102929465414) (lf 8560226089090658467876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9224444023324234301610)) (node (node (lf 97316511015053) (lf 83572547584016) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740197) (lf 131956428636256) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 9003074071839315427408) (lf 1744981) (lf 1744981)) (lf 16174948529)) (node (node (lf 10330573011789929414664) (lf 6862945487022662680606) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610995) (lf 1004399485067329574) (lf 138001528610995) (lf 138001528610995)) (lf 1827037) (lf 1711436586065756252))) (node (node (node (lf 13221601413) (lf 3260709) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 96766418878476) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443547845)) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 139650191573046) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 9002893906963499352106) (lf 1712209) (lf 1712209)) (lf 16980484325)) (node (node (lf 10403094675) (lf 139647641436176) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 14966390792) (lf 34638441930791) (lf 34638441930791)) (lf 729171) (lf 68727329300533)) (node (node (lf 483355) (lf 6863008537417445982238) (lf 483355) (lf 483355)) (node (lf 69823350956063) (lf 11811840048) (lf 69823350956063) (lf 69823350956063)) (lf 6510321749) (lf 17114783935))) (node (node (node (lf 13355835527) (lf 3326257) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 131955086458956) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 96766553096206) (lf 13893214411) (lf 13893214411)) (lf 15503777959)) (node (node (lf 17043571204103) (lf 3260777) (lf 17043571204103) (lf 17043571204103)) (node (lf 1080969475564830864) (lf 116561118134336) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62127843418129) (lf 104465953177656) (lf 62127843418129) (lf 62127843418129)) (lf 140203773452495)) (node (node (lf 117108257235091) (lf 6862900447727854010392) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 1062972117002059788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728711) (lf 1135041811574325428)) (node (node (lf 10551960982613777367054) (lf 9372080983420424912926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019871287689374) (lf 1004410481794383934) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1826911) (lf 139654889996480))) (node (node (node (lf 92918464454791) (lf 3350935) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344237589254090412032012) (lf 6567806592340562624548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1080992018976014504)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 837769598330101906) (lf 139651399532616) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912724066449) (lf 127556503011396) (lf 114912724066449) (lf 114912724066449)) (lf 62129454063665)) (node (node (lf 2080563219) (lf 100065759117336) (lf 2080563219) (lf 2080563219)) (node (lf 101717107974297) (lf 14161182740) (lf 101717107974297) (lf 101717107974297)) (lf 5973286937) (lf 8523833451)) (node (node (lf 123155906756752) (lf 9371765736944066543656) (lf 123155906756752) (lf 123155906756752)) (node (lf 1613893) (lf 78074452492296) (lf 1613893) (lf 1613893)) (lf 1843421) (lf 3293449))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 9371783751342576058408) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 6494001586253917896712) (lf 125907840344261) (lf 125907840344261)) (lf 942181)) (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 9371783757939645825076) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 97867541135396) (lf 130306155323533) (lf 130306155323533)) (lf 7449960523)) (node (node (lf 44533509398543) (lf 3473789) (lf 44533509398543) (lf 44533509398543)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 129757942218856) (lf 132505178546321) (lf 132505178546321)) (lf 16175194349)) (node (node (lf 10268893319) (lf 7600977376260437671960) (lf 10268893319) (lf 10268893319)) (node (lf 106115288703129) (lf 1062965520469164052) (lf 106115288703129) (lf 106115288703129)) (lf 15101272217) (lf 16980598971))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368224616454) (lf 138549740404776) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15503794375) (lf 114358336749576) (lf 15503794375) (lf 15503794375)) (lf 7315693605)) (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 15906250917) (lf 138550545711156) (lf 15906250917) (lf 15906250917)) (node (lf 114912858300559) (lf 96768163708966) (lf 114912858300559) (lf 114912858300559)) (lf 13429788193594314408036)) (node (node (lf 9731940489) (lf 92368640737296) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 139654889193596) (lf 101716973625493) (lf 101716973625493)) (lf 134705007239381) (lf 111830139851395719213236274)) (node (node (lf 10268893321) (lf 102265185058846) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078634) (lf 1004417077253636134) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1827019) (lf 1139548161054703836))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 116560715481146) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 8781478918390379118604) (lf 128107132035269) (lf 128107132035269)) (lf 7047274535)) (node (node (lf 9887797105876965343236) (lf 3440993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660448272) (lf 113262180548666) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750412361) (lf 7674674293757002055728) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574827)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1099000913752653832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 679959) (lf 139104664576213)) (node (node (lf 12550627475) (lf 109961766567966) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 1071979318672736304) (lf 106115691405495) (lf 106115691405495)) (lf 761941) (lf 17114833121))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335525) (lf 123159530176596) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053955576194228362) (lf 9002839851673342902292) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 108807456308923179341512744)) (node (node (lf 113809185431691) (lf 3342701) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920815357227335731) (lf 8265060189303468556360) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 101553901350691461164236816) (lf 134152767569976) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1144045712696983758)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 1004403881503293454) (lf 31339772813337) (lf 31339772813337)) (lf 1826967) (lf 17114783987)) (node (node (lf 10671562897) (lf 113260972589096) (lf 10671562897) (lf 10671562897)) (node (lf 1441187619047669808) (lf 1062972121565462608) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1843423) (lf 3227907)))) (node (node (node (node (lf 1161938600137375748) (lf 3490065) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348927599102173188) (lf 109962437656616) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 117111747289221) (lf 8707610875103090622472) (lf 117111747289221) (lf 117111747289221)) (lf 1892581)) (node (node (lf 110512261111941) (lf 3293509) (lf 110512261111941) (lf 110512261111941)) (node (lf 1342130966965346314) (lf 9371846808334429126708) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8117504253868195217548) (lf 7674674287159932289060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846266603)) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 139651667968076) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906933904) (lf 134156257230956) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175194321)) (node (node (lf 10671546503) (lf 116558433779736) (lf 10671546503) (lf 10671546503)) (node (lf 864792845495894168) (lf 1004399484933111844) (lf 864792845495894168) (lf 864792845495894168)) (lf 1007709) (lf 16846315707))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 127004935774343) (lf 123157382692916) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503777927) (lf 9003074032256896827400) (lf 15503777927) (lf 15503777927)) (lf 15906709733)) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 129754184630436) (lf 7527136373262611120182) (lf 129754184630436) (lf 129754184630436)) (node (lf 131405532717199) (lf 8560118003799113007142) (lf 131405532717199) (lf 131405532717199)) (lf 15906726093)) (node (node (lf 11879456905) (lf 100065222246416) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 950340894362599432) (lf 828761849185206420) (lf 828761849185206420)) (lf 121510330671253) (lf 16577880243)) (node (node (lf 14563877001) (lf 1294366) (lf 14563877001) (lf 14563877001)) (node (lf 9224227823600260169882) (lf 14966669354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056403) (lf 14093884496544365527102))) (node (node (node (lf 2617368583) (lf 3244331) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 8707800028486463782924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040927463)) (node (node (lf 9731940485) (lf 3539297) (lf 9731940485) (lf 9731940485)) (node (lf 16174686377) (lf 9298239979323086733370) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412305) (lf 114361021104176) (lf 53331750412305) (lf 53331750412305)) (lf 69826438291535)) (node (node (lf 3556974613) (lf 113259361976336) (lf 3556974613) (lf 3556974613)) (node (lf 101717107859607) (lf 1004393985764278284) (lf 101717107859607) (lf 101717107859607)) (lf 974871) (lf 139104664461493)) (node (node (lf 156136825372692) (lf 113260301500446) (lf 156136825372692) (lf 156136825372692)) (node (lf 140200686117047) (lf 1044957721445335096) (lf 140200686117047) (lf 140200686117047)) (lf 15101305045) (lf 17114603713))) (node (node (node (lf 40134926016521) (lf 3178809) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160359) (lf 1835104) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 6272640672762163413028) (lf 42336231399437) (lf 42336231399437)) (lf 132506789388457)) (node (node (lf 113810124955787) (lf 3482023) (lf 113810124955787) (lf 113810124955787)) (node (lf 100617462112403) (lf 8855365006862502707272) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858316945) (lf 8707908139066776682552) (lf 114912858316945) (lf 114912858316945)) (lf 62129856946225)) (node (node (lf 954862087049461892) (lf 123155503644696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 1004417075643023374) (lf 35737953542185) (lf 35737953542185)) (lf 9076798002143725928598) (lf 16577781943)) (node (node (lf 15100797073) (lf 8264952085320225423400) (lf 15100797073) (lf 15100797073)) (node (lf 175926222979120) (lf 1099005867393450088) (lf 175926222979120) (lf 175926222979120)) (lf 1843297) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 9371873823335123632168) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878649892996) (lf 6789194527430081380360) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1990887)) (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344099466) (lf 9371864822732938641460) (lf 128655344099466) (lf 128655344099466)) (node (lf 8707854109071898083468) (lf 129753378816036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943819)) (node (node (lf 10035389090457605734408) (lf 3506559) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 139651802185806) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 8707908152260916215888) (lf 1745107) (lf 1745107)) (lf 16175177905)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 1044957720103157796) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 614427) (lf 68727732084845))) (node (node (node (lf 13221568645) (lf 3178789) (lf 13221568645) (lf 13221568645)) (node (lf 126455112851590) (lf 102266795671606) (lf 126455112851590) (lf 126455112851590)) (node (lf 44535120437257) (lf 7674584201973245181964) (lf 44535120437257) (lf 44535120437257)) (lf 16443613413)) (node (node (lf 11476787339) (lf 3539287) (lf 11476787339) (lf 11476787339)) (node (lf 129754184581260) (lf 116560447045686) (lf 129754184581260) (lf 129754184581260)) (node (lf 8781650092566125297806) (lf 9003074048749571244070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980517101)) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296204436) (lf 1004396184519131144) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9003002018649834406036) (lf 68727329415253)) (node (node (lf 253979) (lf 7600869293167915466782) (lf 253979) (lf 253979)) (node (lf 69823350956091) (lf 1044957720505810986) (lf 69823350956091) (lf 69823350956091)) (lf 2056347) (lf 17114816751))) (node (node (node (lf 13355786375) (lf 3178801) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 9003083041655174840332) (lf 5302231115) (lf 5302231115)) (lf 16040911047)) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751733905) (lf 9371846814931498893376) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388905489) (lf 101167015591986) (lf 44535388905489) (lf 44535388905489)) (lf 132507192058063)) (node (node (lf 5704687637) (lf 138548129792016) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 1004410478438940684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1777863) (lf 1135041812513980596)) (node (node (lf 10551960965571011592206) (lf 9298239963929923944478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866527) (lf 15571083368) (lf 140200551866527) (lf 140200551866527)) (lf 16980353237) (lf 16175079617))) (node (node (node (lf 79791760605869320014209030) (lf 3391803) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521225897) (lf 2064508) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162573) (lf 91270471270436) (lf 59928820162573) (lf 59928820162573)) (lf 1080992019110461608)) (node (node (lf 927828394321764490) (lf 3252619) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816619585683) (lf 123158724870216) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573265) (lf 130854635290686) (lf 123709085573265) (lf 123709085573265)) (lf 62129722695761)) (node (node (lf 2080579607) (lf 139648178307096) (lf 2080579607) (lf 2080579607)) (node (lf 11511025036863824265240) (lf 1004396185324437524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 5973385241) (lf 8389615723)) (node (node (lf 15101075609) (lf 8264961092519480180776) (lf 15101075609) (lf 15101075609)) (node (lf 1581247) (lf 76974940848136) (lf 1581247) (lf 1581247)) (lf 1585320401457348688) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3375389) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 123156577386536) (lf 15369412773) (lf 15369412773)) (node (lf 5302198343) (lf 101164197019656) (lf 5302198343) (lf 5302198343)) (lf 7315726437)) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11476967565) (lf 8855446060660679245876) (lf 11476967565) (lf 11476967565)) (node (lf 100948774286038799349235726) (lf 8707800041680603316260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1941613)) (node (node (lf 114908697059469) (lf 86871082516496) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 138553498501216) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9003074085033454960744) (lf 64327135043605) (lf 64327135043605)) (lf 8892402629997261095088)) (node (node (lf 10330573028832560988180) (lf 7084306415907579953182) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 1004403883113906214) (lf 105015911211163) (lf 105015911211163)) (lf 1810643) (lf 1711436586065690716))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 1490998) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 101164465455116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547813)) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 7527136375461634375738) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523156041) (lf 9002947950159027896362) (lf 44535523156041) (lf 44535523156041)) (lf 15906676941)) (node (node (lf 12013707411) (lf 8264952072126085890064) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 1004407179635572744) (lf 34638441930775) (lf 34638441930775)) (lf 729159) (lf 68727329169461)) (node (node (lf 3959676955) (lf 100066161770526) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 14161412144) (lf 34638576148511) (lf 34638576148511)) (lf 6510321741) (lf 17114718399))) (node (node (node (lf 11208417415) (lf 3162419) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 1671244) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 134149948997646) (lf 15772262603) (lf 15772262603)) (lf 9076870068535266164902)) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 107764488110136) (lf 62128917192777) (lf 62128917192777)) (lf 1144046262788374758)) (node (node (lf 117110136283283) (lf 86871619387416) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1071979316256817164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2023635) (lf 2023543)) (node (node (lf 10671579279) (lf 98967321215016) (lf 10671579279) (lf 10671579279)) (node (lf 1144019871287656606) (lf 1044957721847988286) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 794719) (lf 139654084690112))) (node (node (node (lf 110510650499207) (lf 3375425) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 9371765743541136310324) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947084) (lf 7674611236765148987428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1925227)) (node (node (lf 9346855575561) (lf 3375485) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620331187) (lf 8265069198701746569292) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 132506252353741) (lf 127557308317776) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488510992464)) (node (node (lf 2080563207) (lf 102264782405656) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719529) (lf 1004407180440879124) (lf 106115288719529) (lf 106115288719529)) (lf 15101272277) (lf 8523833403)) (node (node (lf 123158188507288) (lf 7084387486198430908456) (lf 123158188507288) (lf 123158188507288)) (node (lf 46734412161093) (lf 6125057697579801018376) (lf 46734412161093) (lf 46734412161093)) (lf 1843417) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 155653) (lf 155653)) (node (lf 1315079681179164676) (lf 105564391079976) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125908377215173) (lf 6567788562548890320904) (lf 125908377215173) (lf 125908377215173)) (lf 876647)) (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 163831125205002) (lf 105565196386356) (lf 163831125205002) (lf 163831125205002)) (node (lf 130306960629957) (lf 7674647265562168016932) (lf 130306960629957) (lf 130306960629957)) (lf 7449960491)) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 8855446073854818779212) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966728) (lf 130857453863016) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107217)) (node (node (lf 12282175639) (lf 8855355973274968883224) (lf 12282175639) (lf 12282175639)) (node (lf 101716973658265) (lf 1062972117538930708) (lf 101716973658265) (lf 101716973658265)) (lf 14564270233) (lf 17114816755))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764806) (lf 139649252048936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13490512007) (lf 127552476479496) (lf 13490512007) (lf 13490512007)) (lf 7852564549)) (node (node (lf 2885787659) (lf 3211601) (lf 2885787659) (lf 2885787659)) (node (lf 15906250893) (lf 139650057355316) (lf 15906250893) (lf 15906250893)) (node (lf 131405666967695) (lf 8560081975002093977638) (lf 131405666967695) (lf 131405666967695)) (lf 13429734148749317144652)) (node (node (lf 114908697043081) (lf 7600815242275805528080) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 1826899) (lf 134702591025317) (lf 134702591025317)) (lf 121510599237781) (lf 16577896691)) (node (node (lf 10268876937) (lf 105563719991326) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 1044957720237375526) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2056415) (lf 2089087))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 123157785346106) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 104463000387596) (lf 128106595131529) (lf 128106595131529)) (lf 7449927751)) (node (node (lf 9731940491) (lf 3473761) (lf 9731940491) (lf 9731940491)) (node (lf 1369155863667154960) (lf 116560715481146) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843434569) (lf 8560118009296671146032) (lf 62127843434569) (lf 62127843434569)) (lf 69826572574823)) (node (node (lf 1677893651) (lf 9371810759746200797200) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957927) (lf 1004380791624548364) (lf 101717107957927) (lf 101717107957927)) (lf 778263) (lf 139104664576181)) (node (node (lf 12550627467) (lf 9371846796239801221150) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 14966734898) (lf 106115691405471) (lf 106115691405471)) (lf 8389369933) (lf 17114833089))) (node (node (node (lf 22541666164743) (lf 3326259) (lf 22541666164743) (lf 22541666164743)) (node (lf 92919941079177) (lf 1736788) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 104463537258516) (lf 1679437) (lf 1679437)) (lf 13282128667113555558440)) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920813158069854226) (lf 8855355999663247949896) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 114912858317001) (lf 8560226100085774745656) (lf 114912858317001) (lf 114912858317001)) (lf 1974385)) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558569) (lf 14966439950) (lf 35737953558569) (lf 35737953558569)) (lf 2023623) (lf 16577880247)) (node (node (lf 12953313433) (lf 123156577386536) (lf 12953313433) (lf 12953313433)) (node (lf 175926223028280) (lf 1071979320820219984) (lf 175926223028280) (lf 175926223028280)) (lf 1827023) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 1315106070263537668) (lf 112161460944936) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125907840311429) (lf 6567806576947399835656) (lf 125907840311429) (lf 125907840311429)) (lf 1925349)) (node (node (lf 92919001391241) (lf 3342661) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550758539) (lf 8265060178308352278580) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 8560118002699601379364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726091)) (node (node (lf 10035244958226898321416) (lf 3408255) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412517) (lf 8265096221399022469198) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609772716176) (lf 134156391448686) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175194289)) (node (node (lf 12282224791) (lf 123155503644696) (lf 12282224791) (lf 12282224791)) (node (lf 864792845361676440) (lf 1004403882979688484) (lf 864792845361676440) (lf 864792845361676440)) (lf 761883) (lf 16846250171))) (node (node (node (lf 9463472261) (lf 3473695) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 131953475846196) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035941177416278150) (lf 78074720927756) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16443580645)) (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280492531852) (lf 105565330604086) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131405532684431) (lf 9002893904764476096550) (lf 131405532684431) (lf 131405532684431)) (lf 139104396091621)) (node (node (lf 14026940553) (lf 102264245534736) (lf 14026940553) (lf 14026940553)) (node (lf 1098979476296319140) (lf 1004384089891045384) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 134704470204565) (lf 16846315699)) (node (node (lf 14564139161) (lf 138549069316126) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 1004407181917274154) (lf 1564735) (lf 1564735)) (lf 1728667) (lf 14093884494345342271550))) (node (node (node (lf 9597689991) (lf 3260715) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 139650460008506) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 8781587004781436207116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577798375)) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460881) (lf 138550948364346) (lf 12953460881) (lf 12953460881)) (node (lf 62127843434513) (lf 127555160834096) (lf 62127843434513) (lf 62127843434513)) (lf 140203907735787)) (node (node (lf 5704458261) (lf 116557896908816) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669479) (lf 14966423564) (lf 135802102669479) (lf 135802102669479)) (lf 103367511432038938879508502) (lf 139104664330421)) (node (node (lf 156136825372684) (lf 116558836432926) (lf 156136825372684) (lf 156136825372684)) (node (lf 140200686117023) (lf 14966833214) (lf 140200686117023) (lf 140200686117023)) (lf 15101305037) (lf 16980517089))) (node (node (node (lf 40134926082057) (lf 3211577) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 6494001601647080685604) (lf 59928551710733) (lf 59928551710733)) (lf 128108474212521)) (node (node (lf 711647915559436422) (lf 3506547) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133602945179827) (lf 8265096218100487585864) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573321) (lf 8781713129760258621496) (lf 123709085573321) (lf 123709085573321)) (lf 62129856913489)) (node (node (lf 954862087250813060) (lf 131951596797976) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 1044957718626762766) (lf 35737953542169) (lf 35737953542169)) (lf 1777753) (lf 1144050111280365750)) (node (node (lf 15101075615) (lf 9297969753449839362088) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 1071986468652433516) (lf 12953575609) (lf 12953575609)) (lf 12986944728738600517712) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 116559507521576) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276696404100) (lf 96766150443016) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1990891)) (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879669925) (lf 8265069185507607035956) (lf 11879669925) (lf 11879669925)) (node (lf 1695823) (lf 134151425392676) (lf 1695823) (lf 1695823)) (lf 16040943787)) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 8781695128555888640080) (lf 1990867) (lf 1990867)) (lf 16175145169)) (node (node (lf 31337759285257) (lf 92369580261406) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104749883086422042) (lf 1071979317867429924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1007643) (lf 14020088513050675347548))) (node (node (node (lf 10000375941) (lf 3195173) (lf 10000375941) (lf 10000375941)) (node (lf 126456052375686) (lf 105565330604086) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 9002758782482003574796) (lf 57729259970569) (lf 57729259970569)) (lf 15906676933)) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 8707664936990316838954) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175177933)) (node (node (lf 3422773267) (lf 1179664) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 1004399483054063624) (lf 1499191) (lf 1499191)) (lf 9002984002601856041108) (lf 68727329415221)) (node (node (lf 221203) (lf 8855247890182446678046) (lf 221203) (lf 221203)) (node (lf 35738356211743) (lf 1099000916034355242) (lf 35738356211743) (lf 35738356211743)) (lf 9224371956932425629850) (lf 17114816703))) (node (node (node (lf 10134610055) (lf 3211569) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 112163608428616) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181295691) (lf 7674584203072756809742) (lf 7181295691) (lf 7181295691)) (lf 16040911015)) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 112163071557696) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192781) (lf 104465550524466) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735759)) (node (node (lf 83418980840614172431630340) (lf 139647641436176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1004417075508805644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023641) (lf 1135041812513849524)) (node (node (lf 10551960982613777399830) (lf 138549069316126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551833759) (lf 15839518828) (lf 140200551833759) (lf 140200551833759)) (lf 16980353229) (lf 139654890127584))) (node (node (node (lf 79791760605869320014209028) (lf 3506491) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289417) (lf 2080894) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 7674593222366639472676) (lf 59928551661581) (lf 59928551661581)) (lf 1049465172316979368)) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213631667) (lf 131954818023496) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 134153170223166) (lf 123709085556937) (lf 123709085556937)) (lf 62129722695729)) (node (node (lf 1677910023) (lf 98966247473176) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719541) (lf 950356288330924052) (lf 106115288719541) (lf 106115288719541)) (lf 6510288969) (lf 8389615675)) (node (node (lf 15101075601) (lf 100066832859176) (lf 15101075601) (lf 15101075601)) (node (lf 1581241) (lf 7674476113383164837896) (lf 1581241) (lf 1581241)) (lf 1585320401457315920) (lf 3211529)))) (node (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (node (lf 1026919682362613892) (lf 9298167911833444024360) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4899528711) (lf 7674674271766769500168) (lf 4899528711) (lf 4899528711)) (lf 7047258149)) (node (node (lf 7379454317793767399558) (lf 3490125) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906201765) (lf 123157382692916) (lf 15906201765) (lf 15906201765)) (node (lf 100949364644900102929465358) (lf 9002947946860493013028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68726792478797)) (node (node (lf 9731956873) (lf 6641539514444890226704) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 139653010145376) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 9003083094431732973676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8255348851)) (node (node (lf 10330573028832560988168) (lf 92369580261406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 14966636582) (lf 138001528610987) (lf 138001528610987)) (lf 1810635) (lf 1711436585663037532))) (node (node (node (lf 13221666949) (lf 3326245) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 138550679928886) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 7674674273965792755724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15369543845)) (node (node (lf 1140957195) (lf 3318163) (lf 1140957195) (lf 1140957195)) (node (lf 62126769446929) (lf 105565599039546) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412365) (lf 9003083058147849257002) (lf 53331750412365) (lf 53331750412365)) (lf 16980484301)) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 65425170178103) (lf 1044957718224109576) (lf 65425170178103) (lf 65425170178103)) (lf 974937) (lf 64328208916533)) (node (node (lf 10671579283) (lf 102265185058846) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 14966718512) (lf 69823216705591) (lf 69823216705591)) (lf 8389402717) (lf 140204310388927))) (node (node (node (lf 13356032135) (lf 3195187) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 139651667968076) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 90169885884436) (lf 13758980235) (lf 13758980235)) (lf 1908841)) (node (node (lf 43432789794823) (lf 3178861) (lf 43432789794823) (lf 43432789794823)) (node (lf 32439284441139) (lf 131954281152576) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750363153) (lf 114361557975096) (lf 53331750363153) (lf 53331750363153)) (lf 1080995317913796814)) (node (node (lf 99516071190661) (lf 9297870665461944008728) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 1099000914021089292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728663) (lf 8523800691)) (node (node (lf 12819095695) (lf 100066832859176) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 1071979319612260414) (lf 1581121) (lf 1581121)) (lf 778319) (lf 138554573062336))) (node (node (node (lf 92919001325703) (lf 3408193) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 8855274923874838855732) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939107644646129676) (lf 8707628904894762926116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449976939)) (node (node (lf 26939175854093) (lf 3391869) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 8855365009061525962828) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556881) (lf 129756331606096) (lf 123709085556881) (lf 123709085556881)) (lf 13577312605488510795824)) (node (node (lf 3691241495) (lf 9371783742546483036184) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719513) (lf 950373880517230612) (lf 106115288719513) (lf 106115288719513)) (lf 14564368585) (lf 17114833147)) (node (node (lf 123158188507280) (lf 7600896320263237877800) (lf 123158188507280) (lf 123158188507280)) (node (lf 11953940561512800755716) (lf 6567779555349635563528) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1843409) (lf 3244301))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 90119) (lf 90119)) (node (lf 1315106070263562277) (lf 9371810772940340330536) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 117111478853765) (lf 6789149491433807593480) (lf 117111478853765) (lf 117111478853765)) (lf 942183)) (node (node (lf 92919001325701) (lf 3195205) (lf 92919001325701) (lf 92919001325701)) (node (lf 163834346553387) (lf 8265042163909842763828) (lf 163834346553387) (lf 163834346553387)) (node (lf 130305886822541) (lf 8707664933691781955620) (lf 130305886822541) (lf 130305886822541)) (lf 7181262891)) (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579221) (lf 131955086458956) (lf 31339638579221) (lf 31339638579221)) (node (lf 8265082710607389065360) (lf 134155988795496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507192107185)) (node (node (lf 10671546515) (lf 112160387203096) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992488) (lf 1098994317488193556) (lf 864792845495992488) (lf 864792845495992488)) (lf 1008925627771322520) (lf 17114816747))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 102266661453876) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 9002893888271801679880) (lf 15503843527) (lf 15503843527)) (lf 7852564517)) (node (node (lf 5033271307) (lf 3375445) (lf 5033271307) (lf 5033271307)) (node (lf 15906152589) (lf 102266795671606) (lf 15906152589) (lf 15906152589)) (node (lf 131405532717255) (lf 101166210285606) (lf 131405532717255) (lf 131405532717255)) (lf 13429788191944845590604)) (node (node (lf 11879456909) (lf 92368640737296) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 1004379691844468744) (lf 134702591025301) (lf 134702591025301)) (lf 134704738771141) (lf 16846332147)) (node (node (lf 12416393365) (lf 116558836432926) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998013082) (lf 1062972118746890278) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1826971) (lf 14093884496544902529118))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 131953878499386) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 114358605185036) (lf 128107132035209) (lf 128107132035209)) (lf 7449927719)) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953460905) (lf 123157785346106) (lf 12953460905) (lf 12953460905)) (node (lf 44535523123217) (lf 8707691961886615994416) (lf 44535523123217) (lf 44535523123217)) (lf 69826572574799)) (node (node (lf 5704425491) (lf 109960827043856) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 950340894631034892) (lf 105015777091751) (lf 105015777091751)) (lf 974919) (lf 134706483601589)) (node (node (lf 156132396138508) (lf 112160789856286) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200686117051) (lf 14966784056) (lf 140200686117051) (lf 140200686117051)) (lf 761933) (lf 17114734817))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716705222823) (lf 139652204838996) (lf 101716705222823) (lf 101716705222823)) (node (lf 59928820162635) (lf 114359142055956) (lf 59928820162635) (lf 59928820162635)) (lf 132506789404841)) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357093109778) (lf 112163608428616) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 123709085573325) (lf 8707800052675719594040) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946281)) (node (node (lf 954846693886673028) (lf 102264782405656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 1004407180038225934) (lf 35737953558553) (lf 35737953558553)) (lf 1630359) (lf 17114783975)) (node (node (lf 15100797081) (lf 1376296) (lf 15100797081) (lf 15100797081)) (node (lf 175926223028272) (lf 1062977070374420584) (lf 175926223028272) (lf 175926223028272)) (lf 2089183) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 12148088997) (lf 113260972589096) (lf 12148088997) (lf 12148088997)) (node (lf 125908377182341) (lf 8707628889501600137224) (lf 125908377182341) (lf 125908377182341)) (lf 1990885)) (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115115) (lf 112162266251316) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 8707691955289546227748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726059)) (node (node (lf 10035389090457605750796) (lf 3441023) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412501) (lf 8855446074954330406990) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 8707800059272789360708) (lf 696403) (lf 696403)) (lf 16175177961)) (node (node (lf 12282159239) (lf 131951596797976) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 14966620196) (lf 1531963) (lf 1531963)) (lf 679963) (lf 9372081034555501134010))) (node (node (node (lf 10000343173) (lf 3490079) (lf 10000343173) (lf 10000343173)) (node (lf 100066833784966) (lf 1474612) (lf 100066833784966) (lf 100066833784966)) (node (lf 1646665) (lf 6789140486433576091660) (lf 1646665) (lf 1646665)) (lf 15638241477)) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 129754184630412) (lf 109963377180726) (lf 129754184630412) (lf 129754184630412)) (node (lf 8781650092566125297862) (lf 8560226090190170095654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057823949)) (node (node (lf 14027202705) (lf 109960827043856) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319124) (lf 1004392885984198664) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9003002018649834406084) (lf 9224480056519836713138)) (node (node (lf 7969822186296669536392) (lf 139648580960286) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 1004410480452206634) (lf 35738356244535) (lf 35738356244535)) (lf 2056395) (lf 115457101795695841518534718))) (node (node (node (lf 10134560903) (lf 3309867) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 123158187999296) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 9002947933666353479692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638257863)) (node (node (lf 13758505101) (lf 3228003) (lf 13758505101) (lf 13758505101)) (node (lf 16174817457) (lf 139650460008506) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 134152230699056) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090831)) (node (node (lf 46732801155093) (lf 123154966773776) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 950363984375562252) (lf 105015642841255) (lf 105015642841255)) (lf 1777875) (lf 134705544077493)) (node (node (lf 156136825323532) (lf 123155906297886) (lf 156136825323532) (lf 156136825323532)) (node (lf 105015911309471) (lf 14966882372) (lf 105015911309471) (lf 105015911309471)) (lf 16980386013) (lf 16980517057))) (node (node (node (lf 79791760605864921497911300) (lf 3277113) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 1966192) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 6567788577942053109796) (lf 59928820162629) (lf 59928820162629)) (lf 132506789159081)) (node (node (lf 7600770206283894702214) (lf 3178869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816485367955) (lf 116561655005256) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178595529) (lf 114361960628286) (lf 132505178595529) (lf 132505178595529)) (lf 62129856913457)) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 1062972117136277518) (lf 31339638497305) (lf 31339638497305)) (lf 6510288981) (lf 2056315)) (node (node (lf 12953264273) (lf 7600878305864728363048) (lf 12953264273) (lf 12953264273)) (node (lf 12953575601) (lf 1099008066416705644) (lf 12953575601) (lf 12953575601)) (lf 12986944728738600517712) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 9298113868637915480104) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839556) (lf 8560081958509419560968) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 133056612319460)) (node (node (lf 7379382255801213173892) (lf 3375437) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879669901) (lf 113261777895476) (lf 11879669901) (lf 11879669901)) (node (lf 61028331806735) (lf 7674728330355460833316) (lf 61028331806735) (lf 61028331806735)) (lf 15772246187)) (node (node (lf 9731956877) (lf 83572547584016) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 9003056057440805912656) (lf 1728659) (lf 1728659)) (lf 16175145137)) (node (node (lf 10330428896601853558792) (lf 6641584558137745408030) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276715) (lf 1004396186532397094) (lf 105015911276715) (lf 105015911276715)) (lf 104576584825608356753915930) (lf 1711436586065756268))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 6789194529629104635916) (lf 57729796874249) (lf 57729796874249)) (lf 15906676901)) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 138550679928886) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 134151828045866) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104127590605)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 1004403881100640264) (lf 34638441930803) (lf 34638441930803)) (lf 9003002017000365523092) (lf 68727329300565)) (node (node (lf 221195) (lf 98966650126366) (lf 221195) (lf 221195)) (node (lf 69823350956087) (lf 1004403883784994864) (lf 69823350956087) (lf 69823350956087)) (lf 1810525) (lf 17114783983))) (node (node (node (lf 11208351879) (lf 3244337) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 1638472) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328513094859710474) (lf 6789194530728616263694) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16577781927)) (node (node (lf 17043571204107) (lf 3211625) (lf 17043571204107) (lf 17043571204107)) (node (lf 132504104607889) (lf 9371864829330008408128) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395921) (lf 134152364916786) (lf 53331750395921) (lf 53331750395921)) (lf 140203773485263)) (node (node (lf 99516071190675) (lf 86871619387416) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 1044957718492545036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777815) (lf 1103514964915290292)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864796144299327646) (lf 15973736558) (lf 864796144299327646) (lf 864796144299327646)) (lf 1135030266232471756) (lf 139654890127552))) (node (node (node (lf 84122371432583) (lf 3522875) (lf 84122371432583) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 8560036937906308562980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080992019110232232)) (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213598867) (lf 138551887888456) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579145) (lf 114362363281476) (lf 132505178579145) (lf 132505178579145)) (lf 62129722499121)) (node (node (lf 3691192343) (lf 6863008534118911098904) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974313) (lf 1004403881905946644) (lf 101717107974313) (lf 101717107974313)) (lf 6510288921) (lf 8523833459)) (node (node (lf 105563720712336) (lf 9297978760649094119464) (lf 105563720712336) (lf 105563720712336)) (node (lf 1581233) (lf 9002641686692668473352) (lf 1581233) (lf 1581233)) (lf 15101305041) (lf 3227913)))) (node (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 1324087979945549830) (lf 9371954888128416448552) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 6912794631) (lf 8560117987306438590472) (lf 6912794631) (lf 6912794631)) (lf 7852630117)) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906201741) (lf 131953475846196) (lf 15906201741) (lf 15906201741)) (node (lf 100949364644900102929432590) (lf 6567806593440074252326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727060930637)) (node (node (lf 11879456911) (lf 86871082516496) (lf 11879456911) (lf 11879456911)) (node (lf 134702322573477) (lf 138554572243056) (lf 134702322573477) (lf 134702322573477)) (lf 102762089264516544363790356) (lf 7852679219)) (node (node (lf 10330573028832560971784) (lf 9371702681051725103134) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 1004407181648838694) (lf 102816351084699) (lf 102816351084699)) (lf 2056413) (lf 16980549869))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 139650191573046) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 8560117989505461846028) (lf 110514274869385) (lf 110514274869385)) (lf 1892455)) (node (node (lf 1140957189) (lf 3375457) (lf 1140957189) (lf 1140957189)) (node (lf 1369129474381381648) (lf 109963645616186) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 62127843434573) (lf 101166881374256) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007368016167116)) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 1062972116733624328) (lf 34638307680295) (lf 34638307680295)) (lf 729111) (lf 13724936101522781798452)) (node (node (lf 10671579275) (lf 105563719991326) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1004407182319927344) (lf 69823216705567) (lf 69823216705567)) (lf 794717) (lf 9408965512754617893054))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 131955220676686) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 97866467393556) (lf 15772278987) (lf 15772278987)) (lf 62129453998121)) (node (node (lf 9961593089371192508422) (lf 3195245) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 63225878470707) (lf 138551351017536) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843385361) (lf 127555697705016) (lf 62127843385361) (lf 62127843385361)) (lf 1144046262788374734)) (node (node (lf 117108257235077) (lf 92369177608216) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 1004393985898496014) (lf 1515577) (lf 1515577)) (lf 1827015) (lf 8523800679)) (node (node (lf 105014032031887) (lf 102265856147496) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356228145) (lf 1099000917376532542) (lf 35738356228145) (lf 35738356228145)) (lf 1040479) (lf 3162371))) (node (node (node (lf 110511187370119) (lf 3440961) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114897932) (lf 6789194542823244169252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315742795)) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089973376486105234) (lf 113263388508236) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 132505178579089) (lf 130855843250256) (lf 132505178579089) (lf 132505178579089)) (lf 13577312605488242360368)) (node (node (lf 10268893331) (lf 7822284261949826400280) (lf 10268893331) (lf 10268893331)) (node (lf 101717107875993) (lf 1044951121959649300) (lf 101717107875993) (lf 101717107875993)) (lf 14564368537) (lf 16980599027)) (node (node (lf 1008911880251703440) (lf 8264979106917989695528) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 11953940565910847266820) (lf 8707601867903835865096) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 843877) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p24290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc41df81cb1bde382a734c7711cd234a2725c57509ba17ba715c5bf1c55209e43d88811216232441388c71c9607526e6c5131b9939c6715817311960754418c885106139be2df85771c56066c736c8c31cd723d440b4e699a7a38b26ffcdff03a9399e3b88e269ccb21ec440890b1192209c46381d50b1a17c2713c3b71c4e38ba6fdcdfb1211394e2ef85bf1ca5390672088269cc71e1c3c286169c7314543c2872e905f20bc71c83e69cc3179c3c483d30f7d397e07484b09cbb144c2e885329cb7144c2994e59880214ba72bc5130a5d395646488c685f304ec17c4e538aee38ec2f84e518372072a727c1cb1c9b207440a4df3836605cc6f981d49a87350c0cd409f82e6386a04ec09d001a027a725c53f0be1392603484389c8f0534704c50f1c11391617483a09c871dd43cc4cd585ba3352368c2e907491b3636686d10c2d38fe2ef8e3e9c83242c45f4e0b8bbe382a71fc5f1117e242c705c8271212382a47ec5df11f938362e48e0c9c1f15cc2878e0e9c7b34b471dc3e5118e38e646488809c6f22fc71ac90b121138ce17483569c6303ec0e44e2f8bbe1d841db87a89c5b177c3b083c10f5138361dc8e0c9c5715dc2f84e298f52389e484890b10f60f9247ec5bd1bee384447e853d11fe23042f84e2583761dd42f0817d05ba0eec1c8887311fe20a40ea4e238ec20edc7084e218842113a70fcd570f31387647f88fc9c3717841d881bb03a9386648088ab0a41385e4608d2c9c2b22b446489050f3122ae47a88aa9c27170c287856f0a4235846964e118bbe1dc46fb87a911fa23fc4864e0f8a42066c454c8a911fe2052706c5df0ee237dc47e88ff10522434705c1d50a961ea2704c521115623d440f81ca9aaf355c47e4e078e621e62702c8c9105d380e6ac81ca903b23fc40e4e01876a340c6ffc3e51bfb209c6fdc90b10f537e60c2876906ad37de3b887989beb06cc6818df3839637c64138def9216206a6f6c02b041137ae2e884010a6137a62308d4a9bcf196432b856a8db71a5436d434d870e0d346e5c56b0cb2372a09fc615027e0bfa6f2c0510465378e40c88329bc318e429687589bbf18b43394ddd85c200141064da99b5220d2110c3390c8e08826edc6511b6d02de05b85b49bb3193439583510f721db26ebc6390ea537463428dd0909319441348daa907f012c41f82230bfe18141038dc91ba120fe41f884111ee23e44198849040e18046e849db93ba276c17489de9bab02d425480ed00aa15aa6e9c13b064236426e8c0a90511373e38683f105b137362e585329b9701741194221847608826e4c8471065371e39482fc911722f44454dc59b4e20ca6e0c6e71b81370e21280189b8319f43514dbf8afa15aa6dec62b0ce536ee01e852d02d5359601e8d649b7307140e180189b6f015c11a4db58d020a223efc7df001536ce07e82be9b63070c1d24d9f8c961c246cf485b890e105a242c485090216d240cc8f710b51fc63f888189b5f217c479884a9b5b01742b548f191ca23c26d5c057046536a647c88549b2b02cc3704d938d4a23743f0c7e11b25238e6ca82888fdf1fbc4714da791ee20fa6c4c0a508ea36241454da5807e18f410e4da38c9619ca421c8dd0d491f963f2884291a718243f788d29b43016425686530859367e3dd86da9b3b1afc345c68b0d1a16d26cdc617003208b430b80190ed636660c7835a9b2f1ca43a94d959082218647c88488fcf1f9c43047fb908e1fea42ec03f0c7a104a408c7e1107e08823f5c1550fd62042423c8f7108d124e47c885c891b124c2ce848c8fff22f43ff4d93908e0a226c8c72905fd363e470883791e620da6c6c623005208326c5c13b05fd233e3f288cf0c113626352884711ee23726c3c04b044536164028d839216209a6c0c64b1a6903d6317867081e703cc00980f48eaf1ca418f8756929b24f44a6873b12a535fe0238643044535f613f82770c6219c26bdc67104de18ac1584d79817216d26bbc7290c5a1d426bac68f052535ce32a86890dc51c5638a89c29ae318e420a4715933a197c4e846798e2a19de33c860b0ced35be2f185130af615aa6b6c0d30b9a07f225ac5e5096935ae34a86dc969f2d3c5a8856a998f331c37c86f719d5331e66286f3198d1e363c6878b0c2d35a669c81e1037e00626b3c643044935962968639082d1a4634986910b69358e2c281ae9ac323046afc8ff1151357645588f5103d356e2df81c90bde356640e8d5791fe23026aac45308f1354e2f3856b0f6216d26a8c38502c206ba2a2c54b0a8a1ea26a7c5e50842116427284b09a9b178c27684b5884212d26a5c4210bc613b42584d498f061e8a6a3c459091135163c4872d05fd300e6018c130492305a370c69505251b7e37086110dbd350e413890b102535062f081bb0ef6075c69fc7a91a7b20bc46489129a7715ac3b58616914b06e41c844e38d2e16d21d1c43307fa138c44388f911490e861d185b3074134e60c381bd03c134de36b80f09a6b18b43384d33857a1364060810e9a0717840d98d029a631aa435c86169a5f0d841d782dd0681340e1da8d288dd31bb43748d029a5b176c2b785b90be134ae6968d2b155a0d8c5424d2d930225e41b089749a570db41b38a789a5305f40ea4d278b76135c23c4d258bb613842bb85f49a4715dc2f64d2182760bf268fc03501a5) (q (ReplayFast.packedGroup 6 0x14c27a9c5af0921196e114876b0cb53d463b483d50f7d3d3e23d889910413c160dd8f049e9b013404b4f4b812e3d2600a81649e8f228c4164f458ee238b275ac7311d693d0e3b887a69e83122401c84149e7f171c40e889503923cf62c984789e77116c30b4f398eca0bb43974f378b221e9a79ac5950f513cce045840708953a1e6c18e351d0e34a2367c45f0d9e12ba798c1c103c13cbe01780969e4b184c3a84e2d87823c947164f2d8a9210e26aec7311ab93cae34884ab08c53ca622e848a9e4f106c24d4d5b831e356a6f4c0e31bd13c964898e0503b13b1672c84011d893c8e0b981b303a535866b0851c9e4316fc2f881b31e3f22fc6c181d29e3b38dc2f84f1b9abe23042f84f1981aa127278bc8c10bdd3c560c380189e271dc43d44f119d621e62787c69f0df9240648087989e1b18e4209475988b212ba3aac7590c1e1d52782c77b077634fa767c453093539ce2c9849a9cdf1fa445a4e658b92390a725c8a90331366608e808511bd234e1138d9890b3234c42c4e4788a61262704c81d11a137ce17483528ffb1ff40614def88b212c23fec7e30ff937b60a18e5c9a470da46914dc1805e00cc2984d89831e35fe029856a9af7050c29a4d698e621a6c3ca4d5b831200626a8cd7b0ced35062ee8f0492170db476748ff8c42362247cc5c31c1123de2e48dee91e7176c73748ed8bb63992475c5e11be523962e18e46904f176c41348df8bd235a246dc5db1ab523462e48e72919b0efc6a048c98bb6392a45ec6291bd922ee2e48df68c37186c6e048b9849635fa442c57f1aa1075e2f081d68beb176c2fa449b8bba126a290c50f0a411476287851c8be7176c2f947a98bbe1ea20e9c5e103a507662f081d88f57177c3d547a78bbe1e9a3d7c5df0f5d12862ee84a0893f177424f44998bba126224ec5dd093921de44288769017232440548239192208a3f1c8f30fc51fde47987f6910f23e4443483591f220d244dc8f911bd2266475889a912723fc449489591fe226243cc90b112921c648588708fdb21e43f648b790f2236a446c8791119115e45e84568ff322f43fc486f91ca21ba407c8e5101d182647b86088fbf23dc3ef480191ee2002391c8ed0e4518264668608916b234430445979176165a459c8b90b2d225645a8596912722dc2cb454d9166153222bc89308ad1fb644a845680171fb400547e38fc6002a2f6c5db0bd93c2e0be81d58bc207522f7c5db0bdd39662be85d11cb11eb62ef87ac8a5f174c29747578c761d5a784c6551ad51cbe28a872e8283145c0a045378a2614da298c5130a6114d628985349e0f02b468f44b18bca12c2259c5e5096512be2f284ae896f179425b47bf8bce1efa74bc3cf1d2d38e63b18e389a7317a469c41e18bd20782211c4230ad53c160e985930935348e0bb85770bb606747368d229e0711642474f018c5a1d4477fc6130ce514be28987490a5d3bf62f284210ad53bee1218ca69df30c5418b8c889def21cc4144ef587f2112a779c3cf031a0d5a778c69b0919386639d8e189ddf17247284ee98e763ba2734c1b31cd13bb6482889d9192227270cc50f0b923862775c8ad120938663cc81531c3138ae2ed8e2a9dd3172470445f18bb617c2727ce4f032d3b9e2d886989dcb17840b981d49bf7170c0a68e509abb050c72d43e39bf60f8a3c0c7810efe185a47ac5a10b661e8a448c8f51121147e287814d1ca2357428f4ee39cda065a1f0c3e11d56067240bc81711ea21fc1f24ee191963944412c8851049242648585df12121ea26d7cdaf05c9217e479885e9dbf1dec2ef83bd0ec21ea276ec5bf1db71dec76cc1b9077e38fe71f853f0a7a34fa76bc77b077a39ea72fc5e9084213c472f4e798afe39e276ac0cd00313b4e287851e9da303040e64ecf82963ab41f54ecd8b863b2e0a68e0e9d93207443e4ec790f60f9a404c89111ea2022762c79f091938260a98e089d8700ec0b34ec182a6072a75fc30f03951fa600588bd0fd13a961e88ea49d7b16fc0d98e718bc239c273cc74d1cf13aee0b9819a8a67144c2e985329d7311742da4eb78286072a694c5e1078234a275ac50f02861482759c81d100d22b646488ac901b2214406489f9216227a0cfc7830da1065e0cf853f032d3ac62ca858b03953abe27b848c9d5b066c755ce6b10fd39662898e589d530304260810e9bd7144c6f54ea78836131c21d48e991d623a2752c2e91d4114be202852e9d0315cc7404e798a26174c73c4c03994a097c6014ea380ae08ba463c8c7119222041f54dff8bc237fa750c3791bf13a7e2898e789bfb0ec40b983e51bfa386a74ece1d10f93a6e2e4814b1ce639340cd4d3f8bbe34fa714c5df1c513a660b1815b00313a5e2f4818d0382078274ac1b91ce53a4e2b3856506ad3a462e987a29cff11642da43558bb616f43b88e7e86a70d4c2b483549d1f208c46489049a7f34fc0ea4e8d8b3e16841d2408387a238ca03bc08300ee0062434c86910e723fc4394e8b8a1e0fec28e48679216219a458c90b11621532744c7630ece185a743c5951c5914ce2bf8532910722144414e859222228e47588a29d0701a40ce4e81829a066a734c5e1078239a273fc7a91c6e17c273ec3af07c939ee16e88a49cf3058429945ed8aea136c2f64e7785d20d6273ac5150b6939ce0a581ca9c1701a40cc4def8366) (ReplayFast.packedGroup 6 0x27c617483a893c714f426585f490c328042f285a70b4a16642a883a905d20c7418f87a31cb6218450889f7142e132c0be89238ade3f0472081d890c31dc41aa853f0ade38b44f846058bd2083c4ca40a9841e02a409189230bca17a44ca80db13c502a65d580a9054e17942f38a0907ba420407c8861057e19ec30286810d0a215c5f687e51b0e2e9c841c6550dc542065d58a0907ba02a4153820f0436248c0808b3f0d020a24423885305821b9437586f51682368c59e4a098bc617a40fe82a7041e086c2d285e70bc617a42cc8129019e07ec50483250f461f62504c55f0ac615440d781611fe2112c5ea8b3917a22f3c219846f1411211645b884493cb179c2f185e913c9218643082be93cb27a44ca8edd13c941fe2f285e720fb1b9436f507b8caa36aa83cc025040941de2f285e9016641d602b80f697832f045e58bb704a22e32188c31119292f0683a8bc104aa2e2a83ac24d04b62e4a839c32d0a5a0caa838c01f041141be6c786a4a0db19048365069814a41a2836c61d202a41ae0128208a0d31a14161886190c20a22434c36310d12bf60a5836f11e52bd620d84c309352bae264849c95cb15d457a4ae395d62b942618afc95c3135457044c5897e13145714ae18992136c5704aeb897a133c57550678d121afa369c6d3084e12ba357c5d108b213a43578409091112de20c86c1096d00ce222862f00661052832c575098617ba831c5750be9418602b9036a0bf16fc71d85f0a0bb0a4c05782b2a0b700cc31784450825339e6738cc30dea339282cc8e91189415e199813b06014156007801702cd414e006801502cd41463808dbc83b7076c05880eca09f085c3a5832ca09b000c145504b901a232a089c0c1022541266ac81cc9e2f207478b50479f9a3a52822ce5702d536de01a816a839f19546db41c7838e16340e744ef8cde13ba821c5bb0bdd410601c80ab01a540fe05780d2a07b00ec29b503b807600fc29850398c1a1b7281bc2350ece19543df4fc99f9217c281ac381145d3d7e41480c10b8e3d7a819c57b0b9640b43948d21205d40c63198752a057395c8158e5aa05f1d4c31c8530a05b396c72b813b205700f40b24fa58b3e16841d34d3d878234f47d245038a0619bc22750299bce08d2813c50b1bd61422812cd392046078446f85b1085212c2811c567031612c42308018a04316c40f04deb8afa37aa80fc035007214c280ecfb70ce13d661d38f590741406e04280790031406605580f0a02f15dc2f850158cc6404e45b883c9f7f3efc78550118852039c258500f8ec20d5277bcef70721403639d8e129e3716e478d500b9f560ff2804c1731fbd002e05f800aa00f05dc4795005805a034a801c4bd08a61272707c14f1c1d40060e182fc9fd305dc7f44fff8e5a0bf278ac18b1e293ff655b873b14f1350e0a685730366350a280c501012216042274ecb8b8605dc7654ffb83663b927fcc69f0eea1e6a707c5c11c1d350e0be8d431e15385670a85209fef1e1c3df4ff58d660aca0c8c13703213fce7f989a1077e28ca7f9c3bd0782268a7f8c03d082d3fbe2c585f08c9f193c326856a962b262c2bb8b14833705dc0cd4fed96460f044ea4feb9dd637da7f4c17313750a1605482849fcf0b1c1594ed7851e185a434c17705ba0ef43b08ed710d20d02430c86110a93f960dc85c9039913be21084ef089d3f8e27085f29eff16fc7bf4fc79f8e11227f0c3631d353f7e0a588f29b271a0430f8d9291bb1a9416d88dd0fc20e527e5c14b1f953f761e182e91d193f6e41188749c2f019c0cb416d903a385a0b4c16d002205a27ecc4d70182236a7ebc14d11e53f567b7849e9fa7194411a4e31903a3bba457c4ff026122360b981b30ae605342e18e4b0a42229c4578d83104a38c40e947e990f2206a361c7e90d85002e06080bd07fa22340054fd188d621e245ac7711c311b0e36188b49c0705342e181b31c0638aa7e7ceef1f9b35647154fcb86c6066a7e4ce87117d3f1e01984169f8b18ec3a84fc3919620340884fc18b7217ba7dfce411a5934f669e87ac9f7b1cec7214fbb877606ec45f8d831e1538ce2ab8555078638ca0cfc1c1033d3b0e174819f065e0cb409c8ec29f731dec71f4fb78cd219b430b4fb58cda100c2244fb385d23ec63c483a49ecb036c7b2849c9f5f036c0e94f5d83763d727d6c0671a453eae446883c9f531b6436b86169f4f18d42094fa5836634a27d1c1b303a93e86216856a9e0b05f47824f9f8eea21e27cec7551f371cec0a98c689f3301340784f97987a0c4c6194f958c5a34d47c9c6130ea521de1c88877120d3e467bf8f8f9ab217c27c6ce550be13e2e39387529f131e243df4f87884212ba7c2c8c11f07207470e8f109f03164423d4f7f8366072a7bec9051caa17ca7bdc45310f11f7e3ef88dc9ef316c42474f778836391a78dcf1b0a413dd620a8635091d351e2748d46908718244214f738cfe21e2397c2f50e5d3dc62a98567035d1fb63f6800a8c7b18f420b4d77865635dc1994f6f914623127b6c4bd1c8d3dae1fc844c9ed30eec0dd8f0a9ecf1b1c24f849d0a923d962c981d29ec738d444f87710d8e1e9c2a3849e9ec3014413c4f5f903a07227aec3bf1dc93d6e01c84129eb31cb4690449989323a143d34e4b9c96148221cc89108713d5e2e0814f0e7614827aac3f90286))) (q (ReplayFast.packedGroup 6 0x17942f482c301f203ca025c5e50bd2012c07b89e9014103de2f285e309061c14092850881431874103883510aa040c16186f917622dac41f8ba2809717942f38d728053001c466830300520a7c5ad870116ae187410388331b4e012c3028b4a809717942f486430446010c0258b45016603da014c00702320ad446680a906060acc050883510aa00a208dc04d01ed0286103862317a900a601480f9058641fc0918b40805317942f1802905821b9483f8b4117da1bd437b8be917ca111c2854029860617942f385e907ba00a45ea8bd7179a188c34a86050dc60f6c1038b9d0c7e0cd4408883280530f742f185e9023607fc59c4007919a04645a68303054a001c14f8029167202841f8410396ca040c5e841ff835207fa050c0f9024a028416143f1823223345a6800700522ce44668119169a0c0c1528007053e110c1f882c0888717942f186e50dd61bbc050850b088e2f9a1f8c3dd054f178c2f481fc82370f7c5e34029853e0c0c15285e50bd200a405082c301f2040408589ee81431bc43758be280530c0c00f820510761fe4057829f054a00a421780a1054e03e408d82c300de1bac0228b6e854f17942f185e90a121b941618155820203cc5b240a1803e17942f480cf02aa0b0c03786eb008601140504155803e17942f185e9020207f40fc83dd03260b0403886eb008602860778b6e805317942f185e90052033c28586e505820f740fe40298bca178c283846f0a09001e18188cd02322d3415282b501520aac01488331076369c423888b0ff20554153862900560fc4222855f0866001c2418442800f17942f48bb10d0a37441448b6b0142001c4fb90751745157e2f285e907fa1194221855f01f204040858b6b015603bc021805713ee2e8a2afc2c300de1bc40038bb10d0a0a22221c5e50bc61414221846f8dca03e4161444580c217942af85e30aa2112c22684830e2204a428444438bca178c241850687e317945d586851ba20a240508b65167204547cc42a788de1a145d7415580520c0c01c84870c6a104c21784450c360552014c303040a00a410341558c6a00e4243841308861a1442d83030bc617a44198839108e203c14480a100060554153816107e11116181842f0c36110c342801f0c02372410244439766110c222461b8c3a1bbc3209015040d18062178303003e081441d883d0ff222dc300861d0dde190433146018c022ecc221c44317621bc408582c28c0310bc01c82890142001c03780f901a511be2f285e9175e37441448b690142001c4fb90751741055601c848710b6104c28c8155088b2ccc2228bb282ab178c2f48289014200240aa819307e3034c07c82bf07ba07ea014c6270c3a18a430c801b003e00a45e7848708260a9c6b28beb20b62d0a153cb2d088a2e02152c85710a620dc42388bd040a081c001801f00521864300861d0c4e188c152829f05122ebc5b98bb5090e14b47f842a5942e2f9a08cc8cd01520c0c2af85610bce178c2b185e90aa2186c5de82a5106620f46d387ef02320a6414b8b59169e188c1538b4b0c0a2d6c33e83f107b60d3c1a3832b065a1f6c5ac85a30b321b9438c86a516aa123c2378d6516a50a9e14b85e50bce17a43238b45009627ec5ad82a70dbe2d5c1678d67066a0f6a4fdc04b13ed191e14b85e50bce17a405980f301ee0b34168804307b61b7c19a8b5b0c8e089208cc303119a2ef41528833108e186c2f285e913f62d445d689ff17ba374408c8b6693f70fc4492c5e70bd224941ed49e9822a03ca30dc0a90b4e16941d6861b074e0e941748bbd05320a5c2f385e913f627a44d78995076e28424f4c3c1076a27a24fdc5e70bd2277451f89a11fce0ee451a461b8152186c5de8299052e179c5048a4d141e28241dc8a411fce27ea507ca090bd2268a504c5e70bd2282450783b313f628467f389a4941f179c50485e9135d28261df83b113d327a47f38a5294070eec526461b977a233418185e50bd228441528833107a369c42387ef1412186c6e889fb16ca0b24079461b8bce178c5018bb30c361e443ec82cf0fa9280e4fd827304d22ea41108b9693f7179c2f489df13d20efc4ca42a5917a0814103801f005218743138623141e285c1528b53164e2d245098b5c933327ec4cc83b91405285e59f8b8517de2f84509c52d006528464ff8bd6941f2f9c1528b5694132f541528b4c93ff17942f3870d0dbd046608c80f293fb0de40fd49f98bce178c3ec49e593ca277a4fbc64704451c062f285e70e021b7a492c92507b127c62f48ff293c71aac30b48cd81522e3a302c5e50bce1a5484142a78bca179c34a864b0dc502a6054829b169902a60548b4c854306cc2df81c881530a845de80a9054e233430249258b4e16944f848cd841e24944f188cd124d27be0798b6a924b1794492811716c9278e0678926919b04a408b8b6b097a2832302c20f0bc6286a153c0a9041e178c30282a71246286c0dd83bf03ae360c45f85e5119a278c50749238bce2892430c56f1f810a9e10785e50b4e16942f385e30b3215441538a1f1426280c26583a9074e0ba418e831f075a27e472d817d12462862153c2a7041e169c2d285e30b3221844ff83a905d20c7c4f987a302fa3d1450e4861854e083c2d385a510c20eb41d389de90c317942d385a510c2152c3b081d91b0622fc4f189fd13de) (q (ReplayFast.packedGroup 6 0x83c13b4999818a032c00c492585de105e0bf814080eb060c02f4073889e112c3178416800301cc0008074924706ec7cf48e586660cac3948300919b1da43b182fc911716fc7e44885998e339a42dc73b1c1d215e2e28ff890ab171c768483f82ee3f2a222c381088920ee5708ae2898b132426248338c5a368a188c315062120462be8f328e470f447d945118a221c8a407c1b31c190a9e31c82a68f3b1dc471747978c964142396c3751c65067e1e7819e8e5715cc7ab47218e56185430986dd0e5a1efa15fc57b057d14be2be852e8e230bc471c470585b60e5414182ae8c0b054c30247018ee20ee471f46f9905e075a1f8c2e9042e08541f846f78a2636fa377cd830bc21dd470d81bb0a8621e2323c5b5016a3caa041c769010515460c28093110910fe029843f0859046e08d833288ff135c23f855110c1187677485951c31186e0e085e90f0617542da46058b7215bc7c8460188a62bd22eccce11a160c4c64945a78e7638522d2c57b0b96395a2cccce519a209046574563877e1ea42b0c54b03a90e6e1cd85b48abf417415544838ed2120a2a8c8991189142604785850895141e2dc904910c1120e0c2856a88df06341ad4445841e0b1c140441582a6170c6fa43f186a6089c1148db90f1a0e921f6c20f0659038e071846109610c8e26c8f0e857f172c29842a78a5a1052152c57311c9093e3cb858b0f3908b67158e371dbd07fe2f98e4103ad0496199863302370cac394875081ef404c33040ef80be006203bc11f01e5012e3fb884a80670ba41ed40258ff220ea003c0ef000e17a42f383f307b5001e0038077009600940778033056a169c2d28599054a0a9c22283a5074e0c7c14e87a2806703dc2d385a50bce178c2f485990aa20c6419283231cb6046c1d282a7173e2f7c5bd8243048a2cec5ed803317b2146c4d38a4314ce3b74531411b8bce17a408d40f7846e179c2f48231045e19440288125063203dc08dc3ed07b503de2d385a5057d03be077800700960ad41ba802881df03bc1bc822c81df012c15a8029000d009602582b5000e07fc11b8025046208bc328805101de2e4c12e8b2e81df08dc128824f01dd009615a811b046e0dd41a3822101ee2e44128824f004908361708de3041900965ed80251675012e5de83f10095111e32a8230888b179c2f48a77135a0f0451e43f187ee2ef2161c31907490afe1d282a70585049609282bf16790b0e59d825d17b5049612e8259179503de16185e70bd2294c07b8221088901de0928bcd00ee04942f385e907e208841fb8445135e28fc1da8a52888b110c4d283b71341110e1dc83c114690fc616183f701ed0b0e2f385e9058629341cbc3b913450b0e2f385e907620ecc4d742a78bce17a44f889af140628fa03bc007054e00a60148bbd00ee2f1a15fc25b04ba2cda152c237177e2f24120825904b60a92153c7910bce178c1fa87d8854b03bc5cf422d8bc617a40fd42218b4e169436841ff971e2ef411c8b9c824b0fcc3c889f882372f040ff8125176e08ec129811a83ff2f0411b8b8b171a090412c8b89004a2cba092c237047209341278b9b004a2cda08dc23717822e640128b3481df08c4117865100a22cf203bc241173900a611b8bbd178e096412d8b3917a6009602886510465001e00383f30049001e01283dd000e02ec1818125041e3f9c1638381055207fc03b80ef00522e3a077c11b178500a60128125058e001c1ee820f01763f9c154838103fe01dc1819079106a215407788331b4e00a46d98bbc80ef02cc03b402996c62d840148221057e2d7c082826d165103be5c88bbf20f220d40778855016636cc5b341258b4e16944f283a505d22f342f48923132a0f044ee40ef8bca17a45c89079106a21546d982bf16ce03e408280ef009a2cea08dcb9516e241e46d48db282071d8478240778bca17a483b811b04ed00a65b08b6d16e21bbc1604025824a0094014800701760c0c02582a9045a01dc5e685e9020626541da89da845b179c2f4839707b1012e02582a683ff1c043028278804b0094092c9e100ef001c05d802900ed00962d385a5004a04941d285e70bd22f344f889af076a28fa012c5e30bd227f45e285610ac60d5c2f485e313fa00920aac83310320b8a012c5e90bce0f641c78925066a00a400383030bb215842b1832b065a0d640a19077054e03e45c78b2516ca009483c80a3106620ec40c87ff05c60b840618721026a11942e381cb1aca206c7e88bce80970b4402541258bce17a41ed40778bce178c3ec87db05963fd2014c0290b4e169403b8925074d01de2d2859900ee0a743d189f880ef00a42d385a5064a0c7c19483a9051a169c2b181410bc617a42a881fb03fa01dc0d74119845a0d62014c20f023200a45e641198bce17a44cc85e70bd2040c4cd83bf140d040e2f385e907620ecc4cf40f78bce17a452089a5077e294a054c5c90eea3b62023c04713ed00a62f385e907b1001e08c80070606233400f8205106a215401440a1808e0892025c5e70bc61f6a014c5e70bc600a415f82c307ba1b943ed40298bca17a407c8154800f001c08c82b5119a02a4181802905560aa45eb85e50bd21c040258bb3167a02844f48b6c81431c042f285e7107e35cc5d2404b8bca179c30e8207106a21540258b3301422ca441f8d73166102862f285e720fa) (ReplayFast.packedGroup 6 0x3d1c599504981662f82274c6d509d140c61da8a3a97d72fac46550159d0e3f42809c1431c2515160eb81d90b2a15127fcc4dd20c53fde26585f30eb222fa484c90910f53fbe6c18e350f561eb42ca856091db0ee443d888111da38d472a8fef0a893fce3b883611c4d3fc61578b3b05513f9e07f85f29fa322fc2f94e6d9cda06627e5c7710f353f1e304873e842f0e0410b4bd980ce2f627d6c4e11f5939ce0368d229cdf18847374bd986d206723acc89f1b06036c0ec81d70a9239ca274c5e508b213a45ec8758941f13c45074fc5841e0caa7e0c35f06ad1ade35b8fa89f6710247314f9f8d6a123a7ccc1a504fd3e4e7e2832a96af13842fa450b96ae22fa248c491091a11642854f9180fa2e727c7c5bd1bed3abe3588eae882f0bcc20b4d4181b6132c6a04f8180fe358a7bbc45909653dd635e87a28b73355c3cd451d8b721472519c3b114653dae28b851506013d9e22c84e9091d3d9603081ae9ec3144c357c5e508b213a436986ae9cff179473f4f57881614c27a7c0db1ecd3d166f58dd31cb13cce06d8f650a92127a795c45909ca3e1a73ac4590db2130a657c06902212e5e2f286d309851abe3578b968987185c3c68e7482830bcc0a04439898610e4832423d9852326411e8cae9e1f16fc7c782a09e1b05342904f05829a3dfa6e6c6bd019e373277ace5b0a6e15f442e4ed99c523b4671f83e4854f00f41534ecf844e017a764c42b00bd3ae641383e69d3b14c47868e5a97db3e3444049258baa033c35e8bec82af055c49248db8286236a748c4f1089539c62c2815f17b939063b48517027204ec77e8dda894f06143b483d11f12179c3c185130ba615fc2b58db90ca610b425385b49c7f21f440e8eb094670ed451946ffa0b21bfa71bc82707c938ce3a68b929c5b1cc45c94e198e861cba70ac2190551383e6c18e1a9c1b3ea43df4def8e9a3a426f1d0111b71376e3b483d11f120d7478483aa9baf18d43198e569ba300d40b34dcd841e0b241594dc988a221e26dfce8f0f3536ce2758dee9b531cc429a4d87877635926c2cfcd1fc935e6744856a9ae7102c24545a78b82169a6b3c7471e7135962de8e709ac3013400c4d0b87ce3b240e6492583862492673c3dd0fb133867ba848a97132e2449b4cd1850209dc0c18fd28c1318244774cc78762417a5c2cb8503ad330e27f848c8fd704cc3f54c938cfe1a925f7ce1d1792224a5f6c45909d6123a5f5c88307cd2fa614683a88fd71fac4314be7841e0b62041c37701052f9675583ea97c70f743eb4be180ae03b25efd01f01a52f762038dc1203e40ec020482f905e07524f7c69f0b92030426c81cd1042209444c890713dd2f6e25d8f7697b315642da4bd7857a036c37c4bd59ab636e475c4a4d8b2629325e9c4090b4910e621c88c2979f1d542d7859f1f1610245e74bd18b5e167c72c84011f162f3e3198488979b16f42f84bcb917e230440e8e1d039a171443c8bc988da1e6a5e3c5311bae396a5e2c3dd0fb92f0e2e2879b0b2211da5e0ce8f03992efe20c8f6a977b2d8459a86dc976f3b241f54bb585720faa5d9c0c11e9e21525d8c14d12c52ebe25e8ece975b1b545cf44c188a613025d5c38516a52ea610782b2974f19bc1404ba583061092231c4630b692e8e04984ee88471dac2114ba189723bd25cfc76907a23e225cec18506fe06ba5cdc18501260dfc6b1444d9b8611325c6c45f1d112e2e21084ed0b022e34224863917161e8a5c7c85d171e104a231c78913fe0e9c34b846297330af41f54b978f1a16d25cac2e907d927ee1d889fa8983130424d4b938af637325c8c581084213b42254b8f8c6a0aaa5c6c4ed084216047e389f6971718d4315844897130af45384b859b0a043a5c0c4f320212dee1fc87310b492dce337871a8b4f053c2d34b718e620d7c1974b6f81222db6315867096d7210424982e680670ea401983a696d31d9c3df4b678e92396a356c7490d5a1e8a25ac4f109692d960b9806d03392d8e01b8a3496c3182c7c9487790ee390a5afc64f0ce12d7613b8ddb05012d6e0558b59809a03b25abce350f5918f601f863c96ab00ec10e4b53841e0cca5a8d05706592d3e3b587651a610206508808105012d36214856a845f08bc118805b1bcd2d2e2bd8dcd1e1a0afa5a4c23300b60d5a05cc0b90525109621286f6968b0a047db8b43850209dc3288d3496830b6c1ca4b3f841e3f9a59ec13b07491a3631a868d0d7d2cee31b821c96731a3c35f4b378aaa155c1ab478f8e4e1e3a59ac60d0c2a1d4a599c0db09352cc65339030965f013404a4b2d8c1a18543a84b2999d6323c12b8c20964f0d4c1ad818905fd08d613c8235050128965338a24964b1ca45034ae38c6618d429b4a678c1e185435f49238bc2248a50ec28d1439298e14683a6949b15242504a3f8d360aba51ac63b043928963198750943f179421086f6943b089c00c4a1194220a0250ccd571c85285e3aa8c62942711141078a119ec2025a507c42101c5282626783fb1ac217ba503c63b0ea5280e8338ff70d7d27fe2f387891af20e9a11ac051046927f67c5875305ea0e9210bc217066527ee2e28ff91d3a0f9a4fcc00d001e03b24fbc58109da38824f8ce9d07d527be3cd89e98b163e024f2c76b084e35ba4f0c69f049d276e2fe8cc2935f17f466e499f8cce19ac731499b86ee)))) (q (q (ReplayFast.packedGroup 6 0x3aea705c5791c1536b66d68f7a9be30d9c76541d583663dfc6f881d4a197356442a44e389c60eaa847c729211d432672681989a5f219c6974f4b805e3d2a863c36702ee3fde6fd8e4d1d010946655825119413d862bb883e97b315dc0bb8bd89d3717447b04e858b923a1266ac5c31fed22e61d78cd483bf06cc0b98e9a81e7077c0588c8d01e5198e320866311aa369c45c50938afe395a81ecd4f1f5716344d542238c86088a45ec36d1fbd1ffe3ff80c2905b424c0d7449d9062245441688a301b61b1c24e46298766417a1ffc62907fe3eac45e403f807e40f26a1c20103fa060479843b5876a0d9c6a150c58b8605341d888eaa1870df43b4835a9d8f0ee42b18ec6893f106c263849e9e7306cc41783e70a9621ec43e8e35103a3ac43d4477f8efe3ce2860c14d1da542fe1dc8ebc8a17142c7154045808a05d40cc50bd82e606cc1dc8d3e9ddb3bb43cd4f0d8b863c32480c8ab0b2a240285dc14b06da42ec0e3881f103a39ac43e819702160faa85dc109020e42e61f590b79d56065a5eec16317b942d62e1814d03913ace75981c68fd3177c2e1850f037237ec3bd87e88e0306cc3804e8f9d1e22ea859cd831f4542c640d881d1c6a23043d4853d0be142be0d983b9039a206c6c18e351f46152c78950ad978237da855c087035d42a634d8dbe9ecb0fac088835f1ec9365e06a80fd03c20eb41f34089841e02225b4c08d035d202e405888093ef1f0c4fb86de96ab18ec1d0831f1b2d211631d8b54847b07043c483d3074d080e1018c75049608f2101c20304ae08f2111c223108a1982223c231088e2da2853c5d108021222771cee30be1429671d8e2aa14703ec0cc40ad815a034a7a3cf4715993be628a82fe9c1b0af449a4b038e762c0a6bfcd05136d342605a80f09a0b275439d89cc946728cc4d083af134533fe7318e0c8907179c2414cfd830635fa56fcadf15b21cec5424cfb963e2a7c39d8b168de706140c083d68dd30ee40d987711c52152c6ff46e78de61ba467d86e719f91bce67f8d050de63422641cef918c10c3618683090626320a186cc89061a334a77ccef919c50226163844504f20146028903680ff01fc0448ec18032383e6dc8a629bbb0d847004dc583663ba4687853f1c1e206a687c5c31d8120ce26688329937175435e8d4880ef077403b420d9936212c14580030012083264dc83710be377264bc01f01423714104434b869608ba310cd0f1936188464b4d0f8c52188c68750a1851a0062821cd5720853f3e0a58fcea13f1dd4452509d86c20f9284dcbed07cd3e3629e8f8c8c130db43048740866339940a182db0e620cc284cc7711c4d425e2738f7699af020c66b4ed98ec20edc76c50958ef6389a74ac5c91d293cd61b58bb490ef1dd443b48ed90f623b44138e350a7a3cd2713c3671c4d3fbe1dc8fef1d8d10e62ba841b0871424e6e08e9c8bbb12f482185dd117d335e2a3876920f60d7264ac7890ed20e9c4698db8869b2b8c29b8e5b090e15f47ad434b86960d3262fc6b509190c5e18b8c5d192a0c3c6414317862e317c1868c68862f0c5c1858cd6812b004c007809485cb1c7c1725019831a151c2d981e083370d9c0cd46758c5e19d2741c5791d053ca62c28dc3003201fc225404d809a406232bc37505d237cc1ab86571b5513e604785850ba210046f584f91ce2112c0ac8dc3018e3ca2848c6391eb5423e1908d20a11b18b43a9508b802a005c0784f1f83663c7c2f950898e76416a150c5bf0542207446085f283ff06cc0ff504b995e412c0874e079c0e2e4a843c7891cfe11642ad848f094a3e22842cd591ddd420e01886310439420628b851302d53c5e2e280c11e2e3f925aac32916a901be022801d01f601ba83fc0b3052541f6265875888c70f4c0e087890bce118a83cc53f0a9210ea83bc06b09a6308a830d03720c2062c0f04e9f8afe3a7a5eec57d17b90a461e183f105d20e841a9832b065a08a41138e990e9e1d1c148861687e30f0c1f8430599ae32541828ce29f8322fc465887111060e441f282db1f8124263b883b9036620bc1f3854b121141d644f8e35093941962e08ff690b70db442d4e2d8b92207470e8eef1c5a390a831c81b11f63bbc7328e2d828638b2817c57f0ba240bc72e4fa19a5a355c7324c8d895e12cc21480ec98ff31fc646824518e13dee6f38fa09e6f0f7469543438ec20d0a742c14b11d532be2dd84d70be517762ee85bb1ef504e609c816489bb137465745478ed21efa24ec49f093a151c79b434585e60d1400c821104f5128671588cb1106230440e88bf1c6a21c42df85770ef60ecc0dc87ab0726417c1f381cd06e241a20ecc1d903ae15242a585930b2a128474287aea0b706e447c5059876a05f482bc1b3105d384629e8e109f273e4c19750518b7e17c25a4c3530c261d945a45023831e0d5a7fbc14d11d53cce0dd83b103ad15161dc8e351b061512419c89f1b063cca3acc5bd0be516262658759117e1622397c36d1bf9105e0e184168a3b15bc28e468d8eca1cba240c4810d191a5e384883281731a5c05c47018b7a1c027f0c1872045392e0bb8fe0874715cc725402180420e8a50cc5bd14322f322dcc5bd0b71158e0dd8e351b061dec2b14f478e762b1273ac3b90d8e3fba599c5e71ce9163606d8a608b13036c2658ff70bea16342c4853b03ae) (q (ReplayFast.packedGroup 6 0xa1c02a89c8800b0fbc08f81dd03fa17f42fc81f70b0601dc3dc821f00090a1e5558abb07a22b5a13ac7130f8e351c52e826f95aa2c2440789c682ab0dfc00f89f916b22f845ce827d041e05aa039c58500e6373c0aa42258ad616d402c81da843f17942d48dd4841b12bc079804a800b047c3dd80f300ee1ed402587bb023e07742fe84af0b520012010c20d044a008468c8d1b1966087c61540218042309c65c8cad014a0e72112cc35189e31445fb821f886e198a010c4750d02304465d8107004108366888cbd18a61a0468e4207823e015c5f081db016a012c25742058ae23a2a038c11f03ba0ac4824807082ab3e1c710846116b101ce2c280931c4101c61f7811f05b2000c15883ff04f901560d986f8809717942ac84a90b69000e38b8002804b320c1888c5d062631a200fc015002e03b2002c00508c203b2002c05500b217ec2f287b90ad5000e1f7811f05b209bc139827500ee07740fb81fd0b06000c0d7855d00aa076c07680ab016602d4158862b18fe1aaa001c3d707de047c0ee82d904de27e403b8003015602cc05880b5056218ac63f86ab0b561bcc019908080070fbc08f81dd03ee06841eb81fd0b060b64139884900ee32040b080030ab61bcc73b83da8007077408f80ed00b20f5c1f781f703fa160c0c982d904ea27e403b85e50ad6193c001859d0bee17346b684af00e61ef436d8d5080070c0c076805900860e3c16c826f04e609d411b884913f2179425187b90fae37641ed8791169e413c3bf833509da19c430b839b085e01cc33d846502aa000c10f8005001231f463588e310820892004c01f040a00940384005996a31e464f8623192d000e103820d000a0b84004884b0516000c03887f30fea369c41a80a1040a31ba004c7e50fee0284038801f18dd0016002800900e2012c145420d90c61f9c3fc884d209a01c2103c207050e2ffc605820d044a180c420849305c50a1e4718841044a2fec311820c840f30646028bfd0c461a9c11287e511c105562ff860702aa087c1438c1917fa1a9c6c78206850f08341718bff10ca1fbc353421f9802303c60688e31082087a0aac6070bfe0a1c6508c6b193e05541034287850e181c2ff884b10a220dc42f87ef20e20b8c6434ca1843e210441a889b20e21a9c63e4c878d4e321a640c0ed00b2005416c827513f217940b590811ade172c3278c810f721f5c6a48b4f07b5320669a8dbb172113b62d7845f0c2e18b43d144a38bca128c27384ed0736034c6a846f38b5215641f7811f03ba07f4650807687af0fbc08f81dd03ee07f42c182d904de01dc1eb83d90de632042ac85a919431eec2fe84ae99031da42f284831dfa193c02c8b6d01da02ac05982b08d5707f42f28c810d56139c2e684af0b6a1ed421384c307b132060fe85e50bf216d46ce87830efa0f6263fc6891b3d238e249889b05c6180c353439d8d0a238c023439b873a0e6a63bc13b02cd16e62dc85f498e307047d848ed877223b2636c5bf1e3d307e26b8f16982f15bc78d4c098b923f2a1ffc0b321cd00ae01583fe980f061486145bb8ae64302186c5bb06192d6e08a8b5a980715cc7864bb38e4a423212ac78b04a92cce36b8b3294270b1c5094b8b826e39024ffc5cf1715240e2668f4e91ff1e246ed4081801a020223fc5bb08fd1ab60e289fe8d031a0447f468d8b823ef2281c0910a0509563b28e1884a3174c356424d84f206a413d424b89ae412a124c5c70492164c2c88dbf10a909262e380c108f62ecc44c859512061e6a123c1bb0b7a3ae2122c78b0d1906b61fa834b035a0e32120ca8f153e136449e423f8ba23d5a11dc23b047e300c12d8259181108fe11d8c0719420974655423b847608fc1218245183d08fe11d8c130496331211dc2410492091c60b4239847608e463f82410492320211dc23b04a2093412a8ca4847731c4636825b18ed08e611c823f04753bfe3078efe83ff16fc0ff50ff8296318206ec0a301ba1ff20e4c5c3017e05440e450fd841e0e1413b4b69870a2da287dc5bf1f0935de1078d76a1f305143f14327857e0c9c2d24f1b829a3c6a83ac2e906ea3e4a0ebc1b303ad1276266849c97cb0d9c5f2819a9fa341d47e84d63811e358a87bc9131caa41f287ac575201d43ce36387610f4d43c61b38fd6a1df05340cd50ed9c122302875c1430e62345a504c14314113f367e68dfa9a2f17247778825120e390a3efc5fd1a2d1a963ef86a498bf13fc0678c5ea03306e442a4a098ba614c23fdc4f70d6a429a3f0c3d520310c362b78a08860b0c3418240c38eea17247f28eef0f36008c05280c30ff636d23a0c36d1f8d0b7e3cd82df014a1a0430f87410fc223ba841c3711769169e2b985a684e309c484150e98ae23ba27afc1b31ebe3e8a351c67d0c461a8c6c790709f0b38ac0a58f84a1cf07745ac50e594ce157a871ce3520c5438653a822d1475437e0a58a2ea1bb2f3429e8f12a1b7106c53050d98fa229ca17ec72105f93f4e13b8fd30501435e71a881d1d6238ba86ac1570031434e36080d5212d0f86034857906ce0f82868c14b217108ee11d8cc48eff1d143bf4fc79e1a43043128fc6a19f1d94866c2f506ad432e8658cae9ab303046578d59038d3dee2f8853f1c35076626681d89d97035474b41d98772076275dc7311d3d0766363849d01b607620a7c36d029e) (ReplayFast.packedGroup 6 0x5c008813706ba0d5c6f382671cc60a4c5e98405171d0a8e1ee81f702d20a8c1a58c691a02343416e8ccf0de2052c4c742dd9a1a340408f827318b612cc68384970dda297a151cd0507623d1a015c31305f61da4153877d0f121e1401585190e7605a41ee838d0eaa0d2a0d6c57b178d00ae18987890f0a06b40e883b100561e2418b83dd0f120e344bd836d18c106b63c2878905ba06b4151802b9b160f7418981fb05f61da41d6877d0f0a167c0b4857b02d20f741c6835703120594815802f0e6200ac1b5836d12c10a8e1ee83130546255a0d6c31305f60eb41ee85b3031a06b40f042a386da0e3463041ad8f0a1e242d581ad1b160a8a0d6c7690bce06b216ec31305f61da41d6878907ba1e143c385b30b56179c0a1814b12ae06340f08349040241fc08f811705ba3fc2151c7690f0a1df43c4838d164e0d5c6d582a31a890d26189877d0f0a167c2fd8bc713150c4e17d8769075a0a9c3be87890f0a1dbc2cf834706260d24188875518d20d2c1af837f02a6269c2e481e312621e6450a82b713e10d2e63483ad164e0094671836b07be333c130815314290d2639d87890f0a0eb43b483470efa167c1888a6486271e243c283ad05f61da41a3877d0b3e0ec41888f4707621e243c283ad05f61da41a3877d0b3e0c443aa8c6902a60c4a1a3c1851b16069c1ab43118afe2f1a12bc73b156500ae60d8ce31bc21d4c503862d19b6322466f843504ae00aa17dc7890f0a0bec1d68311117228ea18bc14b12cd0c4e3c48a4286231e2452442e38b921dbc2cf881d1c3a072c6ae879885c31ed466c42dd80220bfc0d6c357035a0d72153c77d14e50a8e3058011043a2d84012428b84260aa415586bb01a50a1e1bf834a84eb21f41f3426f84c60c5a129c87110f508960c681e0843f145c77c420d89ce11647a08f0284130ee42b08f12840f1bac604420586c20b7466942038ef60ecc1f28e291f1a22020edc62320de36320d4c379035d03de28a851301ed055628a85130ea103de3cf875081e718dc30b40b1841e279a055c27913cd02861328de480ef047459740738c5e112a038c70700ab1a2436e4021a0a608ca00fc02f18ed00162d485130b363384208400383ba0fbc00283db066a07741f7800507b20e3c00f80210a2607741f7800507b60f6408f8077000607dc0fe85fd00e617e42c182d900aa11643eb87830d7a39fc6a4848903b60a9c7c8405583ba0fbc00283db023e07dc001807703fa17f403989f91696050c0c289e50a260f642fc85830bca0ad41d680d50fae1e0c12a8d311a921d2430b845f041a08942da86c10eb606c402a83e70df221ec43e8e35103a1eb40e38a5d0182248202ac3ad14a61eb44898e0504dd00860ee83ef000a0f6c08f81f7030a01dc0fe83d9071e007c4f28513000617f403985f90b0627e415a83ad0e261c343e680210e6201547818b4b034e058459a80710b5e087c103875b0e4a281c0d2827d13f22d2c0a180d501422b545688a051286134c05840a187ce21ec43e8d831c6a20740508eb103ae1ea44ec40a190fa387440e887b1c6a3c4c52e85c51e2101c602a85e501e60e6c5cb863b056101564fc80ab191a1164069402187de047c0ee81fd0f9a1c34389800507b607dc0c2807707b20e3c00f89e5000617f403985f903262e4c2d28e9f034a069c01080ab2082116464640219e0627e4209885d0c321b9415a83ad01aa01540108071014203dc23985d881ef30c418980f704a62fda07bc0f706262fda050caa501422a8a07bd071107220f443788b706e60c4c6298c510c8210dc33240718dca02c40388c4f189631345fa8c331f2e1a8c55289b7150a171485740b1846e36ac1018c2280e31b941ed82b500e21f7c68a8d131852326418986a3154a02864db8909150901c637280710c86190465882cb1b5501c633088d511ae23646d3883510de41ac1b98c9d18460c240508c85069e31d2010c021187a33a460e8c8b19ca007412b864101ee0822010c0211882310c5f88c2f187e095c21b86a315a22be437489c2804311cc5948ced184233ac647843720d9007e0ee83ef000a0f6c1ec811f00ee000c0fb81fd0bfa01cc2fc85eb0b0627e415a83ad01aa01c405887d70dca1c4c386801f06be0d1c1a483790352087c64686d3041a02ac059878d19c21864208805502aa0084102893120ee2bba0aacadf1afe0fa443d8d8303ad015656a8055138d007e38681850596007c10f86d3041a36ac1cc8358803f1c341228185003e27e42b2876b06a21b3c257846116b206bc0b58617016b086c19640b187b20f6c2c1801f13f21f343c182d906fe05546a480b301620a8c019816b004a28ba038c1dd07de00141ed83d9023e07f40fb8583000602d43e687830f3e0b641bf8155015602cc05880710eae0ea205ac1dd023e01dc00183ef03ee07f42fe80730e62001415a83ad01aa02d41028ad900aa2732102c5c7050e09d414589c313aa081477588ba8517171c15a890903ae20a46af820515ed09d62e389bf03ae20a413a8ad0850f0ad41438ad3138225140d980c109a62e12143c5c7056a0a2c1438204851701544e24287914e360c0eb89d684eb357c102426f83ae269205ac1dd023e27e403b800307de07dc0fe85fd00e635c4398800507b617e42c182b501aa09d416c8155015602d4670826f075a))) (q (ReplayFast.packedGroup 6 0x188e6ee8a2e88c3136434f84608c33003481a82d3042a3f4a303ceb10f35180e3b98f730f35146e72c8deb0e62050c25743ab8a361e52032c789075500760e381cb032e00740db81b500ce01943fe45ff8182208c44e8f3d10a917de55a8ab30bcb16fc2eccee11a59171655a8d2d156516a65638d2d1589166e15c82b712a115860b48c77065912a6254837106ca25e228ac5d316cd13b61c290aa89bb06ec1d88e36895f17247c140f187a631c2059c0b301e112a64b08a0506ce27d2251c70d0f7d125e5c1847316f9124e2ea848e88f7174473f41419b72356c0a0446788ce296426d8a5488cf133c26b892e88c3164c2ca8eed08f5117e0dc89ee886b1d3c72d4427962a15bc2b9898c86a31f2c53543479c1616346a58a56854f28bc1a3802b0f960a9c1a88fcf14d50d1e1a3896e882306e42e48bc11cc90ffe2bd902a80e701cc33b43ef903614fc85943db801a3d221ecc81d1d6d0d1e01587c9054e0d441a3802a873713548218856868f1ed40f781b90efa0d1c25c83ef07b20e6c1ed84db09aa1384498894717a225221edc3d907de07943c2877d0f12167c1ed89d1062238946c581a71bf228e21ecc7cb16320fbc1a381ef0b3e1f2c0f287850efa0f6418887551f3624c426c84df099a2c0457683ff16190fbe1a381ef0f960fbc54d893b09b2137c2668a8d150e2a541ffc7b31e550fbe54f84e112790f6e0dc8a9f07362c5a1ecc7850f12362c0d38df9139e389455a43478f9607943c2877d0f620f6451787890f0a38941a3877d0b3e0c443aa8f9b14c90d1e2e48143068e3bbc40e88c10be62ad21ecc5c90b3e0f640a18eef103a23042f989ce87b30c443aa89b71a0a31a40a989cc873b215c061439b8ade3ba21bfc22906b50b866d6835c80570a9c1a8802b05c22a143da87b10f0a1e1c3be87890b56167c2f3839b0f8e079c2c18add06fe06141ce8825120e1a34732885715b21cc456a831117a6362c1ec439d83723bbc687814306222b621cdc1b90b921dbc2cf839b062215fc0a182e30396230440d8825120e1e6c732873115b6176c5e687590a7215d443c8ad108ce396456a42e1854e0d4401583db073a0f6c3da87b1054e0d440dc802b0f0a1e1c3be85ab0b3e179c3e382e113022b74468881f104a22ac483872b1cca215c56c873115aa06b4816902b1cb22f4c09b8ad10c2e15e46f38e4b06ba2ab21edc02b15090f6630b83d79bce0d721cecadb1f9e26021cdcadf150a2b6482d856f15b50e66211861686ff26fc7128aac85c315b42bd8ee912fe05a40a582e086a31e240158a410f920d443c48a4686a300ac3c48abd0f12289c15383510f121f2c56343518b921df43c485b30b5e1dbc2cf835112f6052c7158f851182230c46587311e8e207470e88911cd620347bf81c70f363d844de80bb0d361a7c55383cd031a2b040f481e11cb2123c4a080d5157e12e470584dd00d21bd483c43518f0a1df43c4859f03ca0d442e4876f0f321e6c3988f470d3e26f42bf8ac103660b8c72c88c10bda2afa1a8c905104626f43028f7f158a050c188434f89b639ca1a5c18d07961da41fa8356869306ec6c34287850e0d72189c62f0c5a395a17dc3bb156d0b863aa8adf18d10a8e2df904684df15dc1b38267875e417a099c367214900ae0158a2e804704cc01187eb05c9093e49482bd145900ae01582a70efa093c28c873b0545093e3c482a70056093c13383e510fa20744b78e951491099e127836d12dd093e01582a70efa1e243c2876f0b3e093c170836105c21df43b785c904ce1e64482882304de0a8e3aa87b519e909be2e487850efa1e242d5859f0afe0c440a18d8b03963bbc0d98aa7137a120c1ea8e9284cf1e143be87890b3e0c541848263158a2a9c18887690f6a0d1a131ceef1fb6427a127c35f034e0f94188887b10fa2b14438881d1c3a06e41c885c91d7e3992015c3ad05f61da4151818d0b66078401583130f121e14127826f1b160d741ab826304ce1e243c3907f07ba1f1c10082dd822e0aa2137c24f075a0bec151818d0b660784015831307ba1e143be859f04de2f1c2a9857b0402048408f899f0f66196c38d8ae31cc509be12782fb054600ac11b8313054e1df43aa87b30dca06341d685b303c20f743c387890f8e080483f80f9023e045c1378d0d196e31248348cce84df1cec532424f85f60a8c0c6802b06260eb43be83dd0f0a16cc2d785ab0b3e0b7418b81eb0f6617f42fd8d5304de2f1c1a4824e84df1da43c287890b3e362c0b4835d06ae19641358e631bae1b9a127c7890f0e0bec151818d075a16cc0f0802b05ba0f743be82a7062e1ecc2fe85fb20fe1da42d785ab0b3e354c0f587850ede2f1c3aa826f1a8a005c008908b084e398c1458213004a0d7c13983eb0dce21f434d86bb1c3a093c3cd85c5160509be1ae826f06ad0d263aa82bd129a34343788d00862f1df43ee42dd875a0bec3b482a3031a00ac189877d0f120f743c285ab0b3e179c3ee85fb062e362c0b4835d06ae379c7318dd704c60b7218bcbc70eaa263c67d814b18d10b763b483ad0f0e1e241ae835704ce157a151c02b06261df43c483dd0f0a1e1c0fd81f70f8e17f41518a07179e2cc4164855e85470f7418981fb0bf617f43e387b3075a0bec01587690efa1e243c287870b5e16ac2cf85e705462e4c816902b1cae) (q (ReplayFast.packedGroup 6 0x3a5c10080e91ad60e9a2e2c64b03820f4c1ee8055005614641c4906103ba17146b580e91e62155c2b388e30ce609c4318863d1d2219c2339c64b1ad603a479886950ce61e5c4d2467381d209dc042812d1fc1171602a83dd07a6070401583a684e7032c02040919bf63fdc40e81771182171202ac3dd00aa0ad40488611055a0c04135c11f0401024602a82b507ba09ac15683d5031a09a433b82d9012203a48108e5e84d309cc134846e855b08941568517875e28ea135c64b07ba145c33b82d90f2e02446ef8e5f0b3a09aa28bc3dd05930b24100405587ba0154100446f8ed20f5423742ad97d6262a112caa712f6236456341dd87ba080202ac3dd00aa07743188da30ce618443b38e61062e0eb41ee84a911f9077602a867703ba03a472f85b1055a0f5411242ad80aa19dc0ee80e9096a1e5c72f83dd0b3a192c6ef826b017213c425482ad019623f41d6902484d735243ee41dd80aa0f7413580910c22145c6de876703b918463b483d5062d145e02a826b012201cc1ee838b0a2d01ce73085550aca1d9c08e812100e509ae02a8eff07ba146413587e107160c045a885170f3e3c0228bceff0abe2d443088dde86032604730426b80aa024632590391b45015602a83dd012218ac18080e501c209ac10a80190a2e06f42f387dd0f421a2c74481dd83ba0c5a135c62b00aa0f743ee877d0d523d447448e6120fe09aa180c20f00aa1f84048862b07ba1464180868f1d12398418b83ad0526003c00b816711ca0d7c47e4317862e1efa180c0550fc208f4135c5c30552292405d826a812302441078117056502464bf820f00aa1f841ee85c30a321f743be82b3019602ec057809107a62924135c99f10dd024678a87e10f7e34e479888df0aca1d8c1808dd12036017c135832a80ab0154074864b0dae2db427880910262032c3dd90248daf015410786d7055523f671e88fc8daf1b5c3dd89a581d234e482e8f3103162664159499f903a23044c5c519084e170c2f888fd931a23f455a498187a615a479840558c9601543258d6b12ff083c155496185562d8c15743bf8a320efa47cce1f17990fbe0d98d0f07de23e24a2c2b91329093e5c4861d049d16ae0c085e70b560d6a198ce1d06610cfe6698ca7067e33624a1ccbf19920ce465145ab92863d443f085ab1bce36aa4a1c3d50302195483d823303c201742d684829277050c71847ed8b86143c4fd87ed124524c60dc839d0eea0e52497c153201924a61b3819b1d562e62490c3651769244e1d7833091fb05dc1b38ff71489238e0748db28c0f05342b985c30336205440e8e1d0c0d238616d80c30729175e2eb8646877f054c1df48d982ee43c240bc367102e066a46bc20f0663427c1988eee91ab13ec7cf48b980d2131c088480b86e2019c1f5880b021922de27a844a913b06cc1d88d0a90df06e40e6486587a6350a039c0730ce519f679584211f6a3ea2011c8730045033678486dd00ca116c34480cc83b719f40ed48638eca0d5a42fc5eb0fa9215e0498fd290a3083c59f884da07e0aaa424c37d1bf1210e1b78e169083030412542498d3e1364124483d8b5e16c41d2483985d6406a3efc3f30fbd20de1418a3e906b1a6c59f47ff9f762d5a129c25307211ff608485f28ff3132c2f94015802a08ca3fbc5bf1fc518263048fe283ff06e42df83b1104e0f9c3f781cd021203f40ff47ef903620746c188c11ef51fae03484388fcf1ffc43147e5917e2304438881d00473874011435587660d523efc3f719911ef636586608f730f543b488d30302078446f85ad010e05747b884828f6b0e1410782cb21fa09340d28d768f6713dc5b9440d81a23852201c2e90f12335a002c769173e1c0c3668cc3080610342c38da1000a15aa3d8c8c120a10f8e0a490f8819b36e4066848e818f031c76a42c39e2a3cc213dc27f058609ea121c3b706ce15dc1f140478eee090c5b580468b170edc2bb83e50b16389a3c3c6c715d50f8e1f183e90b17162c5f647858d361c14197477386c20ebc82f8e7d0a7e14f4697887a8c130af45f540238372427c2e48e651dde3f9475f802286ab1dc42de857711fa2f341aa88bf1182232c3ae875f1c6a387444187ab1f960f9430f867d0c110f8e717836707c51dbe2608bbf1aa91db615982a91bae2ce23a9c5cd1cfd012e02c85590b6a012c6844751847208ec0188b3a8e5715dc77147178e4a1db2383c2ef1b611bd633386168de70a8c4c943bf976228a20ddc77b03760efc77b8f5c8de3379c32782388abb05cc57e455b8aba156c1ab46eda06a0a02375c60b1e491b9e25788c08db70f1c3398da30ece3e22369c2bb14e11b3e1e58c068d570da451d46a789c23f0c692423184620d4a351cdf3173e0ba4118c655046116e63ba85b88d1b0e847ff83a68d0317547ba4231846208cc3b490228cff183c10e467b858e279a332c1831f01198e35e85d50921198630f884284130ee4789875d0ebe15043b885df0b9206cc4078209215e20a470e8893181219fc30f846d108508260d982088c8319044ca465b8b7a215c26a8f7c8c870ebc73d8253213919064ef8a1b13ba16f41dd81bb02fa07547b48fbf028620a46c18a15103a387445f81cd0b7a1dd473285f10eb21e6c398856d08e63974506463b8776340c4148873213e0b6c70e85c91bea050c7008b711c85) (ReplayFast.packedGroup 6 0x143c51d8935003a29bc4a18921067a0cec19c820f09c234cc14b8299116231cc0888a5b009200242ea908721b502467068a6e801b003453940718c1619ac11a400d801a017c2e18a6b0ade17c471e88bf118221c440e8e1d06be28ec52483650162244a02fc5171491010655a83af158d003628c800507a607043c490610f2200343da85c303c6010400eca3b14d6279c2b7801d0be101063da802b926a0adc4f3401d86ca231a00dc15d09d900363c88bc4800b25bc00680050a32053400d8169003a017c3b4818d0f861d543e38b7918d207ac2fd85fd19f6253463384df099a42ec5448efd152d007600d8573000a1f0c00e802b0c3a28ba015c573154627540d9814f1c9a343a00ec00d0a32006c00287c30eaa09143e383dd005605a40a685730ed2179c0c681eb1d2e07042fc85fb0bfa093c025856b16ea2df45c382d919f6253485d84df099a0904544867d152d006e020801b00e2001200dc01b003a017e4d590c51491007600682e9003600741af83d10d46170c0a6805f103e22ac601873107d900760a685c3012205bc0b9808313a226744a283eb10fa21fc40e8d5f1c3a39ac75881c70b761e6c23a801c812305342e18e81102a207402fc1cb03621c8a00dc00500e2006c0068055029a017c1af83711492345c3988b5313cd017e00d805f001a01540a6809106ee318200dc51900be00340028055031a0f543b485c300360d7c1ab82eb18ee374401e89350bfa29246fd8775104a29bc483845f0f363bc452d401b86061464048823706ee0d5c1758321063a31dc6e88c3b135e3224671801b007a00bc3138cdb1836082c2388433201502460a6809101e60fac43e887f103a39ac6fd819700ce2802079c2bd0b362882048c941124e37ec2cd8bb680bf07ac002405587aa0152006c00d00be25d40a983dd07123cdc28c8169000a02443e18990812314643c8873b142d017e00287c7001a3cdc002805f1fd23b3407987c3012103ce7f4814d0b8614643c8885b1afe37d453c405f801a14640b48f3707ba0e2400281eb00be01c63e18a7280bf05342b985190f221d54631894d1ffa24a467d400d92de0034020c7c70009003600287c3001a0ad40a6857317ca28ea006ca73147605342b9819b0c0e2054735869b103a21fc53781c7124202ec5d489e6800b25bc00a814d001a0f74038802b008214640b484270f821d5402f8f510e161c0c38487c1031a179c0e08e97048a080408e8117000a175c2a7855916fe2d1c5be8b2b089e10dc24b8ae6808301044b7409193aa0ed455b40738ed20f540c684a30b6609ac0f04071802a01c41e983d500e501c64b78519084e010402a805f8b8629ac2f888c1103a37ec5244055831a100c74b4041829a146421385c314d617c44618e6b033628ea006c00d002b25bc4d58e0314d500361ee851901220054006821517ce0f543b481dd023e03ca006c01507ba08c416c8215002a047c1ee80910ed20f540c681e10fba08c400a861100aa06fc370812705621dfc095800d06be0ad469886550ca60d7402f831b030e01041fc85c30b8a0fac6af88810b763954696898c801b18441ea846f0caa36ac093812f0466003400986e1204a01c4158423187ba0b2400a42258e62305a00ac3dd012218440c683d50ed2146400a8215044a03cc83d835d063211ba079c611031a0f543b48d3903c216842d981bf0fba1dfc1188319064a0d743d186550d1203ca118c77f031a0f543b4846f06ae19543ab82330f46003434486371b3508961ee81dd0401085602a867283bb063410a837706ae234c175818701c200620c3c18d11bd00561ee820107ba02443088055002a365416e401587ba0244308818d07aa015469c81e1036206fc37087dd03ba1dfc00a82ab0552048c3ee81871d9234c200ac05501221da41ee8611037e1b842d885ad002a063428c85e70caa08cc02e856b0b0e397c36e8689055500561ee8201012206341ea876900aa005411280e10ce60ddc1ab883905010896048818d07aa005469c81e1036206fc80d828106ee0776318881d0b89061e4cc82a881230154039c22500e625bc28c814d06ce17da039c519084e02444c6826712f101561ee80550d160f7402a807305920e2a055c5c31d0222a42dd407387ba080402a823d07a607043c49061002a0a54095827d023e0f742548f3102de25bc0a688f314d501560e083d3002a0f7402a818d1d2e080420180e101d2039408e88ff00e601de1a2838c80e707041e9878907ba01541008e9701d22e7c2378f09074d0156039801503ba08f41e983dd071207043c4906101560f4c0e0878920c2015414689e7047600c403b82c281570f741c4805504fe00c403c828d1e2a3662039c3dd040208f403983d301e20bbc10c828d00323c540728f3080e700541e981c10f120f748308055071609ec11e81dd00f236640c3828d2035015611c80aa802b0f7402a802b00e60ad418b82ad07aa3d44134864b071a3bfc118846f002a0bfa18bc07307ba0c5c345c26b1d2d0c5e0398055056a3cdc1f588811caa0c5a039c05500e619ce2e2881d0c6206e452446318b86343c5d881ca8b8b230418bcd2d14d501ce1ee805500560f4c0e085c50c220c5c180838920c21f743b187670402045c039811d1afa3edc1478d31055d17160e083d307ba0154015864b0b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x546b187e3065e295c401873101be0c3406e439786060c6c079833514d60ed41cb838c876b34b4460881d117e38d443885c303721dec1d9886f07260e4472887a90f5602943428289028e1d746d74397833e29221c6c00519cd0e264d583458e0229ca19dc3b913550ce64de870115990cc61d98396864b06cc0dc89bc85b3170c4b78a73029a16ec3cd81c707f21a6c23a848d14b5049e537878714c103ce51d80f314d60c6c69688c1103a22fc71a856f0b8614641db8e2f213638f42ca8eb1056a0d7c0e6814301760244015820f024d03ce0798a3b14d60c6c16c81e312dd01268638048864716145d1431b800a29d20aec15d04320caa18cc08d173904d673489648157131c20d8f27093e130422a87bc8093177c2b9850f1be205dc02483670ec20edc0558813102a39ac458862510ce38d46af8343026a0d0218bc03b05650bbe0a985d885d70f741db844313410b9e3b08d3c85cb372c1ac42dd802e034a09ac6490269091e0dc877b0766091a135c8711c6a22ac43e839304d60e4216cc3670b15094e3018252840f1dc440d8825040d0b261dc81531e7108362e6820c858713642b8806b0cbe0fec089880908790ae610783ed05633ad419542998b860a6209ac71f0ae6177c2e1850f1f8e1cfc3bc88ef0f5e206434182e7026a22ca156c37100ce42dc5cc4299854a2404601427d86e2019c85c426b8d0e1c7c2b985c30f520f943af874084a71d7c2348660840f38d448382070f55093e2e1873b1c2222d20ffc18f1ab636e45f4416b9fd61482024c57321dd00361b08ed8800b01243e181ff001a00145398dc5149100361278048800b01243e380490f8607fc129800d02d606cc20a8d0f104220944748907000a09ac5cf86c1012224d45398a6f0646296a002c1ff02d606cc687881d10fa206c28c800d0eaa094c00280490b0609f45cf82450d8202441f5836b126a29cc53789e7106643a45308a5709ce19f213ec1ff082a00347fe903107dd05ae28c800d0eaa07fc0a98253000a01240f38583054e35fc4ea89d1123e12bc30e82bd10fa239c2b88f3507ce0fac4e1899d075a0d7c1b089bb030a1da45cf824517360d6c36085fd17161954191816b1b6e271c01e814f091909ae55b8ffd147227845584253800a07c4024420b88421422024c1ff14d60124058c605135501260ff8153000a060412985c30162082c535856f1a5a384c6ac88bf1182232c398873d113e20746af8883101a343c72881c71da606c42c981b501760fe46cb826915821f0435e86631592123421782bd09c2139400581111586012424d42699936296a133c0c11d6634ca129c1ff14d624bc53941ff945e003600687c304d606e40ff80f9001a170c3e3809104a60ec444e8a7314de0f9c41780bf017a1dd45eb887b02f605e443886ef0fda1a1c1c94253801a093e002824183ce26aa0ffc005001a00760f88934801b0034120826b037229ac00e8a5a801b093c3be800d0efe1754002818506f21da43e082410b860f745358d2d1182207413581ff10de02ec4d586bd08de0f5430887a30caa0d5c3a58617063e1a54158424f800a003423282410b86143c13581b914d6176c2b781ff0be222fc4608871103a387443780bd178a1b9453989ab0eea390c301879b07aa1cdc46e8ea0848f094c1f34241926a09043e08241048e093c13583b1000a00341bc8185066a0c0c0c985c314d615bc69687ef198e426c45f8e5110de0ad46c181430176386c7998d6302f603540518215046e02341b9813110d61414400849501bd085610a8a6e849f001400681e306f23a940c285c30a32271c4e789bd0ade17c4460881d1ca2050c6b189c3061a133c1fd873116a60ccc31e8cf70f8219e438a8cf8848f0904002800d0baa11943bf85c3048e09a42e2881d1ca221bc0a38151017629ac69688bf1b063ccc06a824f1e660374530424f89d63c0c35b8f76848f00140f189aa8483082c123827d000a0034752824f14e6001400681851d4a0de42f081b304ce170c1208005001a061475283790bc206cc13387750b86143c0e685c517de296a13ec20b08ca26ac0d9800d066a0c0c2e1826b07621714539881d039a072c0a381510eea06cc2f085c30a1e21cc70e8893213e390c05387e705c909ae002800d04d33a9452442678b8614642878ac70b522b3456088c1103a225470e81cd0396050c6b18abf061a133c1fd8bc308da1e4c449424f8b86143c4e789d5137a271c2ed856f0be21dd40dc8bca848f082c002800d06f23a942e1894f12a6247c4a0856f0be21fbc1d888bf1182091c4388e1d11ae00aa120c7ef14d5082e002819b83c624d2006c00d0f86066a0eec9d1012241620cdca3b001a082c0ee8241033600ac097419b801a00141c2820f0336170c28c82b5012226ac0388df50286046a120c00d04160774706812e84630d9470042158572279a105c00503ce00320eec1f10009066e82c87c713a1061e40e88730661053e35d89e2825f41644d5412b8e8a1c42093c2b31fea0492006c00d01e7170c535856f0be222fc6c18a3b1a0626aa00ec4d70182141a006ca6b001a00743e080b100be15bc2e18091213502c60f18004803b00343be8a6b000a06040f183d303823cc411e90610f8215bc2e185f11196220c04883eb06be426c06a880d117e176c18180050326) (q (ReplayFast.packedGroup 6 0x39407080e9023e047434888ff0dba1954325807708dd118e71588c31cd63d84517412b87ba04ac3ed44619c5622fc51d8e9701aa03a45378a7514e629842648f6288bf2ae41aa8ab6860325ec0198ace8257000c5328bc502560c045358a3b149225bc0018a650e9a29bc2df8e2b1182207472881431196220c84189e706ee2d4a22acd311bdd0c06535800314ca04ac19a805f026625ba095c513178a174c3a6812b1a92326c23186b901d23ea4180434382960d0a221c69f112a387423b8b7b13c110f671a8208886f1e3427186168867033c09842078772081c48444278b7e1fbc72844158e6237b2202c5bf0366340c414881d039a360c45f87fd20b1100e2ba85f087f705cc1b68dfe87df057c11f40659b7200641468064877f0e8480083a6876b377451b41df8af2077a0b8c775037216fc2ed817107c907567bf81d5103a14fc3d8439786ce38021c6c24f14710dce8458d3881b7036c4b843598b92388a120c3b704820f9a1a1c3af0c8638fc84e431b995e3564865830d1182050c2ca83f91c3a36a43cc430d818232bc86588c10b2622546934309827e1a42177ce3b195d0b8e02c84ad01650b262df85f3117e230444f82a509350b0e25e812120050a96289859308a20b8c2da4299880e14d2129cfd50be5093e060846113dd090e1d985bf0ef642c4728424190f6435c43e40478ee216fc1d987e521624374011890c806738ac4618e6b117e38d443385770ec20edc1b38177048600cc1a18e2f0a160d040ce8145008d07663bd83b303b1075e76881d683b3052c1b681d79c520f942a5853d1d5907460a5800c82f3144c6eb8d9c82e3417c43e88830a72207470e859717923f92090cf6f0be5035e40e88951c3a035a06dc2a31461035e4f087310d3e1e6c5e18eb107f235ea031c4050a6901266f590eb1cb1002e024814b001501260198aa9054629ea019c367200d00561d7881680172a0c1378a7a80070c6c00183b900c60054019824f02e20b22001c1210066000c031801512de002c3e68a6e8007000c18d8179053200cc539831b0ee2169c4b74033800628ba002c9b706da256a001c06301f2005412081d7000629cc06d87cd0121000e00a82a50f9a29bc02480d706f20ba4120801500c60c6c0eb82a5016a1dfc3e6878302e20ee40d98583000a14641ee81d90066298400181d1018213644f38b850586035452b8d4d1b4627fa0e8c3dd000a0c6c0318049002a090406b82a503b214640198a5a80070744001403386f20ba405a877f0f0607442c18a61000600ca06bc2a51476090400a806306361f341dc81b30ec20b9c743817d100a206c44b8d3f039229bc3bb87790b221b041dc80150b8614640ec86c514c2094c52d80c109b234cc7af847913d2036406b81471cdd0a960eb8a7281b70c6c1dc81b300c600542e18ec71fde1be468586c101aa036c0608ac3212e2b020ebc31b04820ee40d9804903260c0c03185df0b86143c3b88e69215e1ba44078909018203f439b82bd056e075c1b9882910da3874449889b19263f2a14cc1e7002908361db83b3154d00ce3e68c9b0d7a11642738253041a124c34b8d4f16b627da001c18505d20de40ab820f003603740198e451b7201f4113827706b2000c2b2807482e303e40b8809084d7050c0e3425399361af4795874b04190906024812184820052024c303009225bc18d83b90366018c2e1814d111a05cc7fd90651ebe20a4415881d1abe39ac0e485bb1c1618941fe888911e21cfc38e875d217901264b7812100920c6c13e8791149206e43bd8dfb0fd20a9440d881f103a09aa090c96f00920c0c18d85df0b86143c2b9825305321ccc13e82ef0dca29240dc8dfb0a3e1fa440d8825024109f61d98a4884a715cc18d85c3159a06e43bd83b31bf60a9440d881f10e238d4455839307221ea43d586850e3e1d7c7e341219c6a241c78982531f9501261818121009228ec0cf89aa82430c0c0248a3b14e625bc03180f9029a0a64398812104fa02c44f342ef800a2f8a16cc5571e610ac6046821482f326dc4ea833b049d05c63e68a7280930c6c024896e80c7018c49a81f10029018e18d8063077233544b74121805602c61bb8b9480c724d400a81eb1355012684c804880170db42b981530b860af45cc90d1121621f4034806302e220746af81c7180616ec39e800a802b02c4090801502f2292200aca6b024234b445f8e35002a02c453f8edf076905e63bd83b302a6170c728881b10e2229440e887d1c6a1ea41f2853d0612416a090c015016200142e18b1d154a0bbc56740b1802a29ac09080b1145d054653c888b136d048653580150242078c517893502a624bc6ac8e1314e61cc4134412194d60c6c69688c11c3a357c40e88bf1c6a227c2b780150b860f7431885930b2a38bc51d8e97040203540908117145e0efc4b780e9024e0b64769836d14c20fe47ef8af50a92295c5d78eaf14b50466158832c81e70ba47228353166e156c1478de70c2d0376147828d0c2e00643b58118816b1d2c05a401586360c0c2e180f3066a29ac2b78d2d1182357c1c683b5002a2924174819f0676426c71e802b06be0ae200ac303063603cc19a8a6b076a292418d8a6b072e0cec71e835f0b8603e469688c1103a22fc6c180f305d226ac0d985451f463dfc0e680a302de05ec0bc814302a2) (ReplayFast.packedGroup 6 0x2c220a4c5bf076e052484e8ff31102254c5888e550ff10526551893d152e43dc3ce4145936e3fcc4ea40e181c2029c00d8145147611a420289aa828b038400d83b481c3029c0708a74826711746f5840109ee0564794412b8ba237ac1528af515f10386002800b0afe01dc53580e101d31f04072c5bf14e60c6c49a40e187ba2194005801b000a01dc52d81c107a61e240c085e90afe144c2e884e900960dcc2b588cd01e1029e00281e3135628ec00d8622811f2a3c6ee8ab0803700140058e79011e006c1c48a6a811f29d400d83dd000a002c75281fd000a01dc168808f147626ac11889e6811f05842bf838508c501ce04781610afe0e147b88502808315d45e6401b800a0f7400d87a5001639e43ec4033908e0a1200dc03314ea0704002818102ae0c0c03b86e50f120f4c0f18ea51e62002c2bf8161047a4184632828d0036332438987190e1a0a5c14a8cf119de33cc6228c9108e6076a019ca6b14ea00140c083ad1e62078c0e08157000e1e24752800b0afe058411e9061051a0a3c00d80d5126a00cc2e8884114b500ce289804b086a35e200dc2b5005643f400d8d608017000c532400592de002c00280330602002c002812b00670014005800314ca01dc3728033066201042df8577217e26f4250824306aa18a484d82b7028627541af8127133901060018a6500ee1b94019800b139e0014563809f106224541048b1b0e9a06ec16d8dfd06be0dc41f68a1a800b002c019804100e642fc002833b214901ce020803300162a744e7836d036605cc1dc8dfe80830104019800b217e26aa020c0330016000c53280770dca273c0b983b91f4620c448a8209014e2c6a019c07314e9002e4b78073001600cc02080e104fa42941b68a2e806700cc00580730006299403b86e50e9a29ac2df857714ea03a410184a1048603941af80f902862d4c01540e980162922070cacf05462a92020c073163a2b1c0ec8a9c8017002c0c685e90006299428983dd03823a5c10080d501d229ac01985d3033e1e0c12a85b508a238ac45f889f0a2628bc53088bd15ea152452b8baf0afa108c2978f3b14b500ce0398ce6801701cc1ee803302660104070800b1a56017c72940e19c56230440e85bf000629941ee830301c209bc7288ab902860834729835f024e12a2020c073163a2ad456380410ef61d841b38e28826700cc0398077026629d451d81d1145d04ce0018a65014f174c3a686b31a9100ce03980a7006604cc5678aa703a20382099c00304de117a019c38f00e6029c53a8a3b03a200ca053cb1d156a426458d407387ba07ec1ee813300ee01cc53587c1031a0f543b485bf0bb6179c0018a650dca29cc4b785771c5622fc46088c3119621c440e8e1d1cd6220c1c58a4903720a8c3ba8e5110de3f04517879b0292051405d869b014e0fac1af870506ad029e3ba879b0d36390c30f80bb10e2144c1ef870506ae0d741bb89e71b9615f452b806d033a150c0ba860310f2029c23686a4871738ac460881d117e227c3e08a73173e015474b86c10daa28bc06a8a61117a2934468427b93220d9c55b4133826629ac51d896f1c560d9c463413384f629ac28b813284f70e2c13d9031135509ee13d8a488727264475e89d4871729ac099c96f026628ea13dc78907be0eb415a8a6b00ee0f740e0906112de28ec2bb8e2b200e05dc461814b1cd628bc0ce8061047a0a3c07882f104f60e2c77d89e684f709ec33586f487233a2473042df8eea06e42e4836700060f941a1887b10fa21c440e8e1d07220e4c43782df1c8501de1ee80770fb511d61208a3a88d3247c6ee893c86b7275c55c8ddd15490ac64a0824312a901de537835b0006299403b857f07ba11a40c28475064a29ac2df8a4908ee050c23c860913561374413835f126a0f9c15881ae88f30ec44d54477884e26aa23ac5130afe120c3b481850bce18441ea865308e21f742e9828706121b7425684291a72237c6c8815f1cb50a1e0c2828706ad11c63b4818507aa144c2bf848302c20de40d785ab012636843dc446986b6000c5328077178a39e45358a2f14921dcc51d443f9bba1dcc4de435b94de000c5328bc50ba611c423485e700ee15fc2898475030a2e7c24182550ca60d6c28a8e5b0a623ea430b879f087e1a4434981af173a06c41af821507d621f4440881d1caa29ac2df85f3039a12e426484d50176123c57f435b8006299403b846908e22f1423a8b9f0a2615fc241865307a206143b485d30bce057c23b86dd0d2236e402e81a706b511de289857f09061da40c28efd0852129a23aca2f147637744d543b5953a0ed44e7447187a61e240e0807703023cc40f184690bce000c532857f0a262f142e985b50096120c2b5876301e2233469083730a2a2e32234c00314ca01dc1ee8e790fb9118e5b4820f011a3342230c57513850c062df83251c5622fc4608d83103a072c0a589b7013e29fa095c98d139e2b1c3978a9c824f1d345a9407787ba01dc0fd411f8e923522072c5bf213609f453a40e186022a9a03bc3dd040229ac095896f01ca070453580770bd2000c53285131c56038445f83351d2e227c23080d501d2174c3c185b508a2049c53a4077825629ac03b896f01cb29241518a2e80ef0f74095800314ca2f142e9807712de03860958a6b08c628ea03bc1c10bd2144c0c68e970c22))) (q (ReplayFast.packedGroup 6 0x36002801d001a0cec4b789ab14b606cc77285c71052207404781ca801b00140708005014e38cc00e800d14de296c046801a814f001405380e183d624d2053c143001a29bc52d801b81f202441338ecb0035023e0a18e33011b437c4b7401d80ee00140f3801d0f9a0014011833b07ce21ec53789ab1cea06cc7f786f921a6298200ec00503ce0034011801d06760f9c43e881d1356296c0d9885480ef00143e18a74808f0cec79c89aa8083079c002401b84fa292400d83e6804707c4048401b90fa207452d85c71ca100363e6800594d6000c532800d1492008c00d80051cf228ec3b98a2e8037001400d8047126a06e42bf85bf219629cc52d8e5d1bd61cc40208a56808f008c006805f0b7e00140a181611ca20be440e887d07ca0d7c51d8205145d008e0068a49011a008c0238005030215fc2f4851300ee0de4238846f1ea2379c2cf84351cc501de1ee8077000a008c006808f011a011c1ea87690bd215fc289801b054e0a1c7a886d506e6364472e80e0811f006c49a408d8046011c03b8005003616fc0a181611ca20a9c40e8f5111821b542f9893509962982023c005011a0cd40c9800314ea011c539408d801a292403b87c1011a0ecc53a408d800a15fc03b87c1011a39e400d85bf011e29d43bd8203048616fc51780e1060e37ac4528a5710ea3954464408f801a006c2df8005127a0ac44aa877b04060c1c1b588a5124e21d45cd8e550806251a046c00d000a006c2df80770286057c1588e510486356440e8b0b118202344648af8811b1ac4039c4f70266429a020ce431aae2322011c3dd03fa006e0018a65000a078c002857f0082023400d808f004601ca046c00500ee39e43e08041001a029c00683250082017c2df835b1f720392020c00314ca00140f1800d149226ac23c8005011a061419a8193000603a41bc81611ac629cc52b87e5008103a60068479000a144c2bf808d01d21da42f38325030a16fc26e842706be050c18c82e505b628bc18a836b10ee288a074c00d000a0cd42df819301d204ac090408d801a292403b87c1000a39e42bf81850b7e0234095cedb14e902362df89b713ae090c101814306be0dac0d7808d1339048600189d5008e275a074c339159d03964dd8773136d029e553843f14fd01ce00685bf09ba0d7c03980a706ca0dac53c4073884e050c2df800500ee02340d78f7102de140c70d8d83117e17c42ba8aaf0ee62a22011c08f0036003451985bf000a064c00184dd0fde01cc0538365156e1f942f8853f1c36008c41440a78c82288a039c5bf0036023c00281610afe01dc0398b6902de386c6c188bf0be215d4557863b15ed023e00d800d146600144dd89d50ee626dc047899506ca417c0b88575014e271a047c9d50b7e001403b8073070a270c2ba85f11182083c0c3401b801a16fc0028077154e26f45668d03087e08c46c18a7f0c8222fc03985f10aea2afa006c08f001a0f7407c81fc801b24d40748a6b0b7e023c002800d030a002c03b8121003629845d68a75067623b41a285d301c9006e074801b124a298200dca6b024203a41a2807709fe002c2e8800d000a15fc289801b07ba317c06786b50812123c78185a302562c4a074ca6b024224d42df808f000a00340c2800b0afe006c074833b0e0223b40a48a2f03aa0f94072814306be0dac2e981af011a288a0a4c5bf0afe174451781d507ca050c1af836b0a6237ac0d783f900c2023421c8a0a81d3052453a85bf000a0034005857f0a262e7c24186c1083203a452d414980ee13fc00585d1001a00142bf851300360f7462f80cf0d6a102424785a314ea04ae1e88b9f0ed21b3417a82868243023c4d540e9897a04847b640e58afe07541f2814306be358c41640a789f2270a047c00503c6002c2bf8a6b014e023c070ca5b061a356407283f91411023e00585d1011e070428980770d5e2982047c0a714d616fc047800d1d2e035400281e3030a002c2bf801b00ee1b9426585f31fa222fc46086c90d96227c70e8a2f01c2296c060824b1ab2180401581431736295a070ce97038217a428984650ba20384539878304aa186c134804b08b61d2469d40e1981205d46fb40a783360012047ca6b000a078c005857f00ee023c0748a74811f00340058077011e029c5d68b0a814f070474d408f80ee0014005800d14d616fc0478e9701aa15fc28980a716162bfc5cf848309961b0420c8252814f001400681e31d2e002c53580770b7e023c06a81c10bd206142bf85130ba2029c58980e116461e0c12a861b0096116c1288d3a81c3132c2e880050afe01dc83e82c9117e230420d889f02562be40af81330ff5029e74b81e3038217a43c4804b0905023e74b80d503c607042f4857f0a2625543c48b9f09061b0436a804b129617441618948801b03840a480a70016006c1da8a3b05d611a404783611bba003484e82ef028622044e38e551bd63fe44e1408f8b7e0bac4db815105ce40542c485750d82135c54b8a891e56023a0a4c149147505d639a866082930384002800b0afe17a40c081c1014e144c00d807707ba1d841db8a6b0b7e05242e98783145e0d84006909d028621ec44085151cb6219c71a8e550e861eb42f985f10d8212e429f834105b60c2c35983a9051e185c327871b05960a541c38c8882930edc0a48a2f06c23fcc4a982ef1d36) (q (ReplayFast.packedGroup 6 0xc23a81c701822c2a047c047011a03e4048804b000a000c1ee8d2b013e023c120409f80ee016404680050b9615ec5858023164101de04680f9000a012c3e68059008e017c0e0807703ce006a03bc7830a26178c3a68def090a169200dc08d01f2001402587cd0122000c00d808f08e9017e048812e80b3012c3e180048097012c00281e714e601644b78047213229d202cc5c900b2023400287c700be261c127898e80bf000c0468059000a1f1c02f80f901220d9c1f5887d103a027c58380c100ee215204fc08d00b217241278a5a80bf17241c68ab080b3012c00281e700b2011c04680f9000a017c04887c701c229ca02fc00300b2017c023808d000a0f9c43e887f103a39ac04f899104f62b340bb83e106862bdc5518deb080213d40a18327038e065c0838cdc813f001404f80a681c30014070899312f6438c3ce40e18006033484c82df159d027e046800506ce05dc1f5887d10fe38b47358e830a362afa02cc04b000a079c53980050006023407c804b008e016404f8e6714e901660e085cb0a261e241e98e7f06e6016481980f080b3178c2e5851303821e242da845b08ba0f4c2bd802b1e2a006479880591ade3a24063c74f17a5012e07080470096023407c800503ba1f1c07180c714e5038e00285cb13aa275c0a28ebb06b10386023808d057a04ba06bc3b714e900564c78b21212a2b22006c00513262be41a18579154a003400a40cd875e0834567408d811a24d40f58004813f0d9c4b7408d809624d40f88004809726ac023839712dd011e0018a3a80830c4c338402b82c608fa00dc0050f9a2c844c9801b1549008e06084d90b8e2e6443e8881103a17fc7aa81c6803b056420b400d828638ca001c00314ca00142e5800d0bc60f74020818d03d6007401181c11d2e012c3eb4023800a008c02081eb003a02440068a6f126a063453985cb0af6144c2f18a491c5a21f444781e717320f9c4b7835f06da0dc41d683b3145e279c53a85fd0ed211bc6b7835704521064176814f00563d146d6402b88b2287c2448a5707f215e426f8e48803b0014011804103d606340068a730b92172c2bd85e30f8e13ec53a81e70ee225bc02383cf03823a5c74d80d5211600ac70e801d11763f2c05d87310d36123c1ff85af0da100ae74d8a61126a144c43e888f1142201c04f802b07d622e41b68a57145e3964211874f0e8e0ba421b402b926a0ad401586b50119027e53086c10d22127c371842314ad023638d87b30cba295c2bc80691d4d011e0068a73000a01043e38a750ee2177c01185c90b96292413e81b91c5a418c023890d01763c4c46a85411b9101060068a730b92008c002857b07ba26ac0d980c714de2f8c0208935012202345248b9f0d82027c530858d099a20cc43d880510362e6408881cb028606544b781851ec9027e3c4857b0a2607dc24183ef010502361d88e2d04e901060068005004629cc0638be3036617240f884fd12de027c5248041011a28bc0e5836d103620747278d8310fa018479183eb01aa0ad4219409f9c5a20a404f40c78366172400286e50f8e29d440782090e6224341ec8b9280971da43c4804b1add029e716897a81071d4c2148db880831e2402083d109fa172c2bd85130bc6020c0c780a70d460c9c2058bd4814f0ba45cf83d106ee37cc11480cc81070ba41e887690106372c1ae404189fa172c28984590ea62e040e180c71ae636e2011c005001a01045398a7514b6172401189ab0f8e29bc0f5824f1269008e0208a750ed2003453985c914b600142e5857b0f8e29bc1278935014e0ec45248b9f0d82008c06b84d1097e295c5308de9143e356c6e084071721035e34f85c90dfa035c4734023808229d452d8005001a29cc3e380a7076229245cf86c10b9229bc12789350d3e0ad41ef8215004625bc0708a61097e114c22188a111ce2f6c72386fb14ae106432e850081c329cc2e5857b09e603842b3818f0312038c00c899904221db2070c7690106287c51781df14ad029e0068a730b9229bc1278935000a029c52480e120ae05cc0f8896e81c3003453981b30b92001410a802312de05cc4758dff028602341af82e91f89029e0068a7314de00144fd8e2d004620a47fd896e80830034002804114e626ac2e481b3101e1cc45c981430396206c103843c80ef165400e40418f4a00341ee8a5b0fae00345398771008225bc0c680050af607ac49a80c1003a20544508807008e0eb413e8f3101aa01dc01583df014e050c04682bf041e0ba41bb9072814f03040068a730b92071c0cb882100c201a4085889914ae13bc337876f14c101de0608ea9021e202c0868a6109a6279c03084ef14ad011e002800d14e61dc400e890d102a21f40f58935008225bc1f383e51e260ad4015835f06da1d6c2a5853d145e083c023814317261cc42088a4905d23bca023c1991c1601845d38a56803b172440e8e1d04d6381a006c00314ca003403b401b86da052c5cc887d10fe207473581c7032e02ec0348af909ea3b12006c01d000a00343e6801b12de023c19d89ab0366011c1fd8091042a3734517401b800a00343e68a6f003a023c0f5893512de02440c682ad13ce006c517874d033e0ddc524824705b60fb200dc0050af61f340f589350122173c2f1836d03ae43441d6827d00c201a479887830382295c0258401116d) (ReplayFast.packedGroup 6 0x80c15d89e68407076c1018a3a843f29244b781d109c21d644608e1d1cca1cc41fb820683573f943ba879b017620d20bac1b91fca1dd43cd81750729040631586da81f703e43b4818d08de04841308265020203ec81384a5143e1efc2868fb3035507460f48934837700bc0dd40e18bd603820dac5c903a102e605c81b4842b063c7674193890e064a002c5e90009083610f8308841308dc3a841d98e621d340ec42078eea38ac460881d117e21c42bb81b91b0a3bbc2dc80bb02861e12102c219066600d4154419f829e0aca070c0e114dd049e25e898881c31f544b781e914ea38ac4618e6b0aee16fc49a80e114763eb40bb822d13ce29241c0818b00c206640a1814d024e2992070c3f31c56230440e819f0efe0dd40c68a49037208144f382c7041e04846988b3f0abe02ec30690b501c22992102c4e107e638ac465880d0576019c353811301aa296c0f086bd0b6637bc47a822514c9012e0c6804b1d2d062e1e2820f058e3f4c5ae818b1e61080e2f48bbb12863a8c16c822e83fb143c0a6808f116210c40cc41fb9e3a3b7a0fbc303010a18620f8c3bd12c907ae4ab81e78ade05340f1d0851799077e2ba87fe83bb16f447c41db87a21a8a0eccc1714c905b60a181611efe05b453241d782c615f414c40638afa018a0e8c775037221e2034c3f900d1013e04b804f00a635ba0ddcf4d021106de2b9814d21923bba088ca0f022104562c889e9174211f2026c115009906d641d8af1160a12ec587410784f209dc3258b6e81732b8405c41018202305461c8107199506b63928a068337066c6668cbf04be305207dc0fd01f506ae2cf8f52835316847bc40fb81f630e2082c1ab034615aa080c1050201042e2e8831282133c540f0410582160414623402d805a0a02080cbf30212308a07ec10117e603f45fc410182020414616419b8336309412c8cde8337097412d8c1a8167015c05941938c6a3d6a0a2c4a51ad502e62628ae909a22bea05bc68f017202dc149406980d215e44488e6b028905462e490ac817f059409c8b3c805b00b4508408d89d611646f18e7e80e70234039400d945e02fc006812f14ea29ac86c814b032606cc0b88e8511a223dc53283ad1036207c41285cb0af6360c73589071e4622ec398902d03ea052c06a8173149224d441e8346802b0fd400a400d801a29aa095c6df09ca112a041cdb900321e34531401587e63362006c151017e04bc53a81f312c604bc00681f5122d00364b881b3033629940d389670366066c53281a907861f4c0d9800d01f204aa006c5c90b9615ec28985e3002a1cc445d89051046072c0a181ad1bd608fc393872505ea00340ff80828337066c4c841a9826a2642041c0830ad5069e2b1906283371cec7478d0e830312743638faf1206152c45189111e8502fe05f812f0fa229aa06bc78d01ad05d605d883682d70dbc1b189f2828b3cb470540bf828a04bc53581ed136e07b44d6814b03da17240b580bf0b92052c0f681f513ae247c0ba87d313a2093c4e3804909ea396420089bd07e61cc445d8905104623440e381b1017627f435d848c82eb07d448f814b0326270c03487d313a2137c0ba40bf8b92052c0f680bf02d729946bf857302d6275a05fc5c903da064c0fa903313ae26ec48f8363017e1f4c4e88181049e272c4e383f51e56353c0e783f3067d02fe48f89c3017e1f4c4e841978ee21dd4567418794ca05a47ce41818ec21dc426686c721e60604487853b1cd620fa05fc76102ee177c0a585791c16392c40988150fe2163c0da81b71c6a2074257854d1e8602fc0e341758bfa05d20c0c77109321e9c2c98e09121905d66338f4b184502fe322841d0e6a1ce405f86c282e315cc30e41558eca0bd477941518fa204ba0a4c57f030a0c4472d87650e520d5a0a2c149028a25ac0f289a8829305140018a4e828b04bc099c1ed135504be0018a50825725b44b889690492245a090c76b06fd04466ad8a1e821f084c159410d851e366a07dcc1501f6316207bcfa7056503a6107824c81cb069c7cc40e39cba2172070c78108a9035e76b83a6819b0ddc1f840af87962122053c63301ed027e316815481230c7c592408f8b8616ea046c57f07dd02261c0808880ef0f4464a405f86ee0a4202cc3811425012e1e18656808f172c2bd82b3055602bc5ef40239b86113a00dc78b1acd00562e5857b0bc6144c81683ff048a2f4c0e18189003500362e585e3057e2e4c006840916c22cd400a401b886e1dac1eb4015838a1174261400d8b9615ec2f18513172606b411f87650e52356c170400b830a06a2002c1c10f123a5c3238b9e8007002c02580050f9a0164046804701f2001400d800d00ee012c0468003000a017c0668015057a008c3a68e330b4a050c1fc8241011d008e0068077011a00142e5857b00060f74695802316162b044c38869151d017e0018ab115722a9c51c85c7018208340dc82bd1a15003603b804b011a03e400280030f9a0164006809f0037079c02f400d80b2023407c800500961f3404880770006006c3a68e331cb2050c23a800d1571027e55c8aa714720af476381e7137500360068ace80ef012c00287cd00ed023e5858b211326030426c83671e7e21f41f4407780b2011c06b808d01f2024403b804b000a0f9c02f887d103a027c0a18e3303ce023a04fc0f90122)))) (q (q (ReplayFast.packedGroup 6 0x26ca0b2c0d114ca06d47e6897481a30424068816503de25420b2ca650f8a263c0f38a70828b1f144e940d182121f1407b8a651a5a22fc6c18f6901a207bc49f810901a207bc5328d2d1182207445f88711c3a02bc16d8931126d04fe32f8aae827301c44d640d194ca03447e6891881a304243e2813914ca34b445f8d831ed23f344bc8a651a5a230440e88bf10e238741ba89710ade034209cc1090f8a299403881391f9a257209cc07103d504be0b981fc8213292408480f6823f3b7449c41099dba29d207bc071135503c603889a281a30b3406840eb9d621772068c5bf0376078a064c5bf063501c6002812e80d3213415940378bda136c32f86fe803f21146d2803b208900160f285eb021208044b780f700d21f142bb8e2b118639ac41f8005147a03dc4b78e2b02960424034801f079a15dc4618e6b107e001449f82a7006e1f240e090fb04ae3564558822500e100164b780f70296007c0848069054e00dc3e483cd03821f142f4818d173e1da474b834b07ea0bd411e846f05c641ec32a8f0903a2051411285130dee00142b584670a4a319a038c20301e100de00f8069079a1f14153896f021217a401b80c9031a3d4411680710546052c6ac8ac080e301c45328e2b118639ac0a5884301920a8c460881d159a174428987c911a206c450082250d220dec09086dc80e30a8c0b88acc806f01a43e4896f1c56230c735801f00d21f14084893d006e091c54f80711c56230440e818b1502406454840719c5616fc068814300e1034633d87c5079a047c53285d11c56230470e8a7f154639943988e5d0aae0a9c02b87bf0d82047c53285d109c2144c71588bf113e17a451880d1044a16d40f08a9708a23c62068ce2b118220742bb85bf036206fc0e686e101760abc34d85b914fd01c6460881d039606e453f40578aaa1d8c5e34037803e25bc03487c51c56230470e881d117e21c42df834b05b60fdc01b8aa102ea29f201bc069003e0a9c4b787c502123d440cf83f7069601c401b80570b4206fc09c8dd31e0e1b8401f82a880af0fdc3e28037037a36440684037854e0fdc1e6818d1ea21f140f083f508de41ec02b8d95038e00dc17f8017002234dc1458616806f18545338721055e157c075803701a503462d081bd027e3bd487282fe80e3007c084896f00d21f1449e84e1054e3d44360819f07ee0d2c71588c511d215dc2e880710286374c09d8d8b02ca39643078613007e0344017867105661bb434d8a7f0dfa078c15d8a2280e3007c084896f00d21f1449e84e1033e007c2e885e900d20a9c7a8834b041a0fdc1e6876912de04240e386dd044a06c40de81bf1b221b8403841c78c261b641b982fe80e3174429b840b003201c481a88d280e315dc7f88da500e20aaa0cfca65023f08bc518406992de03dc0cf8231079201a40e08783074a0bd41d3896f01ee063400f828f038e0dec090811e838f03dc4b78e2b0296090c4618e6b1086279a08fc11f14ca05a460b8731038d047e2e98d31023e185a123cbd914f101a60348a7283a305a43aa81c783a20092034c06914e902ae146868c80d3090c118896f1c56230c73588c11c3a207445f889f0aee04242df80f7029620fc87d81711f9635640e3873514ca02ec03486e50e62070452d8a3b1cb23a6c74b8a5714c2035405540698d361cc42f58a5b14de174472c84e114ae01a42484243821224d2120c24105462b3a120ce2b1182387440e85770b7e2a0c1178c1f03c63f947328a651526050c05d87310ba2012429b86b51ece2a2c1fc87eb153108c64b780f705462922117c1e714fd08b61518940844b144c23d420386e60bf20e8c21301ad06d60a985e4833f15dc71588c31cd620fc51d418b8aee29fc1cd8a8e82ab08447e9412782aa13540934155930a13244c1410983d204ba07bc01f145d032671588c31cd615dc41f82a3154d030e71588c1103a0a8c4688aca80e302ec46d834c80ab217407b404d819e067a00fc01f025d012e1768862803f015400f87cf14e5007e02a87c914ea012c02a81d112de083c1e282d5070238ac465880d118639ac4608e1d1abe39540f482370aee07043c886e50b7e000c3b880c3031601c4030801f147605dc3b0900f0332067449a8143066e01341998a5b0e621d1c08987950a22035c160869d0d4218fc42c404d878a070435a8e9b167e0324068804d0211007e107838114ca046c00f82b88187030c025c96f0aee2f344618e6b03a2012c0f48a3b13ce2f6449a40c3870207443c880b100be05543988a65202641d2052c5bf0eea38ac4608e1d0f36207445f88710aee078c0a181dd0e6236140dc85db0006080c19782db072a02940618db508da211c0da8853058a2ee20f8c1f1132506ee0dd8e6483a301543e481d112de29241ba90e083a325bc02a86e503a2080c524411389ae044a101c5770b7e06e43ba8c1f143238ac0f18d850e6222fc4608143017a0cbc4388e1d05b61e6c6c98394837705d4398814305b60cba02ac05514dd03867978fd280ab015407087c514e501560e880f901c20f343e28203070208940e0823d0f1203c402a818b051e0a3404482f11f6e06ec11e828f01e20bc47db820f066635dc3a78d81072108960e882030b7e13843ac88c1103a38740d58a4884070fd4101421f8e9e058c199420383a203841e6821f07ee) (q (ReplayFast.packedGroup 6 0x2922024c1b30b7e1dc47c7815103ba23ec482853f1b0639547f381d2802b00543e48108802b009c0248171002a16fc06d81651bd6050c72881d5103a0eec46087f71471036e00a81470212036c01385d10b7e0df41e581490286394440e88c10fee29ba06dc1470092036a084c04902a605c2024c1710152051c00a802700920424097857f02f504be05487c90482264a084c027002a0124084857f025e04e457287310fee397449d88c083131bcc552417180e2268c03889ad0312009c2bf8071009205c20c4c14702eb01c44db82a312b5051e5398109028e009c2bf81611bd605d452480271dba05ee09785750f922be20bac02702c215fc6f58071137a01c40b8c461025d05b64c983491571059658f8af703be2ada0a9cedd1645051e5398015004e1744084857f1d3e05843988deb027229220a2c5e707961da424186cf0016362432c8cff085904e60978e6515ca241472a87f6821317ac038801501f207e2075c97d1cd225da035c375065d005603587c9002a292407581ef12a503ae013857f009204bc2ba81ef128d005652480150186036c013804914ae16fc2ba85ed03c6286445f88c110e2207470e8931061e28ba061c071064a263c0618a9e802b03ac03883250272005417d8392802b01c419280270bd601240848a5706be0e042ba80150c8241441dd88c312f239ac5b2413994e60dd4013804902131dd452b81090eea119452b857520a2078c45f88c1028621c440e8e1d11c20cba075c071004e16fc4ea89d112b6247c3ba80490aee38ac15189c303ba23044db84db0e62207470e82cd040e06ac1ba899d069e26ea035c02700d615fc075895516462b3c27c8af90aea04be50c841503c503ae524806b00e23b740f7891e80d703ac372807100d6255459189d7159e264c16b82a306922a940978ab880d703ac52480710dca16fc76e89d512b6247c2bb82a305ae01ac4db812f86ea0292084c5750e620772075c02700e216fc075895516462c844eb8acf00922be42ba85ed09b6078c50c88bf1182050c3988d8310e2207470e8e5d1ed224c42bf8ab9061e0b344c98aa506ea081a075c0f701833b74524406fa1da38aa035c5f1117e01ac2b18e87154d01ae4de81fb1375009e02287cf008a2994013806b00de1e0c2b780f7036628bc0a98e131fb21cc43408a5a80df28bc0da8a4880d7009c532856f0b7e17c446080f70bd601c407c80c1008a1f146af806f00d503361c1820f058e199442b40c1949203dc76e8045017b1f1453a404594ca01143028a65008a24bc09c4045945e011453940af947a3f2453b4045808a1f2407b8a650ade16fc0578fc914e902be07b8a3b14ca15bc2df85f11182357c0578383017a0ba41e180cd169205b483a404594de03dc0d980bd015e01147528789078e009c532856f00e20304075817d1e42042408cc0d5207a296a084ca650ade05f479080d500e2009c2df81b309c22184461889101820e0c52b8a5b1f56116401b89e7011205b46bb403789c20aec01b40eb817a02bc0228ea51475011607b80af008a02f2060c4e10ade16fc2f888c1112a0302022c5eb0b7e29942b785f11182357c02281088183030434f89e901d50426532806b8ade034201bc06b0cbe00dc25b843a81d715bc2df85f111823874060869f08fe0eac7ec40bd945e29cc01380af14ca0e0c07b8a490ade16fc2f888c1103a06cc0e48e1d117e227c4388d830a1e176c7d081e30eea307c4918fe50e621cdc3998143028e180c05e832f05b60e54144884b109e1f8c467845702f6107c6a040df866635a415540af81ee29940138d2d0ade25bc4618e6b1182207445f8d83036605340b98f23214642d2013c0f714ca18140138a2e811f032c06281411331009e49a8027015e1f240f780f70f9e29942b785bf011e03460788a74811f0f0c532856f05d21cb41ba8df30442156c2f888c11abe033408c8b4920ea414c01d823302ce06246f34027804e24d2037c1f9008b0e0c17483c30e5a37cc1108fdd1c8a06142ad81191bce1f5414e80a11a920ca4005402783de02bc0688165046e042453280f71a5a230c73588c11abe207445f8d83036615bc28785db028a05f47858f2112de053460b90b5011e3f5c0cc8045004e028c312833d025e01bc3f987f51002221c06f80eb07f9059607b8a65021205140be896f13ce0da47eb41459a5a230440e8f0512f104265328d2d1182357c2b785bf03de0424066c37505d20332084c3c306ea17ac08487d51d8607644c9410986ea076a066c0cd0231034605780f701a20424532411f806200bc19941098ade03c64458a3a81a31e942f583c306ea07bc3ea8ec303b225ba057c0af0f9203440578a6501e224b43e78a4b05ae07bc0cb8d2d117e06cc2b7850f0b7e176c43c88c31cd623046af881d117e360c0d9897b029a05cc79190b5011e066406a80bb08d601844578ac081a302bc3e480d101ee07bc08f40d1815e1f3c07b80af14ca1f2476e899303ce29da057ca4902121f14532810901a205940a281b51a5a230445f8e1d103a21c40b880af153d05c669688bf1b063da40da8a78815f02bc16d89311545051608480d114ca15bc0388171136a42240a2417182ca034408487c514ca01c46bf89d50ade01c42df90891cca24744828e55115a17bc2f6851d097213244d883f90416) (ReplayFast.packedGroup 6 0x34e532875502d2009c58d8f9b153903460138a6a818b15fc06a80c48027004c0078e0e80d3014c03480d0813301c44ad8fe91fbd015e71c8721073e2cca01cd02d1b6240aa019c0c3002a009c031857f000216fc2f581ef00661cc406a80690072050c296908f074220f4146805300d612e437385f280a72f7c3b6403983de15fc06a80690a2614c4069828d007237ac11f8099030606bc02987d50bce015c2b54099803202640bf81ae81a703541d089610552371c80f848705b901a62e88e8d1f4a371c146801101a601a431980f681ab36944228a350a6200446e38e8c806715fc2898033051a0a3c06280d12126396c01e803902b2068442f80190812179c744856b1f1210ac21486dc81a315fc2e88e8d007214d40af8d2114ce01a201cc0d1081e00e407b40d181a601a431a80f6818b15fc6d290930a6a3a340af867f1a4100ce7d2857f2126396c6d2803d1eb20aa401982aa8187009c03185eb0afe144c3ea80b9830a179c3b48dcb0d9d02b605681788153084c1088091035a3e2c0ff8356814b0a04335809a8147033c14d8fa51de9026e384870f0cce185c06b878d051e3b9a03fc2f5169101ee3b3876300ae168406b407581221ca45a2406f9f4a14da031c00112de06cc0378a2e806f0abc159828d051e084430b8d5b02410006013801500020e0c005803700c501960ab81610afe3a7c199832f0b3e086407186651d8100de1e1801a8017000400a885f00ca0b1c4f383c70f12009c00582cd058e28ec0be8447056a0e0c3c4815700e216fc49a8a6f0fee138446188cb18da224440680d51f5601d4030807f0226295c52d857508b200da032c0270002217c00580150f120f1c003838302c215fc2898065019a2eac107808916861d3c0d18b5e80cb07bc03240758f1205840ab857f1ee206bc03a85691d823e240ae8219043e0bc47d440238cee1b6c305802280cb0e0c013800b1476279c1e38789088e24d453782bb1285000600080a300c71f24026ca3b1cd229d2021c57701a100062f58071000207e2019c487015900061fa800080471b6c6ef80628003028c0d9801500020eb41e380c28013192c7c44001802a17ac01187d50f121c1c16980a303ee083c000812300f242841544001814600542f580230faa1e24044820f05a6009c5ae82771fa608ac000867116862db43078217167e01340a180bb1e1e0a842bb8ae509aa261a000c043041e09dc02e805b045617ac3ea85e7046e03e4181838f085e15f433684251d121d8c3db828f009a12d41548129089602940a18065024e308c00080090fe631ec0198c5480cb0aac34d82a9017616fc80b88c1112a387406f811514b5008e1fb80150146217c3c48447004e036401183a1107a0e9403289e7047608e4030812d024600c404d829d202206a405c40659d1a1e24383844717ba036c03d806480471e2438384470a26008c2a985570ada2f3445f88c31b0639ac06285290122148c29382390d5a257c054806101dd02a613980a8818b15f42b685570aa61e2438384470a26031419982390286058c292895f0d5a05cc0cc8061015103163c48707088e144c18e8219018a174435680a900c225bc077c173033a1aac4f340c59dea16747d2828d01520184096809b202202e64b785eb017216fc4f38d230b3204fc51c40a98476257c79180d501dd008e3c48707088e179c28980230e9e423c04882390222257c06285d10056033c29882a9073e02a2062c577211e04443c48447047217ac07b80bb019604a4062812321223c3c74e80190b3a3e940219011053e02e43108c23032a32a46728885044504466f580f7019604a40628dc30246113a07bc2a905660a3c35f40238f12111c2df802301c60ccc0a180db047201844af80f38aee05cc736901681c70c74071853480471e243838e5903ae03cc1998023024601ec154828d1d31008e07b8129018a008a07bc2a90eda0a34295844c81e7075c72c87890e0e111c18e8ef51f4a0a3400c807b01b708ec4f340d98f121c1c33b86db0afa086c10f83130c5e18ac7d282b3051a04a40918dc30895030e6b2813512e502a620980cf090a0aca052c2a9055602ec09480cf022e18d4833848105423c3c2598577024d028e00a802707860dd400dce45051e0a34174801b01420cac196816302b61d3c6cd40a19c8a0a3411082190436356c079406b89120a7c245401594e603dc0358a49002a02a40d980d9036607bc0528a5a80d72924054806b01421f240c440a1949201ac0d980150186196c547806f130d01ae0d9801500d6028452480a9014603660f78a5b21961f244aa40a3836607bc05180a58cb6432c4a840a392922c1c5588fbb0fed028603581b3002a009c0f7800b149202a405090cb12710286054802714ba002e0b0857f001606141c185130bce1da41e586cf1b12012c6f3823301421544199874f028901ae00a80db149201ac3e480a3014a261a051c3491472196c558406b81b61f24524806b0146029632d896c81470054524896900d70dd43ba81b30b7e15dc6c281731c56078c50c8f21117e23040a18731014621c440e8e1d00d61e6c16d83951b6a212c1f180d9073a0fdc052410989e21084408811081b7292405480db06ea05b206dca49015206cc00a80db0cb6432c42f89930152029416b893881b702a45854015802a))) (q (q (ReplayFast.packedGroup 6 0x1f2c00f820f006a00342f182c700ba17e41f9803d807a1bac596878f0abe049451280a7029e415405b804b081a356a01ec20f058e0fd4199806720aa15846e882051aea2cfa01ac00d0002007c1fa83c30fa617e42fe806505d237cc0588e451f8a08a4113828d005300a459f8a250c6601ac01e8018805300d468f80190c7201aa006c001009e019400680470e62007c2f1857b041e07cc3e982c70056003c06380290286345c5244047803e0b1c3e9802b07ea083c0f985a516a201fc30980f500b100a6289820f07ea0cac4728deb027a2d7c02c400d800207b453285c100ca007c023814300520fd4000804f00ca007c1078a650f9607cc0238143001a01343988c03114e360c1928acf137a34a4553404d87ea00040278065003e083c3e581f3008e414c0c885fb0fa6178c196804d16a215847b584450c1e00f45af8b91064a2b2408889bc801b03ac0f8800c808f0004027806503e60fd400f820f0f961f4c53285c1058e0cac19981250e622cb403a8b3f00c202ec20880eb029a0e8c0b981771371003e2e5857b008e003c029404f80020174032802d8fa6007c10782c707ea020c016857b0b9600ac02c80410c9a19440278276805b007c10782c707ea021c2228081005a3cbc0928b3e810f083c6bb905301c1020e00f820f058e160404185cb0056011c27a8e591bd610041f9908f00d5011e2e585e3008e02b43b64083803e083c16383f50106111404582350c161bac2b0811a8107083c1fa82c70f9635dc8298fd30cd216042f18441011615840b3809f0e2e04dc2b5406b907a01ac1d04017802e00663c68db900320e9417b80d680cb037c000405d83e60002026c01f041e0fd4199832d023e3cbc03f8c7680531dd401490a91ddd00a63ba81b9041e0b1c1fa8b3f055602ec14184111fca1cc440d832d10e22d02006c2631a2e0b6c398832c800303dc024800d003e0fd400083c305d237cc72281f902ba089c14690d4800307e4014801f001a013402e83ad004e00040b080cd1476275c87a89c280bb2ad406c8b1c809b0034014801f0faa0344163800707ea144c2bf80650e9e1d1c04d844501d201f40d190288053003400f81f9018a00267528789078e0fd43e485130afe05840328089019a1d3c004400d80ba03e402e8029003e013402e87d503f2003416383f50786009c0108a2e806f043c01b4021810600840548244804315fc00e81850242020c10980210136089c0728f9080bb03dc02683cb054e1da43df801f058e0fd4089808700ba07040f28e97047a11bc4a780b3095612b4515818d07961da415387c90bce0fd40c385130b6a15ac2918525004a0a7414d80fa80bb021c1e5876911a607e46fc80ed05e6014453287551456017439d8f9b199e024c4a78db701f901462898050810f0f2c3b488d3004e01c428981f9003a01462bf80190906021c0af8f70809b0144006805100e20132048c0510fa901a64e78e25158d01460288a6a80bb18742b88af280a3007c16383f5002a009c03887c9078e044c0fc857f0a260a9c2f380510426084403480090122070c760807d030609fc02e80950ad501a62bf8513013a01a43348090813b179c0e18ec1174a02563b18e89051e0efa048c3a7051e179c7448f8901221954329810504fd02461d383a501ae35ac17b8ec103062d32004c5e716be19c42b4800880d30e9c14783a50bce185c74482f7174a3b02028c57f054e179c03485d10122025413c8051050102562bf85131f2a0c4c5af81a11cb502460498e5905023f4c5d98ba4810706140418755003a0244140808700fa0694760859f029102463358bb3219a026a041c245004a0694052407f803e083c16383f516a23964533885080cf0ccc09d832c8043084c1088082803f279c539801f0266007c49a802100fe1f2c0b9806714ea29240db809480ff007c0f9896e8043007c04883c30f9607cc1fa807f01b60284174801b1be60cb40108f92812b069c5324091803e0fd41fb87cb0fa607cc0f68091012a24dc55b86d303da0da41f98fed198102560f981ed012202ac04a82bb14dd025651d806703da07cc1b489db1826027404a8b5918ae03fc61b900508ca0462055c92b123639a449c409192e204bc4b24073878229da00fc01f009300145354029800a003200fca6b0122007c16789ab018629ca00fc091004e07e405587d5135600541e183f5004e006c03f80ab003a061453a8a730afe144c49a80c914b600a402486b500e640bc2e88731034a007c849819b0de219d2055c57f0a2602e2048c09101a9013602689aa8123024400a80ef0fbe00543e480aa81df03bc522409187ee0f1c3c4844703f20244062c04514d502462bf8513078e1f243c485e707ea031403281610e9e008c11d823904322d54048828f074a36e47448cfc818b1f241e3811307ea15fc0628069021608e2010c6eb004104be4b98e6912ad04a64ab806312e1049e03189ba822b0054536410b82161b6a089c3c70f12004a081c9d502062c8a088c9411586060456740f9802a003207bc01514d503be51b83bb135100ae10c800f0af6172c01540eb81d62562015c02b00a5038e2df872a80ab1e0c34085d3212614cc6a48193007a0152055c933057629a200bc1c5002e02aa06fc7cb01b717ac00640d99cd2273a06ac9ab009a29ca017c02f017d) (ReplayFast.packedGroup 5 0x844138864b1afa005c6b584f101ce04c2003c00103de1f54003800f13d60024069400f800207bc3ea83c701a6003c004c00107ea0b340f783c7054e111c004802f001a040411d4009878e0a9c22383f500020b340118209047608e4004812d023a048c0188da51dea0abc10e85350b3a0a3c30585530aaa12c436e87be801f000416683f513da00cc4cb4007800e0fd400082cd03de034c1e382a7001e02fc008800c801f0fd400081ef131a05ac87f400780020fd416681ef078e0a9c0698007001e02fc008c011019600ec15483051a4223343078a670f7e174402b400f804a369414e806e800f0f1c1fa8001059a07bc153812901a600240068025000e36942db85350ada17c44618e6b107e003c8048098801f0dbc4fa400d817e032c18b400980020b340f780cf0566369406985d1007e02fc29b400180021f44024800914d600043e28a75018226aa004c00903f203441fb801d0afe00042e983f5078600340c290cf0f06004c3e787c5001e00843cf874912c2007c0864021830a433c0908d31006e1e0c00985d30afe0074007901f17be1d247608d9b08b63e44113807d11a60a3c34c852d1afa1594095401fa076407c159400f803a174c0c290cf0f06004c02a8d490a5e39c43548d9a801b061486782e91c8a055c05a815d01b900260068009009207e2004c1e5001226aa006c7d10001002600087d100021f3c5378935001228ec00683c114e900360d98f0b1b0622fc3fb8a6a80131f1400040079dea0092002cab500d22c6a000c00d0012007c002800100421f2c3e983f30bf2001c1f980050fa6000400f8021041e0b1c007802b0081001e1fa820f000e0b1c01e400d87ea007c002800100420f0c17480b11c8a3f743e98df30bfa3f141468229044e017c0144001800a07b4006800500021f2c5668103156d00360048005005a0082004c1f3000b00d4000801f0042001408a83f502ae0f0c1748e451be6057450e4005800200140fc804b0002011c010801f00021f54004800c8043037c010804b80020452010c0350096000402687d514da007c16383f50786000402280211461013602583c3003e0fd400087691bf2044c46982f300a20032025c03501220004023ca6d0f9216fc0f28001003e28ec4d68073015e15d44a98af70b120c8c5884035800207e4002c00514d900360138a6c8003007c032820f058e000400680350fa600ac00783f30083031c3e9820f0b9615ec28985e3058e0fd40f985fd008e012c508804116be08a40c780971335012e72c840106420d4c749844b04da1122023c513066637ac5a18a11012e063c5af403580021f4c1fa80650002)) (q (ReplayFast.packedGroup 4 0xfd400883c304aa1e0c2e9830312de15dc0a5855d1e1e279c05d80370f3e004e69880390aae0482008c007001e25bc2bb80f0801f02f4002400b8ba61e0c1f98038800b00040f48005000207d43ea400783de0002002c00506a229cc00589aa800b037c3ea800501ee001c515800103de003a004c00d011e00da003ca6b054e000416683f5079607bc2a38769008a004400380091779004600081ef00222644511855d13a9004606189aa80131d5400988d3015204245a18085203600bc0a04007848a0a9c2a38007005e02fc0068211020e1a2414082290c564072003c245004a028c1088037053a01da002c007000a005454e4005800e00540024007800207bc0038009001e28aa004c00103de29ac398812921f629ca003ca6b000e1f540048a2e801f2a8c03189b680130fd400082cd054e0f1c0f7800f0012034a007c3db005e055405f4009878e0a9c00081ef07ea0094109807b0f7e028c10885130bce0b3400782af001240dc132805b039e3c2421481310ad612e42b685f5118639ac008883f024e2ada004c5bf00020b341e382110426003c15787bf0026179c1fa800904fe018403c901b1b7200641d28653027a15ac2b685f1118639ac008814b107e03cc4dd4011800207bc094400f853a280c1df8fa50742023439040098426) (ReplayFast.packedGroup 3 0x18a5100020014535400180021f3c539800700021f3c0388063135500163e98001800a1f44535800103d226ac0028009018202f2004c00907ea009c00583c3003628ba005c0050016001c3e2800d12de15dc07889aa801b275c0218992801707a40004009860601c40038009001605d44de400b801203040074009800a1e0c01380070a2601c41818001059a0fd4008895b029638ac4618e6b1ec226ec1e18255001226741b78afd01c605bc03689c30a5e15f4005879f001a25845bb828f0731002612a878300261e7c01b8009022e048c10a856511a5004e12a87830ba6004c6a44011804e00140038001059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24290 : (runProg 6 (evenMask 217) (s24290,get4 s24290 0) p24290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h60 h64 h78 h80 h87 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4409 u23 23) u60 60) u87 87) u124 124)
  have u81 := (R (R (R (R Z4410 u23 23) u60 60) u87 87) u124 124)
  have u33 := (R (R (R (R Z4411 u23 23) u60 60) u87 87) u124 124)
  have u97 := (R (R (R (R Z4412 u23 23) u60 60) u87 87) u124 124)
  have u14 := (R (R (R (R (R Z5112 u23 23) u60 60) u78 78) u87 87) u124 124)
  have u86 := (R (R (R (R (R Z5428 u22 22) u23 23) u60 60) u87 87) u124 124)
  have good : Claims4 f s24290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R Z5370 u60 60) u124 124),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1768,Z6793,Z1768,Z1768⟩,(R u49 Z2491 49)⟩,⟨⟨Z177,Z3618,Z177,Z177⟩,⟨Z1041,Z5606,Z1041,Z1041⟩,⟨Z1975,Z7429,Z1975,Z1975⟩,(R u49 Z2688 49)⟩,⟨⟨Z359,Z3876,Z359,Z359⟩,⟨(R Z1306 u81 81),Z5823,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2093,(R (R Z7785 u30 30) u94 94),Z2093,Z2093⟩,Z2867⟩,⟨⟨(R u107 Z545 107),(R (R Z5018 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1450,Z6216,Z1450,Z1450⟩,(R u107 Z2273 107),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z958 u17 17) u23 23),(R (R Z5412 u60 60) u124 124),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u107 Z1815 107),Z6844,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2528 49)⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨(R u86 Z1133 86),Z5648,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2022,Z7502,Z2022,Z2022⟩,Z2751⟩,⟨⟨(R u80 Z388 80),Z4783,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1343,(R (R Z5870 u60 60) u124 124),Z1343,Z1343⟩,Z2178,(R u49 Z2911 49)⟩,⟨⟨(R u80 Z592 80),(R (R Z5223 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1513 u94 94),Z6376,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2317 109),(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨Z994,(R (R Z5532 u23 23) u87 87),Z994,Z994⟩,⟨Z1873,Z6997,Z1873,Z1873⟩,(R u49 Z2576 49)⟩,⟨⟨(R u14 Z262 14),Z3759,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5729 u60 60) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2053,Z7644,Z2053,Z2053⟩,Z2787⟩,⟨⟨Z455,(R (R Z4856 u60 60) u124 124),Z455,Z455⟩,⟨Z1383,Z6020,Z1383,Z1383⟩,(R u43 Z2217 43),(R Z2970 u60 60)⟩,⟨⟨(R u109 Z660 109),Z5276,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,Z6476,Z1591,Z1591⟩,(R u45 Z2335 45),(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z141,Z3559,Z141,Z141⟩,⟨Z1016,(R (R (R (R Z5569 u23 23) u60 60) u87 87) u124 124),Z1016,Z1016⟩,⟨(R u109 Z1931 109),(R (R Z7248 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2650 u60 60)⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨(R Z1275 u17 17),Z5789,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2069,(R (R Z7737 u30 30) u94 94),Z2069,Z2069⟩,(R Z2838 u87 87)⟩,⟨⟨Z501,(R (R Z4949 u60 60) u124 124),Z501,Z501⟩,⟨Z1414,Z6124,Z1414,Z1414⟩,(R u107 Z2236 107),(R u43 Z3018 43)⟩,⟨⟨Z776,(R (R Z5330 u23 23) u87 87),Z776,Z776⟩,⟨(R (R Z1646 u16 16) u30 30),Z6640,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z906 u17 17) u22 22),Z5382,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨Z1774,Z6801,Z1774,Z1774⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z182,Z3637,Z182,Z182⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R Z5622 u60 60) u124 124),(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z1990,(R (R Z7444 u30 30) u94 94),Z1990,Z1990⟩,(R u113 Z2708 113)⟩,⟨⟨Z369,Z3880,Z369,Z369⟩,⟨Z1311,(R (R Z5835 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2099,(R (R Z7791 u30 30) u94 94),Z2099,Z2099⟩,(R u128 Z2871 128)⟩,⟨⟨(R u107 Z554 107),Z5038,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1462 u124 124),Z6296,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2299 45),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5515 u23 23) u87 87),Z971,Z971⟩,⟨(R u107 Z1828 107),Z6869,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u1 Z206 1),Z3708,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u86 Z1142 86) u94 94),Z5662,(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z2035,Z7525,Z2035,Z2035⟩,(R u86 Z2769 86)⟩,⟨⟨(R u80 Z394 80),(R (R Z4813 u23 23) u87 87),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1353,Z5960,Z1353,Z1353⟩,Z2197,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z608 80),(R (R Z5230 u23 23) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1517 u94 94),Z6412,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2322 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R (R (R (R Z5539 u23 23) u60 60) u87 87) u124 124),Z998,Z998⟩,⟨Z1884,(R (R Z7007 u30 30) u94 94),Z1884,Z1884⟩,(R u49 Z2591 49)⟩,⟨⟨(R u86 Z283 86),Z3763,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1239 86),(R (R Z5747 u60 60) u124 124),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2057,(R (R Z7652 u30 30) u94 94),Z2057,Z2057⟩,Z2801⟩,⟨⟨(R u14 Z470 14),(R (R Z4880 u60 60) u124 124),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1393,Z6036,Z1393,Z1393⟩,(R u43 Z2223 43),Z2989⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5291,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1604,Z6540,Z1604,Z1604⟩,(R u45 (R u14 Z2339 14) 45),(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z159,Z3574,Z159,Z159⟩,⟨Z1022,(R (R Z5577 u23 23) u87 87),Z1022,Z1022⟩,⟨Z1949,(R (R Z7263 u30 30) u94 94),Z1949,Z1949⟩,Z2664⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨Z1281,Z5797,Z1281,Z1281⟩,⟨Z2078,Z7756,Z2078,Z2078⟩,Z2843⟩,⟨⟨(R Z508 u78 78),(R (R Z4971 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1421,Z6144,Z1421,Z1421⟩,(R u107 Z2240 107),(R u107 Z3044 107)⟩,⟨⟨(R u80 Z811 80),(R (R Z5339 u23 23) u87 87),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6680,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u109 (R u107 Z2421 107) 109),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z921 86),Z5401,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R Z1779 u97 97),Z6816,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2511 113)⟩,⟨⟨Z186,Z3654,Z186,Z186⟩,⟨Z1088,Z5630,Z1088,Z1088⟩,⟨Z1994,(R (R Z7453 u30 30) u94 94),Z1994,Z1994⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z378 u16 16),Z3884,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,(R (R Z5850 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7830,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2878⟩,⟨⟨Z559,(R (R Z5054 u60 60) u124 124),Z559,Z559⟩,⟨(R Z1489 u30 30),Z6320,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2309 45),Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5519 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1841,(R (R Z6937 u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u86 Z1146 86) u94 94),(R (R Z5684 u60 60) u124 124),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z2044,Z7554,Z2044,Z2044⟩,Z2774⟩,⟨⟨Z402,(R (R Z4820 u23 23) u87 87),Z402,Z402⟩,⟨Z1357,Z5976,Z1357,Z1357⟩,Z2203,Z2946⟩,⟨⟨Z618,Z5238,Z618,Z618⟩,⟨Z1575,Z6428,Z1575,Z1575⟩,(R u109 Z2326 109),(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,(R (R (R (R Z5548 u23 23) u60 60) u87 87) u124 124),Z1002,Z1002⟩,⟨Z1890,Z7029,Z1890,Z1890⟩,(R u113 Z2605 113)⟩,⟨⟨(R u86 Z292 86),Z3773,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1243 86),(R (R Z5758 u60 60) u124 124),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2061,Z7673,Z2061,Z2061⟩,Z2818⟩,⟨⟨(R u14 Z477 14),(R (R Z4898 u60 60) u124 124),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1399,Z6072,Z1399,Z1399⟩,(R u107 Z2227 107),(R Z2993 u124 124)⟩,⟨⟨Z724,(R (R Z5307 u60 60) u124 124),Z724,Z724⟩,⟨Z1611,(R (R Z6580 u30 30) u94 94),Z1611,Z1611⟩,(R u109 Z2360 109),(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z165,Z3589,Z165,Z165⟩,⟨Z1031,(R (R Z5582 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1956,Z7401,Z1956,Z1956⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z349 u87 87),Z3847,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1287,Z5807,Z1287,Z1287⟩,⟨Z2082,(R (R Z7772 u30 30) u94 94),Z2082,Z2082⟩,Z2850⟩,⟨⟨(R u43 Z516 43),(R (R Z4977 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1430,Z6160,Z1430,Z1430⟩,(R u43 Z2244 43),(R u45 Z3108 45)⟩,⟨⟨(R u80 Z821 80),Z5357,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u128 Z1660 128),Z6721,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R (R Z2458 u16 16) u64 64),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3439,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u86 Z926 86),Z5407,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1784,Z6835,Z1784,Z1784⟩,Z2522⟩,⟨⟨Z190,Z3672,Z190,Z190⟩,⟨(R u86 Z1125 86),Z5637,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2017,Z7474,Z2017,Z2017⟩,Z2731⟩,⟨⟨Z382,(R (R Z4748 u60 60) u124 124),Z382,Z382⟩,⟨Z1335,(R (R Z5863 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2155,Z7838,Z2155,Z2155⟩,(R u128 Z2886 128)⟩,⟨⟨(R Z587 u16 16),Z5197,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1505,Z6356,Z1505,Z1505⟩,(R u109 Z2313 109),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R (R Z5528 u23 23) u87 87),Z990,Z990⟩,⟨Z1859,(R (R Z6973 u30 30) u94 94),Z1859,Z1859⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1219,(R (R Z5706 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2049,Z7616,Z2049,Z2049⟩,(R u86 Z2778 86)⟩,⟨⟨(R u65 Z437 65),(R (R Z4825 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R Z5996 u30 30) u94 94),Z1365,Z1365⟩,(R u43 Z2210 43),Z2964⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5247,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1582,(R (R Z6457 u30 30) u94 94),Z1582,Z1582⟩,(R u45 Z2330 45),(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z5562 u23 23) u87 87),Z1006,Z1006⟩,⟨(R u109 Z1918 109),(R (R Z7109 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2617 113)⟩,⟨⟨Z305,Z3797,Z305,Z305⟩,⟨(R Z1252 u87 87),(R (R Z5776 u60 60) u124 124),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2065,(R (R Z7733 u30 30) u94 94),Z2065,Z2065⟩,Z2830⟩,⟨⟨Z489,Z4926,Z489,Z489⟩,⟨Z1410,Z6088,Z1410,Z1410⟩,(R u107 Z2232 107),(R Z2998 u124 124)⟩,⟨⟨(R Z749 u16 16),Z5312,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1622 u87 87),Z6604,(R Z1622 u87 87),(R Z1622 u87 87)⟩,Z2382,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨Z173,Z3613,Z173,Z173⟩,⟨Z1037,(R (R Z5595 u60 60) u124 124),Z1037,Z1037⟩,⟨Z1965,Z7412,Z1965,Z1965⟩,(R Z2680 u124 124)⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨(R Z1301 u81 81),(R (R Z5815 u60 60) u124 124),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2088,(R (R Z7777 u30 30) u94 94),Z2088,Z2088⟩,Z2859⟩,⟨⟨(R u43 Z525 43),(R (R Z4999 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1442,(R (R Z6198 u30 30) u94 94),Z1442,Z1442⟩,(R u43 Z2251 43),(R u45 Z3119 45)⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z5362,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1731,(R (R Z6739 u30 30) u94 94),Z1731,Z1731⟩,(R u128 (R u80 Z2477 80) 128),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5372,Z883,Z883⟩,⟨Z1769,Z6794,Z1769,Z1769⟩,(R u49 Z2492 49)⟩,⟨⟨Z178,Z3619,Z178,Z178⟩,⟨Z1042,Z5607,Z1042,Z1042⟩,⟨Z1985,(R (R Z7435 u30 30) u94 94),Z1985,Z1985⟩,(R u49 Z2693 49)⟩,⟨⟨Z363,Z3877,Z363,Z363⟩,⟨Z1307,(R (R Z5825 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2094,(R (R Z7787 u30 30) u94 94),Z2094,Z2094⟩,(R u128 Z2868 128)⟩,⟨⟨(R u107 Z547 107),Z5029,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1451,Z6218,Z1451,Z1451⟩,(R u107 Z2275 107),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z5415 u60 60) u124 124),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z6850 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u1 Z195 1),Z3684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1134 86),(R (R Z5650 u60 60) u124 124),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2026,(R (R Z7503 u30 30) u94 94),Z2026,Z2026⟩,(R Z2756 u22 22)⟩,⟨⟨(R u80 Z390 80),(R (R Z4785 u23 23) u87 87),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1347,(R (R Z5872 u60 60) u124 124),Z1347,Z1347⟩,Z2193,Z2916⟩,⟨⟨(R u80 Z596 80),(R (R Z5224 u23 23) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1514 u94 94),Z6380,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2319 109),(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z995,(R (R Z5536 u23 23) u87 87),Z995,Z995⟩,⟨Z1875,Z6998,Z1875,Z1875⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z270 u22 22),Z3760,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5735 u60 60) u124 124),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2054,Z7646,Z2054,Z2054⟩,Z2789⟩,⟨⟨Z459,(R (R Z4865 u60 60) u124 124),Z459,Z459⟩,⟨Z1385,Z6024,Z1385,Z1385⟩,(R u43 Z2218 43),Z2978⟩,⟨⟨(R u109 Z663 109),(R (R Z5282 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,Z6484,Z1599,Z1599⟩,(R u45 (R u14 Z2336 14) 45),(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z146,Z3560,Z146,Z146⟩,⟨Z1017,(R (R Z5572 u23 23) u87 87),Z1017,Z1017⟩,⟨(R Z1939 u97 97),Z7255,(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2651⟩,⟨⟨Z330,Z3817,Z330,Z330⟩,⟨(R Z1276 u17 17),Z5791,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2075,(R (R Z7739 u30 30) u94 94),Z2075,Z2075⟩,(R Z2839 u87 87)⟩,⟨⟨Z505,(R (R Z4966 u23 23) u87 87),Z505,Z505⟩,⟨Z1416,Z6132,Z1416,Z1416⟩,(R u107 Z2237 107),(R u107 Z3037 107)⟩,⟨⟨(R u80 Z808 80),(R (R Z5333 u23 23) u87 87),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6660,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u109 (R u107 Z2409 107) 109),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3397,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z907 u17 17),(R (R Z5387 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1775,Z6802,Z1775,Z1775⟩,(R u113 Z2506 113)⟩,⟨⟨Z183,Z3639,Z183,Z183⟩,⟨(R (R Z1067 u17 17) u22 22),Z5624,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,⟨Z1991,Z7447,Z1991,Z1991⟩,(R u113 Z2712 113)⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1315,(R (R Z5836 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2100,(R (R Z7792 u30 30) u94 94),Z2100,Z2100⟩,(R u128 Z2874 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5044 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1464 u124 124),Z6304,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2300 45),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R (R Z5516 u23 23) u87 87),Z972,Z972⟩,⟨(R u107 Z1830 107),Z6879,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 Z1143 86) u94 94),Z5664,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2038,Z7526,Z2038,Z2038⟩,(R u86 Z2770 86)⟩,⟨⟨(R u80 Z396 80),(R (R Z4814 u23 23) u87 87),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1354 u94 94),Z5962,(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2199,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z609 80),(R (R (R (R Z5232 u23 23) u60 60) u87 87) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1518,(R (R Z6416 u30 30) u94 94),Z1518,Z1518⟩,(R u109 Z2323 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R (R Z5540 u23 23) u87 87),Z999,Z999⟩,⟨Z1885,Z7023,Z1885,Z1885⟩,(R u113 Z2602 113)⟩,⟨⟨(R u86 Z285 86),Z3764,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1240 86),Z5748,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2058,(R (R Z7654 u30 30) u94 94),Z2058,Z2058⟩,Z2804⟩,⟨⟨(R u14 Z471 14),(R (R Z4886 u60 60) u124 124),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1394,Z6048,Z1394,Z1394⟩,(R u43 Z2224 43),Z2990⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5295 u60 60) u124 124),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1605,Z6552,Z1605,Z1605⟩,(R u109 Z2356 109),(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z160,Z3581,Z160,Z160⟩,⟨Z1024,(R (R (R (R Z5578 u23 23) u60 60) u87 87) u124 124),Z1024,Z1024⟩,⟨Z1950,Z7398,Z1950,Z1950⟩,Z2667⟩,⟨⟨Z341,Z3830,Z341,Z341⟩,⟨Z1283,Z5798,Z1283,Z1283⟩,⟨Z2079,Z7759,Z2079,Z2079⟩,Z2844⟩,⟨⟨(R Z510 u78 78),(R (R Z4974 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1424,Z6148,Z1424,Z1424⟩,(R u107 Z2241 107),(R u107 Z3045 107)⟩,⟨⟨(R u80 Z812 80),Z5347,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6684,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2435,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z922 86),Z5402,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1780 u97 97),Z6819,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2512 113)⟩,⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R (R Z1094 u81 81) u87 87),Z5631,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1995,(R (R Z7457 u30 30) u94 94),Z1995,Z1995⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z379 u16 16),Z3885,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1322,(R (R Z5851 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z2881 128)⟩,⟨⟨Z565,(R (R Z5055 u60 60) u124 124),Z565,Z565⟩,⟨(R Z1490 u30 30),Z6332,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2310 45),Z3163⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5521 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1850,Z6940,Z1850,Z1850⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z232 65),Z3724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u86 Z1147 86) u94 94),(R (R Z5695 u60 60) u124 124),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z2046,Z7562,Z2046,Z2046⟩,(R u86 Z2775 86)⟩,⟨⟨(R u1 Z414 1),(R (R Z4821 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1359 u94 94),Z5980,(R Z1359 u94 94),(R Z1359 u94 94)⟩,Z2204,Z2952⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5240,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1576,Z6432,Z1576,Z1576⟩,(R u109 Z2327 109),(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R (R Z5550 u23 23) u87 87),Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z7034,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z295 u78 78),Z3774,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1244,Z5760,Z1244,Z1244⟩,⟨Z2062,(R (R Z7688 u30 30) u94 94),Z2062,Z2062⟩,Z2819⟩,⟨⟨(R u14 Z478 14),(R (R Z4901 u60 60) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1407,Z6076,Z1407,Z1407⟩,(R u107 Z2228 107),(R Z2994 u124 124)⟩,⟨⟨(R Z746 u16 16),Z5308,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1614,(R (R Z6584 u30 30) u94 94),Z1614,Z1614⟩,(R u109 Z2361 109),(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z166,Z3591,Z166,Z166⟩,⟨Z1033,(R (R (R (R Z5584 u23 23) u60 60) u87 87) u124 124),Z1033,Z1033⟩,⟨Z1959,(R (R Z7402 u30 30) u94 94),Z1959,Z1959⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z350 u87 87),Z3854,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1292,(R (R Z5808 u60 60) u124 124),Z1292,Z1292⟩,⟨Z2084,(R (R Z7773 u30 30) u94 94),Z2084,Z2084⟩,Z2852⟩,⟨⟨(R u43 Z519 43),(R (R Z4978 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1437 u60 60),Z6184,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u43 Z2246 43),(R u45 Z3113 45)⟩,⟨⟨(R u80 Z822 80),Z5358,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R Z6722 u30 30) u94 94),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R (R Z2459 u16 16) u64 64),Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3451,Z35,Z35⟩,⟨(R u86 Z927 86),(R (R Z5409 u60 60) u124 124),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u43 Z1789 43),(R (R Z6839 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2523 49)⟩,⟨⟨Z191,Z3675,Z191,Z191⟩,⟨(R u86 Z1127 86),Z5643,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2018,Z7475,Z2018,Z2018⟩,Z2734⟩,⟨⟨Z383,(R (R Z4770 u23 23) u87 87),Z383,Z383⟩,⟨Z1336,(R (R Z5866 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2175,Z7844,Z2175,Z2175⟩,Z2889⟩,⟨⟨(R Z588 u16 16),Z5198,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1506,Z6364,Z1506,Z1506⟩,(R u109 Z2314 109),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z991,(R (R (R (R Z5529 u23 23) u60 60) u87 87) u124 124),Z991,Z991⟩,⟨Z1862,(R (R Z6992 u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2557 113)⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨Z1220,Z5709,Z1220,Z1220⟩,⟨Z2050,Z7621,Z2050,Z2050⟩,(R u86 Z2779 86)⟩,⟨⟨(R u65 Z440 65),Z4833,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z6000,Z1366,Z1366⟩,(R u43 Z2212 43),Z2965⟩,⟨⟨(R u45 Z634 45),(R (R Z5255 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,(R (R Z6458 u30 30) u94 94),Z1584,Z1584⟩,(R u45 Z2331 45),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1007,(R (R (R (R Z5563 u23 23) u60 60) u87 87) u124 124),Z1007,Z1007⟩,⟨(R u109 Z1924 109),(R (R Z7143 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2626⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1254,(R (R Z5780 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2066,(R (R Z7734 u30 30) u94 94),Z2066,Z2066⟩,(R Z2835 u87 87)⟩,⟨⟨Z495,(R (R Z4934 u60 60) u124 124),Z495,Z495⟩,⟨Z1411,Z6092,Z1411,Z1411⟩,(R u107 Z2233 107),Z2999⟩,⟨⟨(R u80 Z752 80),(R (R Z5327 u23 23) u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1623 u87 87),Z6612,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u45 (R u43 Z2383 43) 45),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨Z174,Z3614,Z174,Z174⟩,⟨Z1038,Z5597,Z1038,Z1038⟩,⟨Z1967,Z7417,Z1967,Z1967⟩,Z2681⟩,⟨⟨Z354,Z3873,Z354,Z354⟩,⟨(R Z1302 u81 81),Z5818,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2089,(R (R Z7782 u30 30) u94 94),Z2089,Z2089⟩,(R Z2861 u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5009 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1444,Z6204,Z1444,Z1444⟩,(R u107 Z2269 107),(R u45 Z3121 45)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z5363,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1742,Z6779,Z1742,Z1742⟩,(R u128 (R u80 Z2480 80) 128),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z904 u17 17) u22 22),(R (R Z5379 u60 60) u124 124),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,⟨Z1771,Z6795,Z1771,Z1771⟩,(R u49 Z2495 49)⟩,⟨⟨Z179,Z3620,Z179,Z179⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),(R (R Z5614 u60 60) u124 124),(R (R (R Z1063 u17 17) u22 22) u23 23),(R (R (R Z1063 u17 17) u22 22) u23 23)⟩,⟨Z1986,Z7438,Z1986,Z1986⟩,(R u49 Z2694 49)⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,⟨Z1309,Z5828,Z1309,Z1309⟩,⟨Z2096,(R (R Z7788 u30 30) u94 94),Z2096,Z2096⟩,Z2869⟩,⟨⟨(R u107 Z548 107),Z5032,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1453,Z6220,Z1453,Z1453⟩,(R u107 Z2277 107),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u17 17),(R (R Z5416 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u107 Z1819 107),(R (R Z6851 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u1 Z200 1),Z3690,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1137 86),(R (R Z5651 u60 60) u124 124),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2032,Z7507,Z2032,Z2032⟩,(R Z2757 u22 22)⟩,⟨⟨Z392,Z4792,Z392,Z392⟩,⟨Z1348,(R (R Z5918 u30 30) u94 94),Z1348,Z1348⟩,Z2194,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z602 80),(R (R Z5225 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1515 u94 94),Z6384,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2320 109),Z3211⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,(R (R Z5537 u23 23) u87 87),Z996,Z996⟩,⟨Z1879,(R (R Z7001 u30 30) u94 94),Z1879,Z1879⟩,(R u49 Z2587 49)⟩,⟨⟨(R u86 Z276 86),Z3761,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5740 u60 60) u124 124),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2055,Z7647,Z2055,Z2055⟩,Z2792⟩,⟨⟨(R u14 Z460 14),Z4867,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1388,Z6032,Z1388,Z1388⟩,(R u43 Z2221 43),Z2979⟩,⟨⟨(R u109 Z664 109),Z5284,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R (R Z6500 u30 30) u94 94),Z1601,Z1601⟩,(R u45 Z2337 45),(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z149,Z3561,Z149,Z149⟩,⟨Z1018,(R (R (R (R Z5574 u23 23) u60 60) u87 87) u124 124),Z1018,Z1018⟩,⟨Z1943,(R (R Z7257 u30 30) u94 94),Z1943,Z1943⟩,(R Z2652 u60 60)⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨(R Z1278 u17 17),Z5792,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2076,Z7754,Z2076,Z2076⟩,Z2840⟩,⟨⟨(R Z506 u78 78),(R (R Z4967 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1418,(R (R Z6136 u30 30) u94 94),Z1418,Z1418⟩,(R u107 Z2238 107),(R u107 Z3041 107)⟩,⟨⟨(R u80 Z809 80),(R (R Z5335 u23 23) u87 87),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6664,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2419 107) 109),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z908 u17 17) u22 22),(R (R Z5394 u60 60) u124 124),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨Z1776,Z6807,Z1776,Z1776⟩,(R u113 Z2507 113)⟩,⟨⟨Z184,Z3641,Z184,Z184⟩,⟨(R u86 Z1076 86),Z5627,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1992,Z7448,Z1992,Z1992⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z374 u16 16),Z3882,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1316,Z5838,Z1316,Z1316⟩,⟨Z2101,(R (R Z7794 u30 30) u94 94),Z2101,Z2101⟩,(R u128 Z2875 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z5048 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1465 u124 124),Z6312,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 Z2301 45),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R Z5517 u23 23) u87 87),Z982,Z982⟩,⟨(R Z1833 u97 97),(R (R Z6892 u30 30) u94 94),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z225 65),Z3713,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1144 86),(R (R Z5669 u60 60) u124 124),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2041,Z7550,Z2041,Z2041⟩,Z2771⟩,⟨⟨(R u80 Z397 80),(R (R Z4815 u23 23) u87 87),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1355 u94 94),Z5964,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2201,(R u113 Z2937 113)⟩,⟨⟨(R u80 Z610 80),(R (R Z5233 u23 23) u87 87),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1572,Z6420,Z1572,Z1572⟩,(R u109 Z2324 109),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,(R (R Z5541 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1887,Z7024,Z1887,Z1887⟩,(R u113 Z2603 113)⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨(R u86 Z1241 86),(R (R Z5750 u60 60) u124 124),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2059,(R (R Z7655 u30 30) u94 94),Z2059,Z2059⟩,Z2815⟩,⟨⟨(R u14 Z472 14),(R (R Z4891 u60 60) u124 124),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1395,(R (R Z6068 u30 30) u94 94),Z1395,Z1395⟩,(R u43 Z2225 43),Z2991⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5300 u60 60) u124 124),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1608,(R (R Z6572 u30 30) u94 94),Z1608,Z1608⟩,(R u109 Z2357 109),(R u128 Z3304 128)⟩⟩,⟨⟨⟨Z161,Z3582,Z161,Z161⟩,⟨Z1025,(R (R Z5579 u23 23) u87 87),Z1025,Z1025⟩,⟨Z1953,Z7399,Z1953,Z1953⟩,Z2670⟩,⟨⟨(R Z347 u87 87),Z3840,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1284,Z5802,Z1284,Z1284⟩,⟨Z2080,Z7763,Z2080,Z2080⟩,Z2846⟩,⟨⟨(R Z511 u78 78),(R (R Z4975 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,Z6152,Z1425,Z1425⟩,Z2242,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z813 80),Z5350,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u128 Z1658 128),Z6692,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R Z2456 u64 64),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,(R (R Z5405 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1781 u97 97),(R (R Z6820 u30 30) u94 94),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2515 113)⟩,⟨⟨Z188,Z3670,Z188,Z188⟩,⟨(R u86 Z1122 86),Z5633,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1996,(R (R Z7459 u30 30) u94 94),Z1996,Z1996⟩,(R u113 Z2720 113)⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨Z1323,(R (R Z5854 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7834,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z2883 128)⟩,⟨⟨Z579,(R (R Z5194 u23 23) u87 87),Z579,Z579⟩,⟨(R Z1491 u30 30),Z6340,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2311 45),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5522 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1853,Z6957,Z1853,Z1853⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,(R (R Z5699 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2047,Z7584,Z2047,Z2047⟩,(R u86 Z2776 86)⟩,⟨⟨(R u1 Z423 1),(R (R (R (R Z4823 u23 23) u60 60) u87 87) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1360,Z5984,Z1360,Z1360⟩,Z2205,Z2953⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5243,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1578,Z6444,Z1578,Z1578⟩,(R u109 Z2328 109),(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R (R Z5551 u23 23) u87 87),Z1004,Z1004⟩,⟨(R u45 Z1904 45),Z7076,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2614 113)⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1245,(R (R Z5765 u60 60) u124 124),Z1245,Z1245⟩,⟨Z2063,(R (R Z7697 u30 30) u94 94),Z2063,Z2063⟩,Z2821⟩,⟨⟨Z483,(R (R Z4902 u60 60) u124 124),Z483,Z483⟩,⟨Z1408,Z6080,Z1408,Z1408⟩,(R u107 Z2229 107),(R Z2995 u124 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z5310 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1617,(R (R Z6588 u30 30) u94 94),Z1617,Z1617⟩,(R u109 Z2363 109),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨Z167,Z3595,Z167,Z167⟩,⟨Z1034,(R (R (R (R Z5585 u23 23) u60 60) u87 87) u124 124),Z1034,Z1034⟩,⟨Z1962,Z7405,Z1962,Z1962⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z351 u87 87),Z3861,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1293,(R (R Z5811 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2086,(R (R Z7774 u30 30) u94 94),Z2086,Z2086⟩,Z2853⟩,⟨⟨(R u43 Z521 43),(R (R Z4988 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1440,Z6186,Z1440,Z1440⟩,(R u43 Z2247 43),(R u45 Z3115 45)⟩,⟨⟨(R u80 Z823 80),(R (R Z5360 u60 60) u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6725,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,(R (R Z2460 u16 16) u64 64),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u81 81),Z5410,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u43 Z1793 43),Z6842,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2526 49)⟩,⟨⟨Z192,Z3677,Z192,Z192⟩,⟨(R u86 Z1128 86),(R (R Z5644 u60 60) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2020,Z7477,Z2020,Z2020⟩,Z2742⟩,⟨⟨(R u80 Z384 80),Z4771,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1341,(R (R Z5867 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2176,Z7849,Z2176,Z2176⟩,(R u49 Z2898 49)⟩,⟨⟨(R Z590 u16 16),(R (R Z5205 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R (R Z6368 u30 30) u94 94),Z1507,Z1507⟩,(R u109 Z2315 109),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R (R Z5530 u23 23) u87 87),Z992,Z992⟩,⟨Z1863,Z6995,Z1863,Z1863⟩,(R u113 Z2558 113)⟩,⟨⟨(R u14 Z249 14),Z3756,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1221,(R (R Z5714 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2051,Z7630,Z2051,Z2051⟩,(R u86 Z2780 86)⟩,⟨⟨(R u65 Z446 65),(R (R Z4835 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1367,Z6012,Z1367,Z1367⟩,(R u43 Z2213 43),Z2966⟩,⟨⟨(R u109 Z657 109),(R (R Z5265 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,(R (R Z6460 u30 30) u94 94),Z1585,Z1585⟩,(R u45 Z2332 45),Z3255⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,(R (R Z5565 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R (R Z7193 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2628⟩,⟨⟨Z318,Z3810,Z318,Z318⟩,⟨Z1255,(R (R Z5783 u60 60) u124 124),Z1255,Z1255⟩,⟨Z2067,(R (R Z7735 u30 30) u94 94),Z2067,Z2067⟩,(R Z2836 u87 87)⟩,⟨⟨Z499,Z4935,Z499,Z499⟩,⟨Z1412,Z6096,Z1412,Z1412⟩,(R u107 Z2234 107),(R u43 Z3011 43)⟩,⟨⟨(R u80 Z758 80),(R (R Z5328 u23 23) u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1625,Z6620,Z1625,Z1625⟩,(R u45 (R u43 Z2393 43) 45),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨Z175,Z3615,Z175,Z175⟩,⟨Z1039,Z5604,Z1039,Z1039⟩,⟨Z1968,Z7419,Z1968,Z1968⟩,(R u49 Z2682 49)⟩,⟨⟨Z356,Z3874,Z356,Z356⟩,⟨(R Z1304 u81 81),Z5819,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2090,(R (R Z7783 u30 30) u94 94),Z2090,Z2090⟩,(R Z2864 u64 64)⟩,⟨⟨(R u43 Z531 43),Z5011,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1445,Z6210,Z1445,Z1445⟩,(R u107 Z2270 107),(R u109 Z3134 109)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5366,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1754 u33 33),Z6782,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u128 (R u80 Z2481 80) 128),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z905 u17 17) u22 22),Z5381,(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,⟨Z1772,Z6796,Z1772,Z1772⟩,(R u49 Z2496 49)⟩,⟨⟨Z181,Z3633,Z181,Z181⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),Z5620,(R (R (R Z1064 u17 17) u22 22) u23 23),(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,⟨Z1988,Z7440,Z1988,Z1988⟩,(R u49 Z2700 49)⟩,⟨⟨Z366,Z3879,Z366,Z366⟩,⟨Z1310,(R (R Z5832 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2097,(R (R Z7789 u30 30) u94 94),Z2097,Z2097⟩,Z2870⟩,⟨⟨(R u107 Z551 107),(R (R Z5033 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1461 u124 124),Z6226,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R Z2294 u124 124),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R (R Z5510 u23 23) u87 87),Z970,Z970⟩,⟨(R u107 Z1827 107),Z6867,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u1 Z201 1),Z3707,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1140 86),(R (R Z5660 u60 60) u124 124),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2034,(R (R Z7522 u30 30) u94 94),Z2034,Z2034⟩,(R Z2759 u22 22)⟩,⟨⟨(R u80 Z393 80),(R (R Z4796 u60 60) u124 124),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1349,Z5956,Z1349,Z1349⟩,Z2195,(R u113 Z2924 113)⟩,⟨⟨(R u80 Z603 80),(R (R Z5229 u23 23) u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1516 u94 94),Z6388,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2321 109),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z997,(R (R Z5538 u23 23) u87 87),Z997,Z997⟩,⟨Z1882,(R (R Z7003 u30 30) u94 94),Z1882,Z1882⟩,(R u49 Z2588 49)⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨(R u86 Z1238 86),(R (R Z5744 u60 60) u124 124),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2056,Z7648,Z2056,Z2056⟩,Z2795⟩,⟨⟨(R u14 Z466 14),(R (R Z4873 u60 60) u124 124),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1391,Z6034,Z1391,Z1391⟩,(R u43 Z2222 43),Z2982⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5289 u60 60) u124 124),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1602,(R (R Z6536 u30 30) u94 94),Z1602,Z1602⟩,(R u45 (R u14 Z2338 14) 45),(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z158,Z3572,Z158,Z158⟩,⟨Z1020,(R (R Z5576 u23 23) u87 87),Z1020,Z1020⟩,⟨Z1946,(R (R Z7259 u30 30) u94 94),Z1946,Z1946⟩,Z2661⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,⟨(R Z1279 u17 17),(R (R Z5793 u60 60) u124 124),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2077,Z7755,Z2077,Z2077⟩,Z2841⟩,⟨⟨(R Z507 u78 78),(R (R Z4968 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,Z6140,Z1419,Z1419⟩,(R u107 Z2239 107),(R u107 Z3042 107)⟩,⟨⟨(R u80 Z810 80),(R (R (R (R Z5337 u23 23) u60 60) u87 87) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6676,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2420 107) 109),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z920 86),(R (R Z5400 u60 60) u124 124),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1777,Z6814,Z1777,Z1777⟩,(R u113 Z2508 113)⟩,⟨⟨Z185,Z3653,Z185,Z185⟩,⟨(R u86 Z1077 86),(R (R Z5629 u60 60) u124 124),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1993,Z7449,Z1993,Z1993⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z377 u16 16),Z3883,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1317,Z5843,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7819,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5051 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R (R Z6316 u30 30) u94 94),Z1466,Z1466⟩,(R u45 Z2308 45),Z3153⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R (R (R Z5518 u23 23) u60 60) u87 87) u124 124),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1837,Z6936,Z1837,Z1837⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 Z1145 86) u94 94),(R (R Z5677 u60 60) u124 124),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z2043,Z7552,Z2043,Z2043⟩,Z2772⟩,⟨⟨(R u80 Z399 80),(R (R Z4817 u23 23) u87 87),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1356 u94 94),Z5972,(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2202,Z2942⟩,⟨⟨Z615,(R (R Z5234 u23 23) u87 87),Z615,Z615⟩,⟨Z1573,Z6424,Z1573,Z1573⟩,(R u109 Z2325 109),Z3237⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,(R (R Z5546 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1888,Z7025,Z1888,Z1888⟩,(R u113 Z2604 113)⟩,⟨⟨(R u86 Z289 86),Z3769,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1242 86),(R (R Z5751 u60 60) u124 124),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2060,(R (R Z7658 u30 30) u94 94),Z2060,Z2060⟩,Z2816⟩,⟨⟨Z475,(R (R Z4895 u60 60) u124 124),Z475,Z475⟩,⟨Z1397,Z6070,Z1397,Z1397⟩,(R u107 Z2226 107),Z2992⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5304 u60 60) u124 124),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1610,(R (R Z6576 u30 30) u94 94),Z1610,Z1610⟩,(R u109 Z2358 109),(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z164,Z3585,Z164,Z164⟩,⟨Z1028,(R (R (R (R Z5581 u23 23) u60 60) u87 87) u124 124),Z1028,Z1028⟩,⟨Z1955,Z7400,Z1955,Z1955⟩,Z2673⟩,⟨⟨Z348,Z3842,Z348,Z348⟩,⟨Z1286,(R (R Z5804 u60 60) u124 124),Z1286,Z1286⟩,⟨Z2081,(R (R Z7770 u30 30) u94 94),Z2081,Z2081⟩,Z2847⟩,⟨⟨Z512,(R (R (R (R Z4976 u23 23) u60 60) u87 87) u124 124),Z512,Z512⟩,⟨Z1427,Z6156,Z1427,Z1427⟩,(R u43 Z2243 43),Z3105⟩,⟨⟨(R u80 Z820 80),Z5356,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u80 Z1659 80),Z6696,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R Z2457 u16 16),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5406,Z924,Z924⟩,⟨(R Z1782 u97 97),Z6824,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z189,Z3671,Z189,Z189⟩,⟨(R u86 Z1124 86),(R (R Z5635 u60 60) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2006,Z7468,Z2006,Z2006⟩,(R u113 Z2726 113)⟩,⟨⟨(R u80 Z381 80),(R (R Z4737 u23 23) u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1327,(R (R Z5857 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7835,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z586 u16 16),Z5195,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1503,Z6352,Z1503,Z1503⟩,(R u45 Z2312 45),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R (R Z5527 u23 23) u87 87),Z989,Z989⟩,⟨Z1856,Z6972,Z1856,Z1856⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,(R (R Z5705 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2048,(R (R Z7603 u30 30) u94 94),Z2048,Z2048⟩,Z2777⟩,⟨⟨(R u65 Z434 65),(R (R Z4824 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,Z5992,Z1361,Z1361⟩,Z2206,Z2963⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5244 u60 60) u124 124),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1579,Z6456,Z1579,Z1579⟩,Z2329,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R (R (R Z5556 u23 23) u60 60) u87 87) u124 124),Z1005,Z1005⟩,⟨(R Z1913 u33 33),Z7108,(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2616 113)⟩,⟨⟨Z302,Z3794,Z302,Z302⟩,⟨Z1247,Z5767,Z1247,Z1247⟩,⟨Z2064,(R (R Z7703 u30 30) u94 94),Z2064,Z2064⟩,Z2827⟩,⟨⟨Z488,(R (R Z4923 u23 23) u87 87),Z488,Z488⟩,⟨Z1409,Z6084,Z1409,Z1409⟩,(R u107 Z2230 107),(R Z2996 u124 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z5311 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z6592 u30 30) u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R Z2381 u78 78),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨Z172,Z3596,Z172,Z172⟩,⟨Z1036,(R (R Z5586 u23 23) u87 87),Z1036,Z1036⟩,⟨Z1964,Z7406,Z1964,Z1964⟩,(R Z2679 u124 124)⟩,⟨⟨(R Z352 u87 87),Z3866,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1299,(R (R Z5814 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2087,(R (R Z7776 u30 30) u94 94),Z2087,Z2087⟩,Z2856⟩,⟨⟨(R u43 Z522 43),Z4991,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1441,Z6196,Z1441,Z1441⟩,(R u43 Z2249 43),(R u45 Z3117 45)⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z5361,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6729,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u80 Z2476 80),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z957 u17 17) u23 23),Z5411,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u43 Z1804 43),Z6843,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u49 Z2527 49)⟩,⟨⟨Z193,Z3680,Z193,Z193⟩,⟨(R u86 Z1131 86),(R (R Z5647 u60 60) u124 124),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2021,Z7490,Z2021,Z2021⟩,Z2748⟩,⟨⟨(R u80 Z387 80),(R (R Z4781 u60 60) u124 124),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1342,(R (R Z5869 u60 60) u124 124),Z1342,Z1342⟩,Z2177,(R u49 Z2902 49)⟩,⟨⟨(R Z591 u16 16),Z5207,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,Z6372,Z1509,Z1509⟩,(R u109 Z2316 109),(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R (R Z5531 u23 23) u87 87),Z993,Z993⟩,⟨Z1867,Z6996,Z1867,Z1867⟩,Z2575⟩,⟨⟨(R u14 Z258 14),Z3758,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5722 u60 60) u124 124),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2052,(R (R Z7643 u30 30) u94 94),Z2052,Z2052⟩,Z2781⟩,⟨⟨(R u65 Z449 65),(R (R Z4846 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z6016,Z1371,Z1371⟩,(R u43 Z2214 43),(R Z2968 u60 60)⟩,⟨⟨(R u109 Z659 109),(R (R Z5274 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,Z6464,Z1588,Z1588⟩,(R u45 (R u14 Z2333 14) 45),Z3263⟩⟩,⟨⟨⟨Z139,Z3557,Z139,Z139⟩,⟨Z1009,(R (R Z5568 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u109 Z1930 109),(R (R Z7239 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2647⟩,⟨⟨(R Z323 u23 23),Z3811,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1267,(R (R Z5786 u60 60) u124 124),Z1267,Z1267⟩,⟨Z2068,(R (R Z7736 u30 30) u94 94),Z2068,Z2068⟩,(R Z2837 u87 87)⟩,⟨⟨Z500,(R (R Z4938 u23 23) u87 87),Z500,Z500⟩,⟨Z1413,Z6116,Z1413,Z1413⟩,(R u107 Z2235 107),(R u43 Z3016 43)⟩,⟨⟨Z764,(R (R Z5329 u23 23) u87 87),Z764,Z764⟩,⟨Z1630,Z6624,Z1630,Z1630⟩,(R u45 (R u43 Z2394 43) 45),Z3317⟩⟩,⟨⟨⟨Z176,Z3616,Z176,Z176⟩,⟨Z1040,(R (R Z5605 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1969,Z7424,Z1969,Z1969⟩,(R u49 Z2687 49)⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨(R Z1305 u81 81),(R (R Z5820 u60 60) u124 124),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2091,(R (R Z7784 u30 30) u94 94),Z2091,Z2091⟩,(R Z2865 u64 64)⟩,⟨⟨(R u107 Z542 107),Z5015,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1447,Z6214,Z1447,Z1447⟩,(R u107 Z2272 107),(R u109 Z3137 109)⟩,⟨⟨(R u80 Z828 80),Z5368,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R Z1755 u33 33),Z6789,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2490 49),Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24290 ok24290)
