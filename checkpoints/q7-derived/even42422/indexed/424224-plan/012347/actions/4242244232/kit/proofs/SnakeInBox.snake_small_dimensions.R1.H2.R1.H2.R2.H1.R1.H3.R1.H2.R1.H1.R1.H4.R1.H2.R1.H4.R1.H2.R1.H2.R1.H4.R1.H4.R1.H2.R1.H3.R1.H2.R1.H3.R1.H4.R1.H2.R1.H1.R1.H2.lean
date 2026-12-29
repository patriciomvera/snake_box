import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s28016 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213321) (lf 3589) (lf 3589)) (node (lf 20003) (lf 6415395885439000) (lf 20003) (lf 20003)) (node (lf 5660817894048293914) (lf 8458842824288314) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 30257291424) (lf 21512091662) (lf 30257291424) (lf 30257291424))) (node (node (lf 27022135943) (lf 16518884679696) (lf 27022135943) (lf 27022135943)) (node (lf 31317118629) (lf 14039999604766) (lf 31317118629) (lf 31317118629)) (node (lf 7473132551373956) (lf 28358768660) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 32407669449) (lf 14315704852516) (lf 32407669449) (lf 32407669449))) (node (node (lf 6581132809) (lf 26221280314) (lf 6581132809) (lf 6581132809)) (node (lf 6319525391) (lf 8458840408369192) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485730830) (lf 15352410447934) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63283889) (lf 13078728570916) (lf 63283889) (lf 63283889))) (node (node (lf 48053911) (lf 7048850952969232) (lf 48053911) (lf 48053911)) (node (lf 91699) (lf 7895341500241966) (lf 91699) (lf 91699)) (node (lf 60999) (lf 6202638773266444) (lf 60999) (lf 60999)) (node (lf 220433) (lf 23906512946) (lf 220433) (lf 220433)))) (node (node (node (lf 68101) (lf 217431) (lf 68101) (lf 68101)) (node (lf 15691170269828) (lf 15413589075992) (lf 15691170269828) (lf 15691170269828)) (node (lf 42428822580) (lf 8458432923343948) (lf 42428822580) (lf 42428822580)) (node (lf 124651) (lf 7330600541250574) (lf 124651) (lf 124651))) (node (node (lf 44898955) (lf 26213902366) (lf 44898955) (lf 44898955)) (node (lf 14376785419) (lf 8459663699918878) (lf 14376785419) (lf 14376785419)) (node (lf 14112033289) (lf 15347303339044) (lf 14112033289) (lf 14112033289)) (node (lf 62772907) (lf 16378094476330) (lf 62772907) (lf 62772907))) (node (node (lf 21647138441) (lf 16521179750484) (lf 21647138441) (lf 21647138441)) (node (lf 23802498703) (lf 16515789252652) (lf 23802498703) (lf 23802498703)) (node (lf 13040393801) (lf 14315161690120) (lf 13040393801) (lf 13040393801)) (node (lf 125653) (lf 12116923801638) (lf 125653) (lf 125653))) (node (node (lf 14864921995400) (lf 7471613176998928) (lf 14864921995400) (lf 14864921995400)) (node (lf 15718443571) (lf 24460684340) (lf 15718443571) (lf 15718443571)) (node (lf 102039) (lf 6696319497816076) (lf 102039) (lf 102039)) (node (lf 198949) (lf 32779565112) (lf 198949) (lf 198949)))) (node (node (node (lf 43326085) (lf 197999) (lf 43326085) (lf 43326085)) (node (lf 31052357287) (lf 7473263518194712) (lf 31052357287) (lf 31052357287)) (node (lf 50165423) (lf 14522662278152) (lf 50165423) (lf 50165423)) (node (lf 117413) (lf 21513662484) (lf 117413) (lf 117413))) (node (node (lf 45425293) (lf 13424770706476) (lf 45425293) (lf 45425293)) (node (lf 16105367754378) (lf 7471066642406440) (lf 16105367754378) (lf 16105367754378)) (node (lf 8177095005538440) (lf 28363487270) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17075330639) (lf 5992772710976548) (lf 17075330639) (lf 17075330639))) (node (node (lf 7330465535302796) (lf 10464720859152) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 8386960926004390) (lf 13767013863468) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 28105874121) (lf 6696731277808648) (lf 28105874121) (lf 28105874121)) (node (lf 33355323) (lf 12117459623978) (lf 33355323) (lf 33355323))) (node (node (lf 21515282572) (lf 7895337473710096) (lf 21515282572) (lf 21515282572)) (node (lf 15717386773) (lf 16520352668724) (lf 15717386773) (lf 15717386773)) (node (lf 47691) (lf 7330050516997132) (lf 47691) (lf 47691)) (lf 207147))) (node (node (node (lf 43855495) (lf 215423) (lf 43855495) (lf 43855495)) (node (lf 7661178377) (lf 11566111543326) (lf 7661178377) (lf 7661178377)) (node (lf 90272) (lf 15344344770574) (lf 90272) (lf 90272)) (node (lf 60657319) (lf 12251945788436) (lf 60657319) (lf 60657319))) (node (node (lf 21378702983) (lf 28505319476) (lf 21378702983) (lf 21378702983)) (node (lf 23801973389) (lf 12529526402088) (lf 23801973389) (lf 23801973389)) (node (lf 28105348805) (lf 29976719408) (lf 28105348805) (lf 28105348805)) (node (lf 16524812852398) (lf 12116655366180) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 40184453) (lf 7189176125509648) (lf 40184453) (lf 40184453)) (node (lf 10703752285147152) (lf 14591904999470) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 108227) (lf 13074970474504) (lf 108227) (lf 108227)) (node (lf 199555) (lf 16378081343530) (lf 199555) (lf 199555))) (node (node (lf 7824008820896918) (lf 7258858749180952) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 16930540702870) (lf 14043233949750) (lf 16930540702870) (lf 16930540702870)) (node (lf 17209720673434) (lf 16374054809612) (lf 17209720673434) (lf 17209720673434)) (lf 212283)))) (node (node (node (node (lf 4650039322884967428) (lf 209227) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7125357093) (lf 7893139524179992) (lf 7125357093) (lf 7125357093)) (node (lf 25684694683) (lf 16517672001594) (lf 25684694683) (lf 25684694683)) (node (lf 51747) (lf 11289068849166) (lf 51747) (lf 51747))) (node (node (lf 5921439234722948) (lf 26212329496) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 23800924809) (lf 16513910204446) (lf 23800924809) (lf 23800924809)) (node (lf 101959) (lf 28364587050) (lf 101959) (lf 101959)) (node (lf 63296201) (lf 12116950016038) (lf 63296201) (lf 63296201))) (node (node (lf 10876099081) (lf 15420057501768) (lf 10876099081) (lf 10876099081)) (node (lf 14910510607) (lf 16515256082472) (lf 14910510607) (lf 14910510607)) (node (lf 32132404879) (lf 5990982246471688) (lf 32132404879) (lf 32132404879)) (node (lf 30729779) (lf 16377276037156) (lf 30729779) (lf 30729779))) (node (node (lf 7656974857) (lf 8456225847008272) (lf 7656974857) (lf 7656974857)) (node (lf 5516420680164066322) (lf 7895478939196462) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 111315) (lf 8384069859026956) (lf 111315) (lf 111315)) (node (lf 211225) (lf 13080607619122) (lf 211225) (lf 211225)))) (node (node (node (lf 18092549) (lf 207763) (lf 18092549) (lf 18092549)) (node (lf 7394316839) (lf 12527378918424) (lf 7394316839) (lf 7394316839)) (node (lf 8471211567) (lf 8459669873934412) (lf 8471211567) (lf 8471211567)) (node (lf 117349) (lf 16374323245070) (lf 117349) (lf 117349))) (node (node (lf 53288587) (lf 14044987168798) (lf 53288587) (lf 53288587)) (node (lf 5372024290913567754) (lf 6415398032922664) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5912387943877872648) (lf 29973573668) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 63297197) (lf 23932727346) (lf 63297197) (lf 63297197))) (node (node (lf 28097979023) (lf 32263437424) (lf 28097979023) (lf 28097979023)) (node (lf 32124526223) (lf 7893829403307052) (lf 32124526223) (lf 32124526223)) (node (lf 13040393745) (lf 11288262494216) (lf 13040393745) (lf 13040393745)) (node (lf 126647) (lf 12254361707558) (lf 126647) (lf 126647))) (node (node (lf 79507) (lf 7471888054907920) (lf 79507) (lf 79507)) (node (lf 7126927893) (lf 16517668303924) (lf 7126927893) (lf 7126927893)) (node (lf 25473621) (lf 8385169370662924) (lf 25473621) (lf 25473621)) (node (lf 207141) (lf 16380765699132) (lf 207141) (lf 207141)))) (node (node (node (lf 51726981) (lf 218023) (lf 51726981) (lf 51726981)) (node (lf 15829952975015) (lf 7895888303269912) (lf 15829952975015) (lf 15829952975015)) (node (lf 50159263) (lf 14526151952392) (lf 50159263) (lf 50159263)) (node (lf 118375) (lf 6274108103346196) (lf 118375) (lf 118375))) (node (node (lf 53828237) (lf 15419380383788) (lf 53828237) (lf 53828237)) (node (lf 6588487181) (lf 12529507526696) (lf 6588487181) (lf 6588487181)) (node (lf 104011) (lf 14523744937002) (lf 104011) (lf 104011)) (node (lf 6597710796861000750) (lf 6696460157996068) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 13380115) (lf 10877018323984) (lf 13380115) (lf 13380115)) (node (lf 90673) (lf 8458428628376620) (lf 90673) (lf 90673)) (node (lf 28105872017) (lf 12112897269768) (lf 28105872017) (lf 28105872017)) (node (lf 65922747) (lf 7330466860392490) (lf 65922747) (lf 65922747))) (node (node (lf 42018956) (lf 7895887229528080) (lf 42018956) (lf 42018956)) (node (lf 7664854551) (lf 28487231540) (lf 7664854551) (lf 7664854551)) (node (lf 38427) (lf 6274931663331340) (lf 38427) (lf 38427)) (lf 203057))) (node (node (node (lf 9802355205) (lf 199041) (lf 9802355205) (lf 9802355205)) (node (lf 6587435529) (lf 7048715393062942) (lf 6587435529) (lf 6587435529)) (node (lf 102083) (lf 14522663851022) (lf 102083) (lf 102083)) (node (lf 12674084653025320) (lf 19879981076) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 27829018251) (lf 13425310200886) (lf 27829018251) (lf 27829018251)) (node (lf 12117892221068) (lf 7191378370007080) (lf 12117892221068) (lf 12117892221068)) (node (lf 54893253) (lf 15352406777904) (lf 54893253) (lf 54893253)) (node (lf 15195755057) (lf 8597103459721252) (lf 15195755057) (lf 15195755057))) (node (node (lf 77335) (lf 8455813530144784) (lf 77335) (lf 77335)) (node (lf 32392961705) (lf 6556823522405422) (lf 32392961705) (lf 32392961705)) (node (lf 15725791765) (lf 16373517940744) (lf 15725791765) (lf 15725791765)) (node (lf 205711) (lf 12255703884848) (lf 205711) (lf 205711))) (node (node (lf 42286745) (lf 6133646028722200) (lf 42286745) (lf 42286745)) (node (lf 7664325145) (lf 14592989767734) (lf 7664325145) (lf 7664325145)) (node (lf 49759) (lf 15961736378380) (lf 49759) (lf 49759)) (lf 205117)))) (node (node (node (node (lf 99973) (lf 215375) (lf 99973) (lf 99973)) (node (lf 5263725831013024772) (lf 6415533324393496) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 13081846043802) (lf 8458294947518536) (lf 13081846043802) (lf 13081846043802)) (node (lf 6381115388755739682) (lf 11426507803662) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771718) (lf 14594741413912) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 12117354301576) (lf 8456777481874462) (lf 12117354301576) (lf 12117354301576)) (node (lf 52792967) (lf 29977296946) (lf 52792967) (lf 52792967)) (node (lf 8460291869348008) (lf 16377557605414) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 4902734445166467080) (lf 15420594372684) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 14914706959) (lf 7893279647489068) (lf 14914706959) (lf 14914706959)) (node (lf 8389164252632206) (lf 7327988395808776) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8813030826419378) (lf 8177090014781476) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9857679021583368) (lf 13763241601040) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25012299410) (lf 14591916025902) (lf 25012299410) (lf 25012299410)) (node (lf 111255) (lf 21511567372) (lf 111255) (lf 111255)) (node (lf 218393) (lf 16791473518642) (lf 218393) (lf 218393)))) (node (node (node (lf 9710085) (lf 217441) (lf 9710085) (lf 9710085)) (node (lf 5299825683971458054) (lf 7261744967225368) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196783) (lf 15420844720206) (lf 17062196783) (lf 17062196783)) (node (lf 30722629) (lf 15962004813838) (lf 30722629) (lf 30722629))) (node (node (lf 10346570253) (lf 16518888349726) (lf 10346570253) (lf 10346570253)) (node (lf 31590275755) (lf 7893141671663656) (lf 31590275755) (lf 31590275755)) (node (lf 31325523593) (lf 14527769911332) (lf 31325523593) (lf 31325523593)) (node (lf 123597) (lf 31180509240) (lf 123597) (lf 123597))) (node (node (lf 28093784717) (lf 6132545443344400) (lf 28093784717) (lf 28093784717)) (node (lf 25681548943) (lf 7471891813004332) (lf 25681548943) (lf 25681548943)) (node (lf 10891858449) (lf 8174062599686152) (lf 10891858449) (lf 10891858449)) (node (lf 64344793) (lf 13078997006374) (lf 64344793) (lf 64344793))) (node (node (lf 41760395) (lf 7191375148781584) (lf 41760395) (lf 41760395)) (node (lf 8202250773) (lf 15420031537204) (lf 8202250773) (lf 8202250773)) (node (lf 25473561) (lf 11426239368204) (lf 25473561) (lf 25473561)) (node (lf 202023) (lf 16381571008572) (lf 202023) (lf 202023)))) (node (node (node (lf 10231303) (lf 205173) (lf 10231303) (lf 10231303)) (node (lf 86569) (lf 16513108598808) (lf 86569) (lf 86569)) (node (lf 25683648159) (lf 14521858017292) (lf 25683648159) (lf 25683648159)) (node (lf 62771943) (lf 8596276678510612) (lf 62771943) (lf 62771943))) (node (node (lf 4165213703) (lf 13770113454126) (lf 4165213703) (lf 4165213703)) (node (lf 8200149541) (lf 14178781259816) (lf 8200149541) (lf 8200149541)) (node (lf 53843595) (lf 14525355555882) (lf 53843595) (lf 53843595)) (node (lf 32409245359) (lf 6274522567693348) (lf 32409245359) (lf 32409245359))) (node (node (lf 47001235) (lf 7892176377756688) (lf 47001235) (lf 47001235)) (node (lf 15179472425) (lf 8459665578967084) (lf 15179472425) (lf 15179472425)) (node (lf 32401363601) (lf 12250335175688) (lf 32401363601) (lf 32401363601)) (node (lf 33353327) (lf 12254899627050) (lf 33353327) (lf 33353327))) (node (node (lf 10069198377858062) (lf 15412523221008) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 5588619561984085014) (lf 7049680686969910) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128735) (lf 6908250365648908) (lf 128735) (lf 128735)) (lf 205107))) (node (node (node (lf 9808654857) (lf 13422884311056) (lf 9808654857) (lf 9808654857)) (node (lf 14103628297) (lf 11840989452318) (lf 14103628297) (lf 14103628297)) (node (lf 11427678725) (lf 28357195790) (lf 11427678725) (lf 11427678725)) (node (lf 12674084652486696) (lf 13076581087252) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 7259957204161670) (lf 16518894641206) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6589011471) (lf 13766476992552) (lf 6589011471) (lf 6589011471)) (node (lf 14321218848908) (lf 28369779768) (lf 14321218848908) (lf 14321218848908)) (node (lf 29676081) (lf 8386134664569892) (lf 29676081) (lf 29676081))) (node (node (lf 8138247) (lf 6556132301101072) (lf 8138247) (lf 8138247)) (node (lf 23801975441) (lf 7894104549651502) (lf 23801975441) (lf 23801975441)) (node (lf 6128982939130169364) (lf 8177086256685064) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 206089) (lf 15966568214576) (lf 206089) (lf 206089))) (node (node (lf 42286745) (lf 7048439709847576) (lf 42286745) (lf 42286745)) (node (lf 21448140804120) (lf 7261749530628154) (lf 21448140804120) (lf 21448140804120)) (node (lf 115423) (lf 8386956077071372) (lf 115423) (lf 115423)) (lf 203071)))) (node (node (node (node (lf 75403) (lf 217429) (lf 75403) (lf 75403)) (node (lf 30781297317) (lf 11977623100440) (lf 30781297317) (lf 30781297317)) (node (lf 17205014647962) (lf 14595405686856) (lf 17205014647962) (lf 17205014647962)) (node (lf 117443) (lf 6696732083115022) (lf 117443) (lf 117443))) (node (node (lf 11278859) (lf 16518886776856) (lf 11278859) (lf 11278859)) (node (lf 15966585310344) (lf 8458014432464926) (lf 15966585310344) (lf 15966585310344)) (node (lf 8106588688450694) (lf 28374548560) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 122603) (lf 22858987562) (lf 122603) (lf 122603))) (node (node (lf 19499129481) (lf 15420862808142) (lf 19499129481) (lf 19499129481)) (node (lf 25682075307) (lf 13766999697452) (lf 25682075307) (lf 25682075307)) (node (lf 10892384841) (lf 7328538151626760) (lf 10892384841) (lf 10892384841)) (node (lf 25579375077428) (lf 6696735304340518) (lf 25579375077428) (lf 25579375077428))) (node (node (lf 11015690987656) (lf 15412515334160) (lf 11015690987656) (lf 11015690987656)) (node (lf 16655125669522) (lf 12806265531444) (lf 16655125669522) (lf 16655125669522)) (node (lf 114375) (lf 6203738284902412) (lf 114375) (lf 114375)) (node (lf 215327) (lf 25517652024) (lf 215327) (lf 215327)))) (node (node (node (lf 39129733) (lf 201065) (lf 39129733) (lf 39129733)) (node (lf 31050257063) (lf 13764329508888) (lf 31050257063) (lf 31050257063)) (node (lf 17062194719) (lf 16522772275296) (lf 17062194719) (lf 17062194719)) (node (lf 61196997) (lf 7331837491841038) (lf 61196997) (lf 61196997))) (node (node (lf 38083211) (lf 26216523816) (lf 38083211) (lf 38083211)) (node (lf 12805221734026) (lf 6556272961281064) (lf 12805221734026) (lf 12805221734026)) (node (lf 31325522569) (lf 14522670142502) (lf 31325522569) (lf 31325522569)) (node (lf 117421) (lf 31985818684) (lf 117421) (lf 117421))) (node (node (lf 28097979017) (lf 7258445358575632) (lf 28097979017) (lf 28097979017)) (node (lf 32128196263) (lf 7191378906877996) (lf 32128196263) (lf 32128196263)) (node (lf 15192072777) (lf 7329775102217224) (lf 15192072777) (lf 15192072777)) (node (lf 33081643224) (lf 16377544472614) (lf 33081643224) (lf 33081643224))) (node (node (lf 42284693) (lf 8458012553416720) (lf 42284693) (lf 42284693)) (node (lf 15718443541) (lf 15420568410164) (lf 15718443541) (lf 15718443541)) (node (lf 59093705) (lf 11701116228620) (lf 59093705) (lf 59093705)) (lf 197931))) (node (node (node (lf 52236935) (lf 201607) (lf 52236935) (lf 52236935)) (node (lf 14103629349) (lf 6555859302240286) (lf 14103629349) (lf 14103629349)) (node (lf 97456) (lf 14523468636172) (lf 97456) (lf 97456)) (node (lf 64872167) (lf 6696732888421396) (lf 64872167) (lf 64872167))) (node (node (lf 10615537167) (lf 16518892544046) (lf 10615537167) (lf 10615537167)) (node (lf 23801976461) (lf 22581635112) (lf 23801976461) (lf 23801976461)) (node (lf 105037) (lf 15971283161130) (lf 105037) (lf 105037)) (node (lf 32138698415) (lf 7330053738222628) (lf 32138698415) (lf 32138698415))) (node (node (lf 11422413333) (lf 6133644954980368) (lf 11422413333) (lf 11422413333)) (node (lf 15179469329) (lf 12805191788590) (lf 15179469329) (lf 15179469329)) (node (lf 8459670569717904) (lf 13074970472456) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 100727920) (lf 13079533877290) (lf 100727920) (lf 100727920))) (node (node (lf 25677872783) (lf 6132958833949720) (lf 25677872783) (lf 25677872783)) (node (lf 13081309170838) (lf 8458017653690422) (lf 13081309170838) (lf 13081309170838)) (node (lf 108187) (lf 8597100238495756) (lf 108187) (lf 108187)) (lf 219447))) (node (node (node (lf 4758337233298133508) (lf 13425300239376) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14107824649) (lf 7893277768440862) (lf 14107824649) (lf 14107824649)) (node (lf 28642218693) (lf 14521860114452) (lf 28642218693) (lf 28642218693)) (node (lf 61198025) (lf 12116681580580) (lf 61198025) (lf 61198025))) (node (node (lf 74257) (lf 14182433463354) (lf 74257) (lf 74257)) (node (lf 8468585999) (lf 14041354901544) (lf 8468585999) (lf 8468585999)) (node (lf 14918915655) (lf 28374507580) (lf 14918915655) (lf 14918915655)) (node (lf 63299281) (lf 14315683868708) (lf 63299281) (lf 63299281))) (node (node (lf 48050839) (lf 8456088408053776) (lf 48050839) (lf 48050839)) (node (lf 46486161) (lf 7895066622332974) (lf 46486161) (lf 46486161)) (node (lf 16796599297172) (lf 7328126371634188) (lf 16796599297172) (lf 16796599297172)) (node (lf 206095) (lf 15966568216624) (lf 206095) (lf 206095))) (node (node (lf 59064985) (lf 8455814603886616) (lf 59064985) (lf 59064985)) (node (lf 8202774059) (lf 7473130642643002) (lf 8202774059) (lf 8202774059)) (node (lf 25475665) (lf 11428945218574) (lf 25475665) (lf 25475665)) (lf 200005))))) (node (node (node (node (node (lf 9733) (lf 214345) (lf 9733) (lf 9733)) (node (lf 22051) (lf 6556133374842904) (lf 22051) (lf 22051)) (node (lf 5660817894048289818) (lf 14593526638650) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 52837) (lf 13078212672526) (lf 52837) (lf 52837))) (node (node (lf 27017941637) (lf 26210270224) (lf 27017941637) (lf 27017941637)) (node (lf 23800925833) (lf 14177439082526) (lf 23800925833) (lf 23800925833)) (node (lf 8036082504795268) (lf 29969381396) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197001) (lf 15964972306468) (lf 61197001) (lf 61197001))) (node (node (lf 10876100105) (lf 14045667956808) (lf 10876100105) (lf 10876100105)) (node (lf 14910510631) (lf 14591110719528) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853350202382) (lf 15352412020804) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32407659185) (lf 13491047004196) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049799) (lf 7189588442373136) (lf 48049799) (lf 48049799)) (node (lf 7933291059) (lf 8458291457857582) (lf 7933291059) (lf 7933291059)) (node (lf 36375) (lf 10189288777740) (lf 36375) (lf 36375)) (node (lf 210195) (lf 14317562916914) (lf 210195) (lf 210195)))) (node (node (node (lf 3412485) (lf 218455) (lf 3412485) (lf 3412485)) (node (lf 30645766788) (lf 16513104898072) (lf 30645766788) (lf 30645766788)) (node (lf 42428822572) (lf 7895895282591820) (lf 42428822572) (lf 42428822572)) (node (lf 120515) (lf 8386131711779854) (lf 120515) (lf 120515))) (node (node (lf 53287563) (lf 13424767036446) (lf 53287563) (lf 53287563)) (node (lf 5370334616419582986) (lf 15414402269214) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14114132489) (lf 14523474927652) (lf 14114132489) (lf 14114132489)) (node (lf 65918635) (lf 16790411339818) (lf 65918635) (lf 65918635))) (node (node (lf 23794622089) (lf 28505341012) (lf 23794622089) (lf 23794622089)) (node (lf 32124526247) (lf 23118506028) (lf 32124526247) (lf 32124526247)) (node (lf 15187877449) (lf 5851894024521736) (lf 15187877449) (lf 15187877449)) (node (lf 33353271) (lf 7330466323521574) (lf 33353271) (lf 33353271))) (node (node (lf 79387) (lf 7893825645210640) (lf 79387) (lf 79387)) (node (lf 8201201189) (lf 14043757704244) (lf 8201201189) (lf 8201201189)) (node (lf 126615) (lf 6907425731921932) (lf 126615) (lf 126615)) (node (lf 199973) (lf 14319173532728) (lf 199973) (lf 199973)))) (node (node (node (lf 51714693) (lf 205711) (lf 51714693) (lf 51714693)) (node (lf 31050256007) (lf 7895475986406424) (lf 31050256007) (lf 31050256007)) (node (lf 50165407) (lf 15348101308424) (lf 50165407) (lf 50165407)) (node (lf 64342725) (lf 21513664532) (lf 64342725) (lf 64342725))) (node (node (lf 53813901) (lf 13425307579436) (lf 53813901) (lf 53813901)) (node (lf 88621) (lf 7893279110618152) (lf 88621) (lf 88621)) (node (lf 8177644761352328) (lf 29974100006) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17075330607) (lf 6203878945082404) (lf 17075330607) (lf 17075330607))) (node (node (lf 7330465535302792) (lf 5921851526102032) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8385998717799566) (lf 7895341231806508) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32401366733) (lf 6907837511914504) (lf 32401366733) (lf 32401366733)) (node (lf 128755) (lf 12117460672554) (lf 128755) (lf 128755))) (node (node (lf 42022036) (lf 8458287431325712) (lf 42022036) (lf 42022036)) (node (lf 93751) (lf 27681922100) (lf 93751) (lf 93751)) (node (lf 63069) (lf 8174475453420556) (lf 63069) (lf 63069)) (lf 216367))) (node (node (node (lf 52252295) (lf 217471) (lf 52252295) (lf 52252295)) (node (lf 14107824679) (lf 11840970053662) (lf 14107824679) (lf 14107824679)) (node (lf 35395) (lf 21512103438) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 12251946837012) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27821153927) (lf 30115938356) (lf 27821153927) (lf 27821153927)) (node (lf 46488229) (lf 7894103744345128) (lf 46488229) (lf 46488229)) (node (lf 54893259) (lf 28366108720) (lf 54893259) (lf 54893259)) (node (lf 16455422287022) (lf 6697147352768548) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 55915157) (lf 7259544870211600) (lf 55915157) (lf 55915157)) (node (lf 10703752284622864) (lf 15416541866030) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 124627) (lf 13487288907784) (lf 124627) (lf 124627)) (node (lf 199939) (lf 16790399776810) (lf 199939) (lf 199939))) (node (node (lf 7824008820896910) (lf 7469964983286808) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 7664855593) (lf 8458429970553910) (lf 7664855593) (lf 7664855593)) (node (lf 25475669) (lf 13075507345420) (lf 25475669) (lf 25475669)) (lf 219451)))) (node (node (node (node (lf 69253) (lf 212301) (lf 69253) (lf 69253)) (node (lf 13569905189) (lf 8456089481795608) (lf 13569905189) (lf 13569905189)) (node (lf 33738815147) (lf 7262026287585352) (lf 33738815147) (lf 33738815147)) (node (lf 54887) (lf 6696319766251534) (lf 54887) (lf 54887))) (node (node (lf 7047339141565572) (lf 13424765463576) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31319216805) (lf 21239457822) (lf 31319216805) (lf 31319216805)) (node (lf 20746823) (lf 29975199786) (lf 20746823) (lf 20746823)) (node (lf 63296169) (lf 22322114598) (lf 63296169) (lf 63296169))) (node (node (lf 10884489741) (lf 26894728264) (lf 10884489741) (lf 10884489741)) (node (lf 8468057615) (lf 11980288056364) (lf 8468057615) (lf 8468057615)) (node (lf 32132402831) (lf 6202088480577544) (lf 32132402831) (lf 32132402831)) (node (lf 64349875) (lf 16789594470436) (lf 64349875) (lf 64349875))) (node (node (lf 9857674860046344) (lf 11976549358608) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5516420955041973266) (lf 14179599162414) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 114393) (lf 11291505739788) (lf 114393) (lf 114393)) (node (lf 213273) (lf 13492926052402) (lf 213273) (lf 213273)))) (node (node (node (lf 5511685) (lf 211297) (lf 5511685) (lf 5511685)) (node (lf 5298136284355380230) (lf 7894101596861464) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471211551) (lf 8458845508642894) (lf 8471211551) (lf 8471211551)) (node (lf 30724709) (lf 13075775780878) (lf 30724709) (lf 30724709))) (node (node (lf 44906123) (lf 14182426123294) (lf 44906123) (lf 44906123)) (node (lf 5372024291182003210) (lf 6556135522326568) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5912387943877871624) (lf 28362962980) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 120525) (lf 23932729394) (lf 120525) (lf 120525))) (node (node (lf 21647137417) (lf 5569595485728784) (lf 21647137417) (lf 21647137417)) (node (lf 25681548967) (lf 8456779360922668) (lf 25681548967) (lf 25681548967)) (node (lf 15187877393) (lf 11288263542792) (lf 15187877393) (lf 15187877393)) (node (lf 64874167) (lf 22295900198) (lf 64874167) (lf 64874167))) (node (node (lf 79499) (lf 7894100523119632) (lf 79499) (lf 79499)) (node (lf 15717393957) (lf 24997557300) (lf 15717393957) (lf 15717393957)) (node (lf 23374409) (lf 8596275604768780) (lf 23374409) (lf 23374409)) (node (lf 208165) (lf 16793084132412) (lf 208165) (lf 208165)))) (node (node (node (lf 69127) (lf 199029) (lf 69127) (lf 69127)) (node (lf 15828877659782) (lf 8458838260885528) (lf 15828877659782) (lf 15828877659782)) (node (lf 25684700847) (lf 14527762571272) (lf 25684700847) (lf 25684700847)) (node (lf 29151847) (lf 11289873106964) (lf 29151847) (lf 29151847))) (node (node (lf 7189451020506244) (lf 16518892019756) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8199099941) (lf 12804386482216) (lf 8199099941) (lf 8199099941)) (node (lf 20748875) (lf 28364533802) (lf 20748875) (lf 20748875)) (node (lf 6597218146260130862) (lf 7329778860313636) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 4938833749578622995) (lf 6414432739015696) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 6589012521) (lf 7895890987624492) (lf 6589012521) (lf 6589012521)) (node (lf 32405562063) (lf 6908249828777992) (lf 32405562063) (lf 32405562063)) (node (lf 65918651) (lf 8174891796815914) (lf 65918651) (lf 65918651))) (node (node (lf 81439) (lf 8458837187143696) (lf 81439) (lf 81439)) (node (lf 8470687271) (lf 16522768597044) (lf 8470687271) (lf 8470687271)) (node (lf 63003) (lf 12113433092108) (lf 63003) (lf 63003)) (lf 197939))) (node (node (node (lf 5509489161) (lf 209281) (lf 5509489161) (lf 5509489161)) (node (lf 14105727525) (lf 7470927861274654) (lf 14105727525) (lf 14105727525)) (node (lf 104131) (lf 15347297571854) (lf 104131) (lf 104131)) (node (lf 6489131342348980264) (lf 14313536385044) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27829018247) (lf 14044993460278) (lf 27829018247) (lf 27829018247)) (node (lf 89647) (lf 7472853348814888) (lf 89647) (lf 89647)) (node (lf 28105345677) (lf 15972895346736) (lf 28105345677) (lf 28105345677)) (node (lf 29679185) (lf 12254093272100) (lf 29679185) (lf 29679185))) (node (node (lf 8139287) (lf 11564232495120) (lf 8139287) (lf 8139287)) (node (lf 46489233) (lf 7893829671742510) (lf 46489233) (lf 46489233)) (node (lf 6128983214411523140) (lf 7331424369671176) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 208131) (lf 12255704933424) (lf 208131) (lf 208131))) (node (node (lf 42286737) (lf 11565286838296) (lf 42286737) (lf 42286737)) (node (lf 10981448363298840) (lf 8459666921144374) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 48719) (lf 16374054811660) (lf 48719) (lf 48719)) (lf 207165)))) (node (node (node (node (lf 71303) (lf 216399) (lf 71303) (lf 71303)) (node (lf 5263726380768838660) (lf 7048852026711064) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17205419664554) (lf 7895482428857416) (lf 17205419664554) (lf 17205419664554)) (node (lf 118501) (lf 7329775907523598) (lf 118501) (lf 118501))) (node (node (lf 7048439728771716) (lf 15419375140888) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 15966585310372) (lf 7894102402167838) (lf 15966585310372) (lf 15966585310372)) (node (lf 60661447) (lf 58540088) (lf 60661447) (lf 60661447)) (node (lf 120427) (lf 12117486886954) (lf 120427) (lf 120427))) (node (node (lf 9575653213215756) (lf 16520106008652) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 5442533085787212814) (lf 11980307455020) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 8389164252630158) (lf 8383519566338056) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 125557) (lf 8388196248887332) (lf 125557) (lf 125557))) (node (node (lf 21649239689) (lf 14038120556560) (lf 21649239689) (lf 21649239689)) (node (lf 32529542323) (lf 8459665847402542) (lf 32529542323) (lf 32529542323)) (node (lf 108231) (lf 14315162738700) (lf 108231) (lf 108231)) (node (lf 220441) (lf 7331430006815794) (lf 220441) (lf 220441)))) (node (node (node (lf 18098693) (lf 220075) (lf 18098693) (lf 18098693)) (node (lf 5299825684776764422) (lf 7472851201331224) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062196767) (lf 16520356356174) (lf 17062196767) (lf 17062196767)) (node (lf 30722597) (lf 16374323247118) (lf 30722597) (lf 30722597))) (node (node (lf 9432437527680004) (lf 26213940254) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 25144678027) (lf 8456091629279272) (lf 25144678027) (lf 25144678027)) (node (lf 31327621829) (lf 15352403632164) (lf 31327621829) (lf 31327621829)) (node (lf 123565) (lf 32791128120) (lf 123565) (lf 123565))) (node (node (lf 28097979021) (lf 10464701460496) (lf 28097979021) (lf 28097979021)) (node (lf 32128196267) (lf 7894104281216044) (lf 32128196267) (lf 32128196267)) (node (lf 15192072781) (lf 6203875186985992) (lf 15192072781) (lf 15192072781)) (node (lf 33081643224) (lf 13491315439654) (lf 33081643224) (lf 33081643224))) (node (node (lf 49102491) (lf 7261743893483536) (lf 49102491) (lf 49102491)) (node (lf 15719494197) (lf 16519547359284) (lf 15719494197) (lf 15719494197)) (node (lf 23368217) (lf 7329775639088140) (lf 23368217) (lf 23368217)) (node (lf 204071) (lf 15970863194172) (lf 204071) (lf 204071)))) (node (node (node (lf 18619911) (lf 203659) (lf 18619911) (lf 18619911)) (node (lf 6587436581) (lf 6063278089326622) (lf 6587436581) (lf 6587436581)) (node (lf 13150432353438) (lf 15346491738124) (lf 13150432353438) (lf 13150432353438)) (node (lf 64869095) (lf 6203876797598740) (lf 64869095) (lf 64869095))) (node (node (lf 6316368399) (lf 14044991363118) (lf 6316368399) (lf 6316368399)) (node (lf 6588484109) (lf 14591099693096) (lf 6588484109) (lf 6588484109)) (node (lf 61710027) (lf 14526160865322) (lf 61710027) (lf 61710027)) (node (lf 32409243343) (lf 11704337454116) (lf 32409243343) (lf 32409243343))) (node (node (lf 47003283) (lf 8455126335372304) (lf 47003283) (lf 47003283)) (node (lf 15179472401) (lf 15416281317420) (lf 15179472401) (lf 15179472401)) (node (lf 7895689420968080) (lf 12250336224264) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 33349183) (lf 6697285597029418) (lf 33349183) (lf 33349183))) (node (node (lf 10069198377856014) (lf 16512034856976) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25683650215) (lf 7471893155181622) (lf 25683650215) (lf 25683650215)) (node (lf 114331) (lf 7330462833860620) (lf 114331) (lf 114331)) (lf 210231))) (node (node (node (lf 4758337232222555140) (lf 13423689620496) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7663276553) (lf 11978409008158) (lf 7663276553) (lf 7663276553)) (node (lf 5840188786643076100) (lf 14525348215822) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 63296231) (lf 16787446986772) (lf 63296231) (lf 63296231))) (node (node (lf 7259959083474570) (lf 26220231734) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14911036971) (lf 7473128226723880) (lf 14911036971) (lf 14911036971)) (node (lf 106063) (lf 29980392504) (lf 106063) (lf 106063)) (node (lf 29663793) (lf 8597240898675748) (lf 29663793) (lf 29663793))) (node (node (lf 14433815) (lf 7048713514014736) (lf 14433815) (lf 14433815)) (node (lf 46488209) (lf 8457054507267118) (lf 46488209) (lf 46488209)) (node (lf 32939281045) (lf 8388192490790920) (lf 32939281045) (lf 32939281045)) (node (lf 198925) (lf 13080339183664) (lf 198925) (lf 198925))) (node (node (lf 42286737) (lf 7189177199251480) (lf 42286737) (lf 42286737)) (node (lf 95803) (lf 7895068232945722) (lf 95803) (lf 95803)) (node (lf 114383) (lf 8388193027661836) (lf 114383) (lf 114383)) (lf 205119)))) (node (node (node (node (lf 99979) (lf 210263) (lf 99979) (lf 99979)) (node (lf 30780246661) (lf 13764315342872) (lf 30780246661) (lf 30780246661)) (node (lf 8202775085) (lf 8459669337063496) (lf 8202775085) (lf 8202775085)) (node (lf 120551) (lf 12113702576142) (lf 120551) (lf 120551))) (node (node (lf 11279883) (lf 26212367384) (lf 11279883) (lf 11279883)) (node (lf 15966585309320) (lf 7473126884546590) (lf 15966585309320) (lf 15966585309320)) (node (lf 102985) (lf 29985161296) (lf 102985) (lf 102985)) (node (lf 128747) (lf 13491876431914) (lf 128747) (lf 128747))) (node (node (lf 21647138445) (lf 16520374444110) (lf 21647138445) (lf 21647138445)) (node (lf 23802500751) (lf 14041878652972) (lf 23802500751) (lf 23802500751)) (node (lf 13040393805) (lf 12116138418184) (lf 13040393805) (lf 13040393805)) (node (lf 125683) (lf 7330054006658086) (lf 125683) (lf 125683))) (node (node (lf 14864921996436) (lf 16512031156240) (lf 14864921996436) (lf 14864921996436)) (node (lf 8202250803) (lf 14043220831284) (lf 8202250803) (lf 8202250803)) (node (lf 126687) (lf 6274107029604364) (lf 126687) (lf 126687)) (node (lf 217375) (lf 27938289720) (lf 217375) (lf 217375)))) (node (node (node (lf 43324037) (lf 202089) (lf 43324037) (lf 43324037)) (node (lf 24606232199) (lf 7473126079240216) (lf 24606232199) (lf 24606232199)) (node (lf 17062190623) (lf 29972566024) (lf 17062190623) (lf 17062190623)) (node (lf 61196965) (lf 8388193296097294) (lf 61196965) (lf 61196965))) (node (node (lf 45423243) (lf 15419379335208) (lf 45423243) (lf 45423243)) (node (lf 16105367754923) (lf 7048854174194728) (lf 16105367754923) (lf 16105367754923)) (node (lf 31327621769) (lf 15347303863334) (lf 31327621769) (lf 31327621769)) (node (lf 105133) (lf 32791128124) (lf 105133) (lf 105133))) (node (node (lf 28097987217) (lf 7469551592681488) (lf 28097987217) (lf 28097987217)) (node (lf 32123997839) (lf 7472853885685804) (lf 32123997839) (lf 32123997839)) (node (lf 13040390673) (lf 8174200038640648) (lf 13040390673) (lf 13040390673)) (node (lf 64606424) (lf 7331428396203046) (lf 64606424) (lf 64606424))) (node (node (lf 42284685) (lf 13763255767056) (lf 42284685) (lf 42284685)) (node (lf 8201194005) (lf 16520084232244) (lf 8201194005) (lf 8201194005)) (node (lf 115417) (lf 11701117277196) (lf 115417) (lf 115417)) (lf 199979))) (node (node (node (lf 39657095) (lf 213919) (lf 39657095) (lf 39657095)) (node (lf 7663276583) (lf 7048440515153950) (lf 7663276583) (lf 7663276583)) (node (lf 97440) (lf 15348102357004) (lf 97440) (lf 97440)) (node (lf 62770887) (lf 6274932737073172) (lf 62770887) (lf 62770887))) (node (node (lf 4866635141830415366) (lf 26218134574) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 46488235) (lf 6556822717099048) (lf 46488235) (lf 46488235)) (node (lf 5984022775292528652) (lf 16383600024618) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16524813913294) (lf 8174478674646052) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 9714463336047620) (lf 11564213096464) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 10699422554935312) (lf 13767268132910) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 8459670569193616) (lf 14311925772296) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 100727904) (lf 13491852310570) (lf 100727904) (lf 100727904))) (node (node (lf 25677346447) (lf 10878092065816) (lf 25677346447) (lf 25677346447)) (node (lf 16930540709030) (lf 13768356040758) (lf 16930540709030) (lf 16930540709030)) (node (lf 128715) (lf 12250873095180) (lf 128715) (lf 128715)) (lf 198969))) (node (node (node (lf 20573393543) (lf 14044983498768) (lf 20573393543) (lf 20573393543)) (node (lf 5335924988247820296) (lf 12528165349406) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 27567426181) (lf 15346493835284) (lf 27567426181) (lf 27567426181)) (node (lf 61197993) (lf 12254120535076) (lf 61197993) (lf 61197993))) (node (node (lf 2285640201) (lf 14594750326842) (lf 2285640201) (lf 2285640201)) (node (lf 14914708015) (lf 7895478133890088) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853485732934) (lf 29985120316) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63299249) (lf 15964957601828) (lf 63299249) (lf 63299249))) (node (node (lf 41758355) (lf 11839110404112) (lf 41758355) (lf 41758355)) (node (lf 63267497) (lf 13767282298926) (lf 63267497) (lf 63267497)) (node (lf 16796195850388) (lf 8383657542163468) (lf 16796195850388) (lf 16796195850388)) (node (lf 211217) (lf 16378886649904) (lf 211217) (lf 211217))) (node (node (lf 82577) (lf 11565306236952) (lf 82577) (lf 82577)) (node (lf 8202774043) (lf 7895480549809210) (lf 8202774043) (lf 8202774043)) (node (lf 12391577405141072) (lf 12116139991054) (lf 12391577405141072) (lf 12391577405141072)) (lf 204101))))) (node (node (node (node (node (lf 5639) (lf 216393) (lf 5639) (lf 5639)) (node (lf 26147) (lf 7048714587756568) (lf 26147) (lf 26147)) (node (lf 5660817893911712794) (lf 8459667458015290) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 54885) (lf 14315163262990) (lf 54885) (lf 54885))) (node (node (lf 27017945737) (lf 13421544225816) (lf 27017945737) (lf 27017945737)) (node (lf 31319216807) (lf 14589757515806) (lf 31319216807) (lf 31319216807)) (node (lf 8036632260609156) (lf 28363014180) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196969) (lf 16789606033444) (lf 61196969) (lf 61196969))) (node (node (lf 10884489743) (lf 14183106911304) (lf 10884489743) (lf 10884489743)) (node (lf 8468059663) (lf 8459665042096168) (lf 8468059663) (lf 8468059663)) (node (lf 28105873039) (lf 16385220598864) (lf 28105873039) (lf 28105873039)) (node (lf 16593398636720) (lf 14315683870756) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 6414433838244998) (lf 7471063421180944) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5514450355327091730) (lf 14042160207918) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 60951) (lf 6695219986180108) (lf 60951) (lf 60951)) (node (lf 198933) (lf 16379155083314) (lf 198933) (lf 198933)))) (node (node (node (lf 5509637) (lf 210267) (lf 5509637) (lf 5509637)) (node (lf 30646815364) (lf 20434151448) (lf 30646815364) (lf 30646815364)) (node (lf 42428819500) (lf 8458845240207436) (lf 42428819500) (lf 42428819500)) (node (lf 124611) (lf 19074674702) (lf 124611) (lf 124611))) (node (node (lf 40705675) (lf 13425303909406) (lf 40705675) (lf 40705675)) (node (lf 5372024291182269986) (lf 6133923054114856) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5912387943877872708) (lf 15348108648484) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61707947) (lf 23664293936) (lf 61707947) (lf 61707947))) (node (node (lf 28089589385) (lf 16522790363232) (lf 28089589385) (lf 28089589385)) (node (lf 25682075279) (lf 6556823253969964) (lf 25682075279) (lf 25682075279)) (node (lf 10892382737) (lf 5992631513925640) (lf 10892382737) (lf 10892382737)) (node (lf 126707) (lf 8174891259944998) (lf 126707) (lf 126707))) (node (node (lf 15482395) (lf 8456775602826256) (lf 15482395) (lf 15482395)) (node (lf 8201201173) (lf 14593515615284) (lf 8201201173) (lf 8201201173)) (node (lf 8670640303869078) (lf 7329638200133644) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 202021) (lf 15970863194168) (lf 202021) (lf 202021)))) (node (node (node (lf 43330181) (lf 209263) (lf 43330181) (lf 43330181)) (node (lf 31052353159) (lf 8458425944022040) (lf 31052353159) (lf 31052353159)) (node (lf 50163375) (lf 29966233608) (lf 50163375) (lf 50163375)) (node (lf 64342693) (lf 16789066016788) (lf 64342693) (lf 64342693))) (node (node (lf 45423237) (lf 15416273426467) (lf 45423237) (lf 45423237)) (node (lf 6588487205) (lf 8456229068233768) (lf 6588487205) (lf 6588487205)) (node (lf 8177645701663880) (lf 14523476500522) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15195741743) (lf 11429459545124) (lf 15195741743) (lf 15195741743))) (node (node (lf 7330465535301768) (lf 6062589015505936) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8386960926002318) (lf 8458291189422124) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 28105874065) (lf 7330049980126216) (lf 28105874065) (lf 28105874065)) (node (lf 128747) (lf 6697148158074922) (lf 128747) (lf 128747))) (node (node (lf 42022028) (lf 7895474912664592) (lf 42022028) (lf 42022028)) (node (lf 8470687283) (lf 15421642156084) (lf 8470687283) (lf 8470687283)) (node (lf 47643) (lf 8385581687526412) (lf 47643) (lf 47643)) (lf 198961))) (node (node (node (lf 6977933276680327) (lf 219519) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14103629321) (lf 6415396690745374) (lf 14103629321) (lf 14103629321)) (node (lf 38467) (lf 29972569102) (lf 38467) (lf 38467)) (node (lf 119401) (lf 7330601346556948) (lf 119401) (lf 119401))) (node (node (lf 23529857679) (lf 32263430196) (lf 23529857679) (lf 23529857679)) (node (lf 46488205) (lf 8457053701960744) (lf 46488205) (lf 46488205)) (node (lf 53843653) (lf 29976721456) (lf 53843653) (lf 53843653)) (node (lf 123505) (lf 7330466055086116) (lf 123505) (lf 123505))) (node (node (lf 55913093) (lf 7470651104317456) (lf 55913093) (lf 55913093)) (node (lf 46489261) (lf 16516057688110) (lf 46489261) (lf 46489261)) (node (lf 108179) (lf 14311925774344) (lf 108179) (lf 108179)) (node (lf 201607) (lf 7331428933073962) (lf 201607) (lf 201607))) (node (node (lf 7824008820894862) (lf 8455127409114136) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 7664855577) (lf 14180672904246) (lf 7664855577) (lf 7664855577)) (node (lf 25475661) (lf 13487825778700) (lf 25475661) (lf 25475661)) (lf 198973)))) (node (node (node (node (lf 71301) (lf 216397) (lf 71301) (lf 71301)) (node (lf 5262036981152760836) (lf 11840184145944) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25145726619) (lf 7473132521691208) (lf 25145726619) (lf 25145726619)) (node (lf 58983) (lf 7329638468569102) (lf 58983) (lf 58983))) (node (node (lf 7048438653193348) (lf 13425302336536) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31317117577) (lf 6556821374921758) (lf 31317117577) (lf 31317117577)) (node (lf 54366919) (lf 28366159920) (lf 54366919) (lf 54366919)) (node (lf 32407655081) (lf 22322116646) (lf 32407655081) (lf 32407655081))) (node (node (lf 10884489737) (lf 14183643782220) (lf 10884489737) (lf 10884489737)) (node (lf 14914706983) (lf 6556273498151980) (lf 14914706983) (lf 14914706983)) (node (lf 8389164252632262) (lf 9638996088840) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64874163) (lf 8175853064191012) (lf 64874163) (lf 64874163))) (node (node (lf 9857679021583380) (lf 12526286301200) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25146779283) (lf 7895891256059950) (lf 25146779283) (lf 25146779283)) (node (lf 111303) (lf 11703822603276) (lf 111303) (lf 111303)) (node (lf 214297) (lf 14317562918962) (lf 214297) (lf 214297)))) (node (node (node (lf 9705989) (lf 213345) (lf 9705989) (lf 9705989)) (node (lf 5299825684777029154) (lf 8457051554477080) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062196791) (lf 14596210993230) (lf 17062196791) (lf 17062196791)) (node (lf 27576901) (lf 13488094214158) (lf 27576901) (lf 27576901))) (node (node (lf 53302923) (lf 14594742986782) (lf 53302923) (lf 53302923)) (node (lf 25144679083) (lf 7048716735240232) (lf 25144679083) (lf 25144679083)) (node (lf 31325523653) (lf 29973575716) (lf 31325523653) (lf 31325523653)) (node (lf 120493) (lf 16791485081650) (lf 120493) (lf 120493))) (node (node (lf 23794621065) (lf 5921439209238544) (lf 23794621065) (lf 23794621065)) (node (lf 23533014671) (lf 12530063273004) (lf 23533014671) (lf 23533014671)) (node (lf 13040392777) (lf 6696318960945160) (lf 13040392777) (lf 13040392777)) (node (lf 64868023) (lf 14315952304166) (lf 64868023) (lf 64868023))) (node (node (lf 95899) (lf 8457050480735248) (lf 95899) (lf 95899)) (node (lf 15717393941) (lf 14045636759604) (lf 15717393941) (lf 15717393941)) (node (lf 23374361) (lf 5992769489751052) (lf 23374361) (lf 23374361)) (node (lf 197927) (lf 14319978842172) (lf 197927) (lf 197927)))) (node (node (node (lf 3936775) (lf 200053) (lf 3936775) (lf 3936775)) (node (lf 15829951401606) (lf 14588963235864) (lf 15829951401606) (lf 15829951401606)) (node (lf 25684700831) (lf 15352396292104) (lf 25684700831) (lf 25684700831)) (node (lf 27577895) (lf 11289874155540) (lf 27577895) (lf 27577895))) (node (node (lf 73231) (lf 26218096686) (lf 73231) (lf 73231)) (node (lf 6051088909) (lf 13766462826536) (lf 6051088909) (lf 6051088909)) (node (lf 5948486421909898250) (lf 28364535850) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 6597710796860988462) (lf 8174203796737060) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 39660179) (lf 7047751441333264) (lf 39660179) (lf 39660179)) (node (lf 6589012497) (lf 8458840945240108) (lf 6589012497) (lf 6589012497)) (node (lf 32401366673) (lf 7330462296989704) (lf 32401366673) (lf 32401366673)) (node (lf 128757) (lf 8385998030921770) (lf 128757) (lf 128757))) (node (node (lf 10069194215795726) (lf 14587889494032) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8470160935) (lf 30097850420) (lf 8470160935) (lf 8470160935)) (node (lf 6237280849675981850) (lf 12113434140684) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 199987))) (node (node (node (lf 9804456457) (lf 13420736819216) (lf 9804456457) (lf 9804456457)) (node (lf 7661177353) (lf 7893140329486366) (lf 7661177353) (lf 7661177353)) (node (lf 100933) (lf 14523469160462) (lf 100933) (lf 100933)) (node (lf 12673603213496360) (lf 16375128551444) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 6132957785691270) (lf 14182432414774) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 6589011495) (lf 7895065817026600) (lf 6589011495) (lf 6589011495)) (node (lf 54893197) (lf 16385212210224) (lf 54893197) (lf 54893197)) (node (lf 29679153) (lf 12254094320676) (lf 29679153) (lf 29679153))) (node (node (lf 14430743) (lf 11839091005456) (lf 14430743) (lf 14430743)) (node (lf 63267503) (lf 8456779629358126) (lf 63267503) (lf 63267503)) (node (lf 6128138514200037396) (lf 8175849306094600) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 222127) (lf 23638077488) (lf 222127) (lf 222127))) (node (node (lf 82591) (lf 6415121007530008) (lf 82591) (lf 82591)) (node (lf 21448141334568) (lf 15417623494710) (lf 21448141334568) (lf 21448141334568)) (node (lf 65119) (lf 16786373244940) (lf 65119) (lf 65119)) (lf 208189)))) (node (node (node (node (lf 75399) (lf 211285) (lf 75399) (lf 75399)) (node (lf 5263726381305709572) (lf 7893276963134488) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17205419664538) (lf 8458432386473032) (lf 17205419664538) (lf 17205419664538)) (node (lf 120549) (lf 8385307078052878) (lf 120549) (lf 120549))) (node (node (lf 71179) (lf 16513104889368) (lf 71179) (lf 71179)) (node (lf 8174891678910600) (lf 8457052359783454) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 54365831) (lf 55394364) (lf 54365831) (lf 54365831)) (node (lf 29152843) (lf 12254925841450) (lf 29152843) (lf 29152843))) (node (node (lf 9575653213215752) (lf 27431599180) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5444222897855681550) (lf 12530044397612) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8389164117101710) (lf 9776435043336) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 25579378755636) (lf 6204154091426854) (lf 25579378755636) (lf 25579378755636))) (node (node (lf 21649238665) (lf 14175560034320) (lf 21649238665) (lf 21649238665)) (node (lf 32528492178) (lf 15416549752878) (lf 32528492178) (lf 32528492178)) (node (lf 126675) (lf 5851894561392652) (lf 126675) (lf 126675)) (node (lf 210207) (lf 7331842323679282) (lf 210207) (lf 210207)))) (node (node (node (lf 18106885) (lf 221537) (lf 18106885) (lf 18106885)) (node (lf 24607806119) (lf 7895063669542936) (lf 24607806119) (lf 24607806119)) (node (lf 8470158879) (lf 8459670947676244) (lf 8470158879) (lf 8470158879)) (node (lf 26511909) (lf 7331425174977550) (lf 26511909) (lf 26511909))) (node (node (lf 4830535838627795972) (lf 13423427475496) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31590276779) (lf 11842331629608) (lf 31590276779) (lf 31590276779)) (node (lf 28104297097) (lf 15972892200996) (lf 28104297097) (lf 28104297097)) (node (lf 63281837) (lf 27959271484) (lf 63281837) (lf 63281837))) (node (node (lf 23798817417) (lf 7047339124469776) (lf 23798817417) (lf 23798817417)) (node (lf 32123999887) (lf 8457054238831660) (lf 32123999887) (lf 32123999887)) (node (lf 13040392721) (lf 11425701448712) (lf 13040392721) (lf 13040392721)) (node (lf 64612584) (lf 14315952306214) (lf 64612584) (lf 64612584))) (node (node (lf 49100435) (lf 7472850127589392) (lf 49100435) (lf 49100435)) (node (lf 7664323093) (lf 26876612660) (lf 7664323093) (lf 7664323093)) (node (lf 56994505) (lf 6204150601765900) (lf 56994505) (lf 56994505)) (node (lf 208167) (lf 16383181627452) (lf 208167) (lf 208167)))) (node (node (node (lf 37556871) (lf 215971) (lf 37556871) (lf 37556871)) (node (lf 7661178405) (lf 6133646834028574) (lf 7661178405) (lf 7661178405)) (node (lf 50160289) (lf 14522663326732) (lf 50160289) (lf 50160289)) (node (lf 61198023) (lf 6204151675507732) (lf 61198023) (lf 61198023))) (node (node (lf 10611335695) (lf 14594747181102) (lf 10611335695) (lf 10611335695)) (node (lf 8200149517) (lf 15415736559656) (lf 8200149517) (lf 8200149517)) (node (lf 54367883) (lf 14527771484202) (lf 54367883) (lf 54367883)) (node (lf 32409243311) (lf 11704338502692) (lf 32409243311) (lf 32409243311))) (node (node (lf 7400970914441363) (lf 10877037722640) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 6588486161) (lf 16515792953388) (lf 6588486161) (lf 6588486161)) (node (lf 8458639374389392) (lf 7330599735944200) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 6885977045520137278) (lf 22832771114) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5155429569463331854) (lf 5921852599843864) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25683650199) (lf 7894105623393334) (lf 25683650199) (lf 25683650199)) (node (lf 108235) (lf 8174887770284044) (lf 108235) (lf 108235)) (lf 213303))) (node (node (node (lf 4758337233296296964) (lf 26210232336) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14107828777) (lf 6415534129699870) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336398889988) (lf 15352397864974) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32407670473) (lf 11429486808100) (lf 32407670473) (lf 32407670473))) (node (node (lf 7259959083474566) (lf 13770116599866) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6589009423) (lf 7895340694935592) (lf 6589009423) (lf 6589009423)) (node (lf 14919441991) (lf 31197024312) (lf 14919441991) (lf 14919441991)) (node (lf 12955629020815408) (lf 22027464740) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 41759383) (lf 7470925982226448) (lf 41759383) (lf 41759383)) (node (lf 63267501) (lf 12805209617454) (lf 63267501) (lf 63267501)) (node (lf 16796599297220) (lf 8599298724896776) (lf 16796599297220) (lf 16796599297220)) (node (lf 199949) (lf 13492657616944) (lf 199949) (lf 199949))) (node (node (lf 42283665) (lf 7470652178059288) (lf 42283665) (lf 42283665)) (node (lf 8471737907) (lf 8458018190561338) (lf 8471737907) (lf 8471737907)) (node (lf 114335) (lf 6273007786403854) (lf 114335) (lf 114335)) (lf 209815)))) (node (node (node (node (lf 99987) (lf 213335) (lf 99987) (lf 99987)) (node (lf 23129574020) (lf 14039194298392) (lf 23129574020) (lf 23129574020)) (node (lf 21723557161004) (lf 16519551049800) (lf 21723557161004) (lf 21723557161004)) (node (lf 124647) (lf 7330463102296078) (lf 124647) (lf 124647))) (node (node (lf 37558923) (lf 13423424854046) (lf 37558923) (lf 37558923)) (node (lf 7931189803) (lf 8458289310373918) (lf 7931189803) (lf 7931189803)) (node (lf 14114132549) (lf 15346766466084) (lf 14114132549) (lf 14114132549)) (node (lf 120523) (lf 14316510158890) (lf 120523) (lf 120523))) (node (node (lf 23794622093) (lf 27700034638) (lf 23794622093) (lf 23794622093)) (node (lf 32124526251) (lf 14591636564012) (lf 32124526251) (lf 32124526251)) (node (lf 15187877453) (lf 21510516744) (lf 15187877453) (lf 15187877453)) (node (lf 64349909) (lf 6274935152992294) (lf 64349909) (lf 64349909))) (node (node (lf 14863981684872) (lf 19360409616) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664330277) (lf 15417615608884) (lf 7664330277) (lf 7664330277)) (node (lf 114327) (lf 11288799365132) (lf 114327) (lf 114327)) (node (lf 218399) (lf 31165806648) (lf 218399) (lf 218399)))) (node (node (node (lf 51712645) (lf 207209) (lf 51712645) (lf 51712645)) (node (lf 31052354215) (lf 7895338547451928) (lf 31052354215) (lf 31052354215)) (node (lf 11197297449266222) (lf 14521856968712) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 125669) (lf 11291507836948) (lf 125669) (lf 125669))) (node (node (lf 53811851) (lf 16518890971176) (lf 53811851) (lf 53811851)) (node (lf 16103756617354) (lf 7189591663598632) (lf 16103756617354) (lf 16103756617354)) (node (lf 8177645701663940) (lf 15348109172774) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524141238444) (lf 16380778830910) (lf 16524141238444) (lf 16524141238444))) (node (node (lf 6203464102779016) (lf 7891764060893200) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 32128196239) (lf 7895066353897516) (lf 32128196239) (lf 32128196239)) (node (lf 15187874321) (lf 6204150064894984) (lf 15187874321) (lf 15187874321)) (node (lf 64082136) (lf 8177090283216934) (lf 64082136) (lf 64082136))) (node (node (lf 40708749) (lf 7262018771392528) (lf 40708749) (lf 40708749)) (node (lf 15719492133) (lf 27413485620) (lf 15719492133) (lf 15719492133)) (node (lf 111305) (lf 6696731814679564) (lf 111305) (lf 111305)) (lf 203051))) (node (node (node (lf 43851399) (lf 210303) (lf 43851399) (lf 43851399)) (node (lf 6587436553) (lf 7892865451577374) (lf 6587436553) (lf 6587436553)) (node (lf 49897632) (lf 28356671500) (lf 49897632) (lf 49897632)) (node (lf 62770855) (lf 12114506833940) (lf 62770855) (lf 62770855))) (node (node (lf 21378702987) (lf 26221245492) (lf 21378702987) (lf 21378702987)) (node (lf 45438629) (lf 7893828866436136) (lf 45438629) (lf 45438629)) (node (lf 11687544482993164) (lf 16385210637354) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 16524813913262) (lf 8385584908751908) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 40184467) (lf 6415119933788176) (lf 40184467) (lf 40184467)) (node (lf 10703752285149224) (lf 14042147088430) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 43603) (lf 15961199505416) (lf 43603) (lf 43603)) (node (lf 100720736) (lf 14316489177130) (lf 100720736) (lf 100720736))) (node (node (lf 25677344399) (lf 7047752515075096) (lf 25677344399) (lf 25677344399)) (node (lf 16930540709014) (lf 7473130105772086) (lf 16930540709014) (lf 16930540709014)) (node (lf 104091) (lf 18806239244) (lf 104091) (lf 104091)) (lf 201017))) (node (node (node (lf 22722974343) (lf 14182422453264) (lf 22722974343) (lf 22722974343)) (node (lf 23800925861) (lf 12803044304926) (lf 23800925861) (lf 23800925861)) (node (lf 30791801541) (lf 14522665423892) (lf 30791801541) (lf 30791801541)) (node (lf 31333388969) (lf 22053679140) (lf 31333388969) (lf 31333388969))) (node (node (lf 6581132813) (lf 15419384053818) (lf 6581132813) (lf 6581132813)) (node (lf 14911036943) (lf 8458428091505704) (lf 14911036943) (lf 14911036943)) (node (lf 6020121941324106766) (lf 31999188028) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 63296209) (lf 16377276035108) (lf 63296209) (lf 63296209))) (node (node (lf 48049811) (lf 11976529959952) (lf 48049811) (lf 48049811)) (node (lf 63267473) (lf 7262022797924398) (lf 63267473) (lf 63267473)) (node (lf 45639) (lf 5780426305054732) (lf 45639) (lf 45639)) (node (lf 213265) (lf 16791205083184) (lf 213265) (lf 213265))) (node (node (lf 115361) (lf 6133920906631192) (lf 115361) (lf 115361)) (node (lf 8471209515) (lf 8458430507424826) (lf 8471209515) (lf 8471209515)) (node (lf 30257295568) (lf 12253578945550) (lf 30257295568) (lf 30257295568)) (lf 206149))))) (node (node (node (node (node (lf 9735) (lf 221513) (lf 9735) (lf 9735)) (node (lf 84517) (lf 7470927055968280) (lf 84517) (lf 84517)) (node (lf 25684698795) (lf 15418160365626) (lf 25684698795) (lf 25684698795)) (node (lf 58981) (lf 16376747580430) (lf 58981) (lf 58981))) (node (node (lf 27022144137) (lf 13423691717656) (lf 27022144137) (lf 27022144137)) (node (lf 31317118601) (lf 15414394382366) (lf 31317118601) (lf 31317118601)) (node (lf 8036632797480068) (lf 29973626916) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31332864681) (lf 11704633152550) (lf 31332864681) (lf 31332864681))) (node (node (lf 6581131785) (lf 14595423774792) (lf 6581131785) (lf 6581131785)) (node (lf 14914706987) (lf 15415744446504) (lf 14914706987) (lf 14914706987)) (node (lf 32132931215) (lf 5779876012365832) (lf 32132931215) (lf 32132931215)) (node (lf 124531) (lf 15964957603876) (lf 124531) (lf 124531))) (node (node (lf 78361) (lf 7893275889392656) (lf 78361) (lf 78361)) (node (lf 5516420955310679586) (lf 7473266470984750) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6165082517612825622) (lf 6906326220285964) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 202005) (lf 16791473516594) (lf 202005) (lf 202005)))) (node (node (node (lf 9703941) (lf 212315) (lf 9703941) (lf 9703941)) (node (lf 85543) (lf 8456776676568088) (lf 85543) (lf 85543)) (node (lf 97855) (lf 14595942557772) (lf 97855) (lf 97855)) (node (lf 16661580728514) (lf 14312731078670) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 44899979) (lf 13770109259806) (lf 44899979) (lf 44899979)) (node (lf 5372023466279846922) (lf 11842312230952) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5911824443228325896) (lf 28362960932) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 123627) (lf 16378899782704) (lf 123627) (lf 123627))) (node (node (lf 23798817423) (lf 30115953760) (lf 23798817423) (lf 23798817423)) (node (lf 32128197295) (lf 7471616935095340) (lf 32128197295) (lf 32128197295)) (node (lf 15192072783) (lf 6203737748031496) (lf 15192072783) (lf 15192072783)) (node (lf 126695) (lf 8597103728156710) (lf 126695) (lf 126695))) (node (node (lf 81563) (lf 12526305176592) (lf 81563) (lf 81563)) (node (lf 15719492147) (lf 15418152481844) (lf 15719492147) (lf 15719492147)) (node (lf 111193) (lf 8174063136557068) (lf 111193) (lf 111193)) (node (lf 204069) (lf 14319173532732) (lf 204069) (lf 204069)))) (node (node (node (lf 51718789) (lf 216433) (lf 51718789) (lf 51718789)) (node (lf 12530342776454) (lf 14176646372376) (lf 12530342776454) (lf 12530342776454)) (node (lf 50163359) (lf 28355622920) (lf 50163359) (lf 50163359)) (node (lf 60132005) (lf 5992633124538388) (lf 60132005) (lf 60132005))) (node (node (lf 53811845) (lf 15416273438252) (lf 53811845) (lf 53811845)) (node (lf 8200149547) (lf 11979770584104) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701662856) (lf 15348110221354) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17074789935) (lf 11429460593700) (lf 17074789935) (lf 17074789935))) (node (node (lf 75283) (lf 6132957760207888) (lf 75283) (lf 75283)) (node (lf 8386960790473870) (lf 7895478670761004) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 32401366729) (lf 12112896221192) (lf 32401366729) (lf 32401366729)) (node (lf 128699) (lf 6908254392180778) (lf 128699) (lf 128699))) (node (node (lf 40446092) (lf 8458424870280208) (lf 40446092) (lf 40446092)) (node (lf 7664854567) (lf 16521157978164) (lf 7664854567) (lf 7664854567)) (node (lf 42523) (lf 8596687921632268) (lf 42523) (lf 42523)) (lf 201009))) (node (node (node (lf 70153) (lf 221567) (lf 70153) (lf 70153)) (node (lf 7663276581) (lf 6556134180149278) (lf 7663276581) (lf 7663276581)) (node (lf 101059) (lf 15346492262414) (lf 101059) (lf 101059)) (node (lf 15194165801) (lf 8597238751192084) (lf 15194165801) (lf 15194165801))) (node (node (lf 27824824975) (lf 51182644) (lf 27824824975) (lf 27824824975)) (node (lf 45435533) (lf 12804404311080) (lf 45435533) (lf 45435533)) (node (lf 53843597) (lf 14527773057072) (lf 53843597) (lf 53843597)) (node (lf 29679209) (lf 8174890991509540) (lf 29679209) (lf 29679209))) (node (node (lf 14588969297028) (lf 7892863572529168) (lf 14588969297028) (lf 14588969297028)) (node (lf 46489257) (lf 23386941486) (lf 46489257) (lf 46489257)) (node (lf 109141) (lf 15961199507464) (lf 109141) (lf 109141)) (node (lf 203659) (lf 8175853869497386) (lf 203659) (lf 203659))) (node (node (lf 7824008685366414) (lf 6063277284020248) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 7664849433) (lf 8458842287417398) (lf 7664849433) (lf 7664849433)) (node (lf 24422989) (lf 14312462645260) (lf 24422989) (lf 24422989)) (lf 203069)))) (node (node (node (node (lf 75397) (lf 210255) (lf 75397) (lf 75397)) (node (lf 5263726381306497570) (lf 11977603701784) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33737762475) (lf 7895344989902920) (lf 33737762475) (lf 33737762475)) (node (lf 58987) (lf 8385169639098382) (lf 58987) (lf 58987))) (node (node (lf 7048439726935172) (lf 14182424550424) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31319216777) (lf 7893827524258846) (lf 31319216777) (lf 31319216777)) (node (lf 60658375) (lf 29976772656) (lf 60658375) (lf 60658375)) (node (lf 61182633) (lf 15965240741926) (lf 61182633) (lf 61182633))) (node (node (lf 9575649051678728) (lf 14595960645708) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 14910508559) (lf 7471067179277356) (lf 14910508559) (lf 14910508559)) (node (lf 7825252091006094) (lf 6694669693491208) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65922739) (lf 8386959298296868) (lf 65922739) (lf 65922739))) (node (node (lf 5047131659050690568) (lf 12801165256720) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 32664022707) (lf 8458841213675566) (lf 32664022707) (lf 32664022707)) (node (lf 126681) (lf 12116139466764) (lf 126681) (lf 126681)) (node (lf 217369) (lf 16379155085362) (lf 217369) (lf 217369)))) (node (node (node (lf 18094597) (lf 215393) (lf 18094597) (lf 18094597)) (node (lf 5299825134215644166) (lf 12802256827416) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471207455) (lf 8459670142369870) (lf 8471207455) (lf 8471207455)) (node (lf 27576869) (lf 14312731080718) (lf 27576869) (lf 27576869))) (node (node (lf 72205) (lf 15419376713758) (lf 72205) (lf 72205)) (node (lf 25144153739) (lf 7470929203451944) (lf 25144153739) (lf 25144153739)) (node (lf 31327621831) (lf 14525353983012) (lf 31327621831) (lf 31327621831)) (node (lf 123621) (lf 41973816) (lf 123621) (lf 123621))) (node (node (lf 23798817421) (lf 6062176698642448) (lf 23798817421) (lf 23798817421)) (node (lf 32123999911) (lf 7049679344792620) (lf 32123999911) (lf 32123999911)) (node (lf 15187876425) (lf 7329637663262728) (lf 15187876425) (lf 15187876425)) (node (lf 64875241) (lf 15965226037286) (lf 64875241) (lf 64875241))) (node (node (lf 41760403) (lf 12801183085584) (lf 41760403) (lf 41760403)) (node (lf 8202250789) (lf 14183076237364) (lf 8202250789) (lf 8202250789)) (node (lf 25473609) (lf 11426238319628) (lf 25473609) (lf 25473609)) (node (lf 200999) (lf 15969252575292) (lf 200999) (lf 200999)))) (node (node (node (lf 10228231) (lf 202101) (lf 10228231) (lf 10228231)) (node (lf 15829952974470) (lf 8459662894612504) (lf 15829952974470) (lf 15829952974470)) (node (lf 25684696735) (lf 15343538936844) (lf 25684696735) (lf 25684696735)) (node (lf 29150759) (lf 6907426805663764) (lf 29150759) (lf 29150759))) (node (node (lf 4165213707) (lf 13425308103726) (lf 4165213707) (lf 4165213707)) (node (lf 8199099917) (lf 14041341782056) (lf 8199099917) (lf 8199099917)) (node (lf 54368971) (lf 29975148586) (lf 54368971) (lf 54368971)) (node (lf 6597710796859939886) (lf 6204153822991396) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 47000211) (lf 7469963909544976) (lf 47000211) (lf 47000211)) (node (lf 6589010449) (lf 14591647590444) (lf 6589010449) (lf 6589010449)) (node (lf 32401365705) (lf 8174887233413128) (lf 32401365705) (lf 32401365705)) (node (lf 128244) (lf 8597104265027626) (lf 128244) (lf 128244))) (node (node (lf 10069198377858070) (lf 8459661820870672) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5588619561984091158) (lf 32245342260) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114379) (lf 6697144131543052) (lf 114379) (lf 114379)) (lf 202035))) (node (node (node (lf 9808650761) (lf 13421542128656) (lf 9808650761) (lf 9808650761)) (node (lf 14107824677) (lf 8456090287101982) (lf 14107824677) (lf 14107824677)) (node (lf 11428729413) (lf 15348102881294) (lf 11428729413) (lf 11428729413)) (node (lf 12674084653010984) (lf 16787446984724) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 7258857692533894) (lf 15419383005238) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8468586027) (lf 8458015774642216) (lf 8468586027) (lf 8468586027)) (node (lf 53840525) (lf 55343160) (lf 53840525) (lf 53840525)) (node (lf 29676113) (lf 7330603494040612) (lf 29676113) (lf 29676113))) (node (node (lf 8138259) (lf 6415394811697168) (lf 8138259) (lf 8138259)) (node (lf 46488233) (lf 12530331708462) (lf 46488233) (lf 46488233)) (node (lf 6128983214411523092) (lf 7331836686534664) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 198921) (lf 14317294481456) (lf 198921) (lf 198921))) (node (node (lf 59064991) (lf 6555858496933912) (lf 59064991) (lf 59064991)) (node (lf 21448141328408) (lf 16517135130678) (lf 21448141328408) (lf 21448141328408)) (node (lf 48671) (lf 8175849842965516) (lf 48671) (lf 48671)) (lf 201023)))) (node (node (node (node (lf 99975) (lf 212309) (lf 99975) (lf 99975)) (node (lf 23264053893) (lf 8456226920750104) (lf 23264053893) (lf 23264053893)) (node (lf 17205419660442) (lf 8458844703336520) (lf 17205419660442) (lf 17205419660442)) (node (lf 124645) (lf 11701385712654) (lf 124645) (lf 124645))) (node (node (lf 3938827) (lf 16513104905752) (lf 3938827) (lf 3938827)) (node (lf 15965644998792) (lf 12803062133790) (lf 15965644998792) (lf 15965644998792)) (node (lf 60657287) (lf 58540092) (lf 60657287) (lf 60657287)) (node (lf 29152811) (lf 22858985514) (lf 29152811) (lf 29152811))) (node (node (lf 9575653213214728) (lf 14596229081166) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 23802500775) (lf 12804923353132) (lf 23802500775) (lf 23802500775)) (node (lf 107089) (lf 7328125834763272) (lf 107089) (lf 107089)) (node (lf 13096641922902068) (lf 11704606938150) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 29167530633) (lf 14587878467600) (lf 29167530633) (lf 29167530633)) (node (lf 32529540754) (lf 16516061388846) (lf 32529540754) (lf 32529540754)) (node (lf 108183) (lf 5992632050796556) (lf 108183) (lf 108183)) (node (lf 213279) (lf 8177091893829682) (lf 213279) (lf 213279)))) (node (node (node (lf 37032581) (lf 200035) (lf 37032581) (lf 37032581)) (node (lf 23532490375) (lf 8458013627158552) (lf 23532490375) (lf 23532490375)) (node (lf 17062194735) (lf 16521161662548) (lf 17062194735) (lf 17062194735)) (node (lf 119525) (lf 8386956345506830) (lf 119525) (lf 119525))) (node (node (lf 9434640309031940) (lf 13423695911976) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 31587128971) (lf 11979751185448) (lf 31587128971) (lf 31587128971)) (node (lf 31329718981) (lf 16383598451748) (lf 31329718981) (lf 31329718981)) (node (lf 117453) (lf 31180509244) (lf 117453) (lf 117453))) (node (node (lf 28093784713) (lf 7188076613873680) (lf 28093784713) (lf 28093784713)) (node (lf 25681546895) (lf 12804941181996) (lf 25681546895) (lf 25681546895)) (node (lf 15187876369) (lf 11425702497288) (lf 15187876369) (lf 15187876369)) (node (lf 64612568) (lf 15965226039334) (lf 64612568) (lf 64612568))) (node (node (lf 49100427) (lf 7895062595801104) (lf 49100427) (lf 49100427)) (node (lf 15718443557) (lf 14595931543604) (lf 15718443557) (lf 15718443557)) (node (lf 111317) (lf 6274519346467852) (lf 111317) (lf 111317)) (node (lf 216361) (lf 16386402865212) (lf 216361) (lf 216361)))) (node (node (node (lf 43848327) (lf 199555) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 11566092144670) (lf 5513169417) (lf 5513169417)) (node (lf 49897632) (lf 15347297047564) (lf 49897632) (lf 49897632)) (node (lf 61197991) (lf 11702191019028) (lf 61197991) (lf 61197991))) (node (node (lf 10615529999) (lf 15419380908078) (lf 10615529999) (lf 10615529999)) (node (lf 8199096845) (lf 16515252381736) (lf 8199096845) (lf 8199096845)) (node (lf 8247326714725514) (lf 15352405205034) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32409231023) (lf 6696735035905060) (lf 32409231023) (lf 32409231023))) (node (node (lf 76309) (lf 6063276210278416) (lf 76309) (lf 76309)) (node (lf 15179471377) (lf 12530312833070) (lf 15179471377) (lf 15179471377)) (node (lf 8459670569719952) (lf 18269368328) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 33350241) (lf 13079533875242) (lf 33350241) (lf 33350241))) (node (node (lf 21650814607) (lf 6062590089247768) (lf 21650814607) (lf 21650814607)) (node (lf 24608853655) (lf 8457055581008950) (lf 24608853655) (lf 24608853655)) (node (lf 128723) (lf 8385994004389900) (lf 128723) (lf 128723)) (lf 214327))) (node (node (node (lf 4758337233298133510) (lf 13424763366416) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14105727497) (lf 6556271619103774) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336935760900) (lf 16385203297294) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 32407670441) (lf 11704364717092) (lf 32407670441) (lf 32407670441))) (node (node (lf 7259959083209862) (lf 14044994508858) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14911036967) (lf 8458290652551208) (lf 14911036967) (lf 14911036967)) (node (lf 14919441935) (lf 28369779772) (lf 14919441935) (lf 14919441935)) (node (lf 63299305) (lf 13078728568868) (lf 63299305) (lf 63299305))) (node (node (lf 40185479) (lf 7893138450438160) (lf 40185479) (lf 40185479)) (node (lf 32392960657) (lf 7472854154121262) (lf 32392960657) (lf 32392960657)) (node (lf 14872050501780) (lf 9776971914252) (lf 14872050501780) (lf 14872050501780)) (node (lf 206093) (lf 14317294483504) (lf 206093) (lf 206093))) (node (node (lf 82585) (lf 7892864646271000) (lf 82585) (lf 82585)) (node (lf 8471737899) (lf 13768892911674) (lf 8471737899) (lf 8471737899)) (node (lf 115297) (lf 10189557213198) (lf 115297) (lf 115297)) (lf 222127)))) (node (node (node (node (lf 13351210519684) (lf 214359) (lf 13351210519684) (lf 13351210519684)) (node (lf 30646816933) (lf 14588952209432) (lf 30646816933) (lf 30646816933)) (node (lf 21723557161004) (lf 7895482965728332) (lf 21723557161004) (lf 21723557161004)) (node (lf 118467) (lf 8385994272825358) (lf 118467) (lf 118467))) (node (node (lf 40704651) (lf 13423693290526) (lf 40704651) (lf 40704651)) (node (lf 14376787499) (lf 14040012724254) (lf 14376787499) (lf 14376787499)) (node (lf 10890807817) (lf 14522669618212) (lf 10890807817) (lf 10890807817)) (node (lf 120491) (lf 15965777612842) (lf 120491) (lf 120491))) (node (node (lf 28089589389) (lf 15421668114516) (lf 28089589389) (lf 28089589389)) (node (lf 25682075303) (lf 15416273430572) (lf 25682075303) (lf 25682075303)) (node (lf 10892384785) (lf 21510518792) (lf 10892384785) (lf 10892384785)) (node (lf 125669) (lf 12116922753062) (lf 125669) (lf 125669))) (node (node (lf 14864921996424) (lf 6556819495873552) (lf 14864921996424) (lf 14864921996424)) (node (lf 7664330261) (lf 16517131430964) (lf 7664330261) (lf 7664330261)) (node (lf 126663) (lf 11288800413708) (lf 126663) (lf 126663)) (node (lf 220447) (lf 31972685880) (lf 220447) (lf 220447)))) (node (node (node (lf 39131781) (lf 209257) (lf 39131781) (lf 39131781)) (node (lf 24607805063) (lf 8458288505067544) (lf 24607805063) (lf 24607805063)) (node (lf 50165431) (lf 15346490689544) (lf 50165431) (lf 50165431)) (node (lf 117445) (lf 12253580518420) (lf 117445) (lf 117445))) (node (node (lf 38083205) (lf 26216561704) (lf 38083205) (lf 38083205)) (node (lf 16105367230090) (lf 7259960408300584) (lf 16105367230090) (lf 16105367230090)) (node (lf 7614145052117128) (lf 29974097958) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 122479) (lf 14319999819844) (lf 122479) (lf 122479))) (node (node (lf 7330463521249416) (lf 8454714018508816) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 6697148857535630) (lf 8458016311513132) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15192072721) (lf 11700580406280) (lf 15192072721) (lf 15192072721)) (node (lf 128635) (lf 6274935689863210) (lf 128635) (lf 128635))) (node (node (lf 42281613) (lf 7473125005498384) (lf 42281613) (lf 42281613)) (node (lf 15719492117) (lf 15420836846644) (lf 15719492117) (lf 15719492117)) (node (lf 111257) (lf 6907838048785420) (lf 111257) (lf 111257)) (lf 204075))) (node (node (node (lf 52240007) (lf 211867) (lf 52240007) (lf 52240007)) (node (lf 14105727527) (lf 8455815409192990) (lf 14105727527) (lf 14105727527)) (node (lf 49897632) (lf 29967284236) (lf 49897632) (lf 49897632)) (node (lf 64868007) (lf 12114507882516) (lf 64868007) (lf 64868007))) (node (node (lf 27821153931) (lf 27700010036) (lf 27821153931) (lf 27821153931)) (node (lf 45438605) (lf 8456778824051752) (lf 45438605) (lf 45438605)) (node (lf 11687544482990092) (lf 16795916888106) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 16524813900974) (lf 12116654317604) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 55913107) (lf 7048438636105744) (lf 55913107) (lf 55913107)) (node (lf 5480321169996402704) (lf 14179586566190) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 109267) (lf 16785836371976) (lf 109267) (lf 109267)) (node (lf 197891) (lf 15965762910250) (lf 197891) (lf 197891))) (node (node (lf 7821947101064334) (lf 7188490004479000) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 16929599868054) (lf 8458292531599414) (lf 16929599868054) (lf 16929599868054)) (node (lf 128667) (lf 13075507343372) (lf 128667) (lf 128667)) (lf 205113))) (node (node (node (lf 27017941639) (lf 15419373043728) (lf 27017941639) (lf 27017941639)) (node (lf 22726658697) (lf 13765120649246) (lf 22726658697) (lf 22726658697)) (node (lf 8036632798268098) (lf 29969379348) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 63296229) (lf 22053681188) (lf 63296229) (lf 63296229))) (node (node (lf 10876100109) (lf 16518895689786) (lf 10876100109) (lf 10876100109)) (node (lf 8468059687) (lf 14178793856040) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485732878) (lf 32002333756) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63296177) (lf 16789594468388) (lf 63296177) (lf 63296177))) (node (node (lf 41758343) (lf 6415532250651664) (lf 41758343) (lf 41758343)) (node (lf 8456436047761552) (lf 7473129032030254) (lf 8456436047761552) (lf 8456436047761552)) (node (lf 45591) (lf 5991532539160588) (lf 45591) (lf 45591)) (node (lf 216337) (lf 7331429738380336) (lf 216337) (lf 216337))) (node (node (lf 18979) (lf 11840164747288) (lf 18979) (lf 18979)) (node (lf 7932237339) (lf 14181209775162) (lf 7932237339) (lf 7932237339)) (node (lf 30257295520) (lf 21512089614) (lf 30257295520) (lf 30257295520)) (lf 211273))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3048c626b7a03a16e9a8a82681321538f723b08fca6b2855e2124e333208e32111509f233890d38cdaca4259aea15780920229ade68c8ad22128fce3b3909e38c610b42190a1841c0821738439425d09616ea0ad840c0ba1254eeb3baa0ff42c8f8d83edae668ba0f70538dc1837ccae6b860af322843d425cc8a10f9a8a3229aca42587e61fc9aaa810801e111609b6a288ee6a69fea178a09a02e9a2d425c5ce6889aca6a28406322855e1118016425a09b6a288ee6a685d67fa85e61258cba6b9455f157a09a1f9a0ae6ada0de6aaa02a6ba877268c808a0a7844a30b872d82bdab682b9aaa157a09a1f99aca1d8876668c9aea82fc29e81060af15785ba8269a8a829c7f26b2456342b8f59157c4061029a8a6aaa0f66ada0a610c9aca1d8876668c9aea0a7a042385855e158880e207881a82b60a76ad840a6aa84066a2a0a668c808a1128c8a82f60f71019a8a83ccc8216e843d83bc58680f60eb0248c8e11160e73b38f61838c01a81660df1cf874268ca0d66ba609b8269aaa836dab61cd9ac9835c08a24ccc8a11240bf23480be2858cb624c609b8269a32022a05a6ada09a68ca0d67dc8e1682fe0be6ba60d716e9a8a16188ee82ea0623dc8ec23f288466b260d334d8d3a2f0606323ba0626a660cf3e386ba3728dd26b9a0cb34c8db982eda8a82e9a99831e09a68c829e8109aea830dab682fc7666b260bb7fa85de1e99ad582dcf5a42b8f8982bdf720a7808a625989a82ba0b32358bc182bcc4e00f848a313803e396a0ab0c187c1829e0aa322a0a582ac44a006801e82a872e310857d82ac44a02082ae206838d829daea1dc9ab5828cc8a385844a0078729818e062827c5ce688609b8269ab5818c132164854523bdab68189a3223ba09b1d89ac9825cf5e824d0b23dd48ef23ba08b13e9099809c62e15d509b171a03d23bc8ee6b24ee717fa0266a248ef80d9ad623b9aea32285c642687e61fa8ee66aa509b1719a7280d9ad64269a8a8099ab61e58402822a07e18e86366b99a2e32780a23f8c4663d88ece3f8a08f3a98879822c5c623b9aea322a083006844981fcd3e15e606f0d68829809c5d61868616809554b15e8d426b9509b171a0366b59a7223b9aea322840217f87ee3b4909704c859e3fdc83a151a0663f24ed368880821124e2f1b686f655248ef69ca06268c85c681b88ee6b8851631da03a1109ade01080822b49a2237f909523bdab6315a06268c84c6326909a33689368208e324288ed23fd909e3b38fce3348e2e6aa8e2623ba07d821c8ce0248c8e241607f1718dca3208d7a34c8dce6b948ef8189a3226ca07e6b788c601988ed81fc5c681f8e1e3a760832b38ad26b7a07723380923238909426c5c6315a06268c90723b2909a81d8e3181fdaca1e189de688884221287e616787326a2803281ecd3e15f606f8189a32171a06e81dcad281d606f81b9a7181ddade81cc092323844981be06e1459ae231584a281c8fba3b2909a38c60731f69ab581be06268c85c66ada03a6b78c622b4a06e6b88e32131909a3b28fba1f6606f171a06b31d843d819d0ae3dc50976b28c622318e3242790a23b38ed23f38ff621288ee16789b26a28d3e35e4e2f100a06268c85c66ad8292384878e1c48f963b09096819a03a6b78c622b48e2d819dab61e38402384a06268c82921c48f963b08fb612887d9818c5c6817c08a816cc8211260573d790b23e660530979a41813c00e1c4604b7f4838d3bbd0523bb60472da8af1810ce161cb603f320843d80ec092323844180dc8aa69060334298f4980bcd4a056857d80acc8a3b9ce161cb801e112416f3b9816d809da2e6b9814e3508579808c7221c9801e30b8449807c4060288602117601b3bda01742f8f29803c35a07ace8e20b41e7079802607a600b6979aca1dd9a314d9d366803a00a2978a324e35367805a00a4dc8a3a4d96017805982228f9829805ca6e2959815804c3520d6872d803ca7a2988a4a610600b4de93862919361801c09e326845d800cb162c483567ffc15a2f05ffb2c58b1205281522f05ff70539ff334f85817fbd3fa58582b2587500b42490097fada726a685da6a241c30709fdd698c4be1299a617f9cbe27f8cb762ff5fdf0d383bd7efcbe67ef496f10083fe1019d81256c96e2568b497f6c832263ce963a48c4d260c98e2c689817f5c8ce2b98c862435fd30d4835600f5fcf4168ce342d902d337cce23018cdd26dc99626d5fcb26a8a297f1cbe6246899e2a08a1d7f0ce8e156882d7efc91a2895fbb6999a8e1319a9d370cd421604dbf3708c3636f5fb70c89fb33ca90be3c45faf2df833d7eace5a313434315c857a0d68d463528bc10ccc3422c88331209c15615f48232098bbe2085fa70bd835e0f35fa319d849d7e7cc363099f9b061818235e5f973558d6e3135f933568d723135f8f0d983c17e2c2da0ac831d7e1c34e0f05f830b9839d7dfc13e0518bc17dec08a1125f77101860e1fb85497dcc29e1ca44230ff8421) (ReplayFast.packedGroup 6 0x845883e6a2840605485026b8853e1509aca10c9ad61fba0623dc8f763b08eca3e286ba1ad8dd26b98cba1739a2207e9a2e19da0cd10cc53e82788ee6a68c1205485421409ae220f9a8a84584a204c8ed2150853e054883e6a284068458432818854e6aa87e634b87a61c887266b9802a30e8672127454320f9a8a23ba12682e9aaa82988ee20fa12682e9aaa6a28786101a1161578542307870e3e58ec23f29ac9150c83e14f9a8a101a11615785ce6b29a2204ca14a154453f054883e6a2a11615788ee6a6854234b9ae63208cba1128016020a13619d9fa2585853e177962e21f9ad539ace6a2c78e793b4cf723b08f8a3b445431509ac984fcf9241dd0a641d6127054883e6a288ee8499a9984cc36e0da803d150c8ee6a6815220f9a8a845855e1509aaa1fc962e208887e220a126585454323b9a9a20f9a8a101a11615785426b585de1fba14a1524543054883e6a2a11615788ee6a685421e9a12717985e26b99a2e838ccba02e9fa13b4cde21ae415320f88ee7fa9a726a2840630484a26ad853231da0e20549aaa1e3845a3d78eca3dd8f9a10c883e6a28406845855e7de9a320a48712307854e04c8ed1054cc121289ab669c81526b5879615788ee20f9a8a1019fea838845a3bae1263d6415330488ee14c8c7620f9fea845855e0548eea585844a19e808284d4eeb6b988ee6a6883e7fa8c1284584a26a29a728388d2e8488ec23e28ee9848c4063d68f72117a01f002854d150d61622288828084153838883e23b9fea69c9a8a101a11630484a20549ae634b8542117800a1538f723b08f8a20f9ae630488ee7faa1161289a9a3bacdda1ae454320f9a8a6b98d2e101a1163d78eca3dda14d054cc1283888ee14c883e7fa9a726a284061288ca205487861168f5a3d78ec23b28f8a3dda0621f98542173888a84845431e18c1220f88ee7faa1161289a9a19ea13200a86ba1cb8dca84e415323b883e7fa9a8a101a01e8188152150a155054cc1220f88ee7fa9a8a101a01e81887e61c8829e68c8532328a1161289a9a1738dee688805605486b63ba8165054c15223b9a9a07c81fa84f9a2d807cc1223b8532328a0e2054883e7fa9a726a2a1161289a9a3dc8f763b08eca3e28f5e8079a2e1ae86b607c8dca84f60e323b883e7fa8c16838a1563dc8ec23e2a141855c83e6a28406845a14f853854d850dab669ca1421e59ad61e39aaa1e18c128388c9e6b98c92054883e23b9fea84584a26a686ba1ad8dca07ca13e68b81fa827613f19ea13e00a81da2218dba3108725850e0e220f9a8a850a14f04ca09d850cc123059ab620f88ee7fa9a8a101a116128855e153a1263dc6133054883e23b9fea8458c12128855e6a6867a5ab86b607c888e07660e369c8c9e6b98c1630488ee6ad883e7fa9a8a101a116128855e8388082688a136585813219e854e6b58f721e5a1273b08fb61f660e330488ee14c8c76112604f6b9867a68b4153838883e23b9fea69c9a8a1018c12128855e0549aaa10c8f763de8eca3b38f5e3e7a1263069ab61e3a04e115612720f88ee7fa81526aa84323dd8eca3d79a726a2840630484a2116878e6ad443320f9a8a101a0a6818415384c9aca304843204a803220f88ee7fa9a726a28406128989662685ce688a126116a01e1e19a2e1c8872a054814a3a48bc1849cc1220f9a8a101a11612888ee6a68f5a3d78ec23b28f8a3dda06215387ee34b9ad66b9867a8499a2d84cc43204a883e23b9fea69c9a8a101a11630484a26a68c163248c9e1539ae63dc8ec23e286ba1ad8dca1738d3268881fa68b81d236d443310c9ab5263ce8e20c443320f88ee7fa9a726a2855e10c9aaa1e396ae6b287f25ac887e2084433304a13210c812a00c883e23b9fea69c9a8a101a116128a14285387221cb878630e845a3d68f5e3b08eca3e28f76263854e854cd2e6b9614f6b2812a20f88ee7fa9a8a101a11615787e63fd614b3dca1473b08fcb3f28839850cc1284c843204a883e23b9fea69c9a8a101a1163058c92327854e6b98f723b08f8a263c03220fa11630484a223b9a9a1ae8dca263a13a1cb498f00d80320db898e20b887e84fc72a84ecc4236e613320f88ee7faa1313afcebe0046133845855e585612707e86b520fc5ba6ad8c12128a132849850231d9a72112808284d86626b5a10e3d68ec234f8fca84aa11615787e620f9ac984dda22845855e23b9a9a68b827e07e92d9849e13216ea116304855e23b9a9a6b885321979ae6374a12584cc5ba81fa12f16ea0e1844c5d684380a26b5a1121174ec73b1801184ac01a15f61273829641848da2215788ee6a69a2e09f81fa17a92f9847c3b269043bb0ee81d9846c402175845a117879a0289ad61989a2d845cc8216188ee6a69aca16a8ed1844cc9e1999ae5843c5d61008796116845632780a26b9866a68b60b782d86c1826c8ce243c9de2434c1383b8c113c9d0ae3e54edb0c88eda3c95097320844538cc6726b54c134259aea8419a2238c8c0a)) (q (ReplayFast.packedGroup 6 0x154cd3e151c14215e40433b385468529a220549a5e625989a0d69aca1659a8a207a12681485468529a221549ab60549a5e0ff81426b281961d780420219ade34f8c6a15e862e85a9a723d684aa85845476ad8152697a18a3b487866b585526ad8152697854655386ce5858ee669c850a8609ae1151cece3b487861f99ad61549ab60549a5e0ff84aa1379a726b8a0de68b8622175862e1919a8a6b9813682385463f990863df46236ad815269784aa69c8ff6585802618286225529a893edc5d618ba15e6a24ed33b3a11612887e63ed8fba3d290a63b49ac93eddab60548fb66976117154a1166ad81526978fb655361176ad8152697989662684aa1379a726b88cae124849a1b6802a03180c21ca8c2e3868d227e8cb7a2d25a336ad81528629a5d3eee0626b24fb71da876e68c84326ba4ecf6b58fba6b2a0c6128a1168188f4242b8f726ad81523ed852e6b8855269786ce8099a8a1fb8ece5869ae61828cba68b80ba8479fa1809cd3e8094fb7128a0c61549ab60549a5e1429a721e58ee63ed87d93eecfba6b585526ad815269783fe84884aa137a17269c9ae26a2a0de68b860a04d9aca84587ee501854658687ce3dd864642c9ae63f7a08d848dad6154a1226a29aca84587ee5556123830a0c6154954d3eee0c66b59aca8458fba8489a8a85da1731549ab60549a5e12a84de69c9ae232ba171848e1166ad85520549a5e0ff989662687ee55584aa1379a726b88cae8379a2e182813658685461918f766b990b23f7a1221e1a08d848c49a00a80c603087322df8e1a2d24fbb6b2a1166ad9ad60c3a0c615484a21b3a0623d08f4642b90b23d68f723ee87d684887861e59a8a69c87ee3b3961a6b9860a32e9a2e85ec0ba12761778188f423d190ae42c8f5a3eea121845c1528459a5d3edc3fe3ed8fbe42b90863d68f4e11684563018002109617318b85720098495848c30e83185526ada16a15c857600c8c421cc87861f560cf34ba1217dddae668b87af34b861204d854d154e0ce69c87ae8379ae202e86423fd85b66a285866ad81526979aca1d79f761b88552127a11f1e1a181154c0ba7dd8ff66ad8152697875e8188f4242b8f7230e847a32e9ae634b8ece6b5855200ca11d154c15269783fe1cc87e6154812a8475f773fd9ab60549a5e1d7a0623d090ae3dc84961238cba1e99f75837c64232b850a8404ff76ad815269784a2137a0de12547af8339a7216d9a8a68b87ae182861285c9ad51ebc5b66a281368339a721619ab60549a5e0ff9aca1d78ff61eba0623d090ae3dc854e34ba1736b98cba1b7a171818c15269783fe81847af161815269783fe6b587ee1518f7242b87ae85e4ff76ad81526979aca1d7a0ce69c85b66a285860ff84a21379ae232ba1726b587ee3fd60cf16d9a8a6ada036833615702886020ffa18e1178c06305841e855a175863c3fe3d68f5e42b90b23d08f761078c0a85d60cf0549a5e12a85860ff9ad61e59aca1d7a0ce42b8f42818e062106890e6ba618b1d79ac93f4d0863f461873288db9860c3fe317841e85fc7da3d190b23ee617b1729a2185dc136180854d848c606327a12185cc63e1e9849185bc0c6125616b0549a5e18b863269c9ad612aa10d850c14e850616731e8e9d858d0ae3d08425833cf5a3dca0cd857c15269785960ff8ece1519ae604d865268b615b3058465847e11e07661578198f41853ce161ca4ffb4148ff9852c15269785ae6b2614318d857984dc5623d061272738bc1830daca0549a5e16ba0c2688611716b85966889a8a830c14234fa0c1836c0a211960cf17f87ee1528546305800a11960c316c857d248c92200f60bb2318ad223a60a730d8c42127802a1cc4e3304d8e317dddae66b58ecf34b9f7538cc15269785a20ff854e3b38d2e1fb8e326b94ecb1758eca827c02600c849e30e87313b2c5d6827849e00a80ba1cc9a2e31085e23b2609f1758c3632e85826b985e66a2490f31e8152697804201a80620169ade68c9a222338ae624360630ff8c661de841d7f5c66a15c4f973d290a63b4cfce20e4ecf0ff858a1514ecb1609a891ebc1320549a5e6b583fe1eb85461fb9ac93b0da9a1339ab51ebcf420549a5e01683fe3de8ece3e787ae69c8ec220f84193b0cf7a3b38f9e1eb9a723dd8eca3d78f420549a5e0169ad60549a5e0ffa0c26ba8ec21088c0611687861e69aaa3859f728024ec30549a5e20fc4aa6ad47af3d08152697805a6b5883e6b88cae3b09aaa1eb8f961088ed27f584a23858d6631b8d22398897e2349f913b4ccae0549a5e3b49fd76ba876e6ad4fcb37b8d213e5c1526978c6631a9aea6b78ed338588ce7e447af32b815269783fe625989a10a841a3148c6631a84a26ba9ade38588ce3138d523488e5e25687ae03084993b0cf420549a5e01683fe1fea0da10a8c0e39ec70e304c78a6ad48ef1d19ac920fcf420549a5e0168c5e10884de6ad455f0318499150ccc22d2453f0239fd510cce167dc415323b9a9a30484a2) (ReplayFast.packedGroup 6 0xd98bea7e3882a0bd83021ca4f730c887620c54f6322683027e34bff0fe8bfd0aec2c20ae803d3d2cbc63d24f5b2f88bfd3d2dfe65584f3b24689893c8cade40b90b63cb8f16416839a0c582062fd4ecb2558ec340b90b64004e7b1c18801384cade0c68c5340b90b63c54c1f40b90b63cb4c130bc8335302ce3638f8c4d23bd0663ce487b2db8e6d20fcb622fd45f723c8aed17cc0e63d690ae3b7455f330855d177cb4a330a16d150ce4e15042a731082a61cb454b30d842b02b8495001c15269780066a685f210a44674198f2110ada320019a9a1779ad60109aaa0549a5e6ad878a133a17e3ee441731b8d79001c5de6b585d60109aaa0549a5e0ff84166ba87563198e1215287e61fe9a8a18d862e18e9a2e69c9ae6028879a32784663d68f5e42b90b23d08f9a1c480068308429152c0426aa84166ba8e120549a5e1d585de6b585d60ff854a6a285f669c864220f9a2e04d85563de90a63e78e7917dc54a6a280426aa84166ba8e120549a5e1d585de6b585d60ff879a1c38fa24218f663df887a68b86526b98d2e32785f521ec136028a15a155454b0109aaa1059aea384815269787561779ad617583fe18d862e18e9a2e69c9ae61e680a2327870e8158465105c5de6b585d60109aaa0549a5e0ff88ee1528c523018c6a3179ade6b88dfe105863618b85b634f9a2e69c8d7a1e680a227784666889aca3d685ae1fa8746851441723b854a1779ad617580426aa81526979a8a1fe887a68b864269c8c0a1e68f7a4298415302c5de6b580426aa87fa1758c09105cc0e30183fe3d88f9e11684161c3487b1779ad60109aaa6a287fa3049ae60549a5e23b85d60ff81361558f7a3dd90a642c9ab63d88fde3a98879304c8ee1528c061779ad617580426aa815269783fe18e86461949a8a69c9a2e1fe879a0288136119a09615548ef1779ad617580426aa815269783fe305883e69c879a23b9ae618e86526a29a2e1fe80a21198f5e42c8f76302e15e6b248ef0109aaa1779ad623b87ea6b248ef175815269783fe20f9a7230580426aa85de6b5879a34b9a8a18d9a2e02884663d790b23e68c1e23b483f18b86468549a89152c5de6b580426aa854a30485de6b585d60109aaa0549a5e0ff8c0a6b9863a19186526a29a7268b87fa02881361558f7a4298f6220f8455302cc1a1779ad617580426aa815269783fe3279a7218b86426a29a2e1fe81361558f7a4298f9e23bc8ee1c3487b1779ad617580426aa878a85a9a8a1fe8879243cea63738d91152c90e1779ad617580426aa815269783fe6b287ea15285966a2863618b863a68b9a726b980a21e68fe1152c0426aa815269787461779ad61fa85d60ff842a3d090ae3d68f721528fb66a29a7218d879a8369a2d17dc4660028555177c5de0549a5e17d863e20f9a7117dc5de0548ec269745df0109aaa0549a5e0ff85f669c863e195867219b9a9a6a29ae668b858a1eb8f7a4298f4a17745f76b285f66a280426aa8152697874616585f66a281526978fba8558f4268b90ae19ea0ce6b945f70109aaa0549a5e18c86666a69ae6327a11a3d690ae3d085f20109aaa0549a5e177c8ee3ee40430549a5e0ff9ab60109a9a1338f9683198965528f4242b8f5a1779a7217d8c0a6b58eca6a286628449a2d3b2cc0a6b585f61779a723e5a0c6625954a3d090ae6ad815269780426a684ce833a1568134c0b17d85d61779a723e5a0c6625954a3d090ae3dc8f5a6ad815269780426a684ce0ff8796843845a1159a8a305a01d17ddab60549a5e0109a9a13385de14885f67fa8f96831956d17dc5f63fd9a2d17dc5de69c8f9683198965528f4242b8f5a6ad815269780426a684ce0ff85ea85580a26a2845e3279ae6370814217d9a21177cf9683198965528f4e42190a23d090ae3dc80426a6815269783fe1779ad61e98eca7dda0a68279ff21609a2e6a281361eb854e6b98c0a3078cba127802a1cc8e1638a9ae97ddc5de6b58f9683198965528f4242b8f720549a5e0ff865619c866e7dd9a897fcc0ba585853612358970109a9a0549a5e17cc5a26b245df3e585de17585f26a2865a68b85f638c9a2117dcf968319ab60549a5e0109a9a13385f538ccd3e05085be15f45f317785d66ad80426a68f96831815269784ce162954a3d08f4642b90b23dc8f8e1ae85f219d9a2e38c9ac917cdff26a645df6ad80426a68f96831815269784ce17c9a8a16285de5528f4642c8f8e1ae98967fccdda6b9589732e80426a685f26a285de6ad8152697858a1338f96831954a3d190b23e386ba372a0c917cdab60109a9a3e5a0c60549a5e13385f23fd9a2e625814268885f716981fa55285f61ad58973e59ff13fdcf967fd45f783f8f4517ccf960109a9a17d85f283e4f976ad815269780426a687e66b2875e1688f963fd561732ba179552dab60549a5e0109a9a1338fb93fddab60549a5e0109a9a133875e8184fe73738cd13b9ccba36e4ed30558bc13b3c632188cd3e15d404380d8041))) (q (q (ReplayFast.packedGroup 6 0x3898b0642e60072678a197e2cb9227e5a630d68385314cc520c5447711da0a9555d3ce0e349f726589f5552cb3e39d50d72678a1d42fc46a1ec50bb857895142dc9c62f050b3347898142bce423df50ab2468979429c7ce42e509301c807a2bb508b31e8c7e3998b3e25e50870be803d420cce6555507f2f5a14903dc3ea03d4ff72f18ff541bc3d68545067391a0513ddcb623dd490f325890d414c152802504f2d69f8940ec77e8434ae32f495491c5c4ba6984713132a0050e8cbde0e844571008455102c40a1c4470f102870d1c2c40a1c5454f1028709117c402117445b1008459101c40615345571018555239c8c623948eb23188e9107caba2b843ff0ff841d27ecbd627e4adf2ae8add2b5caba2b543ab2f783a90e6cbde0e643a72f783a53aacbda3aa4a072f58a05280cbd628049f72f589f527fcbd627f44270ff8425106c3fe1064f074198f053c3d0a63c34c2342c8c213b1d0b23b14ff342c8ff13d1d0b23d1501b42490193bfd0923bf4f6f4248f6d404d0aa404501742d90393fad0b64054b9b42f8b990a5d0be0a5499b3fa8999412cfea43550473fa9089410cfea41f4ef34148ef13b8d0523b84fbf4218fbd3afd0ae3af503f42b9081308d06e3084b9b4128b9940ed04e2e64b0f4108b0d404d03e2c34f074118b0d3b5d03a2c3499b40489990a5cf060a540133b5801185ccc9a118c402118616f0b9839f2f7839d85acb622fdcbd22fd60c32038576310857200c872d2bacb6a2ba43c30d383d20ba83c17f8cb7e83047af10187ad070cbea0705fdf2fa9fdd7f2cbe67f248ff23388fd242c8ce2424e232b18e210aacaca0aa4c032f88c012fecbe22fe4af72af8af52bbcabe2bb49af23589ad240c8ce24049072338905287cbe62874a232f98a21286cbe62864a272f98a2528acbe628a5aab0109aa97ebc2f27eb43cb2fa83c97e1cbea7e143bf2fa83bd0f0cbea0f043c72fa83c5226c89a7f84c130f68c117e9cbea7e9616301e89e1857ccca39a615b06183890f3cbea0f361572478b49854cbea070817208c803e0bd9fdd852c39a2e489f9851c02a0b350bb0b6883f2d88bd20c890ba20f61233588905400c2d6400611f2de8d123994f232ae8bc63c8611b01b8111845c26e048438305f82ca0e042bf0e1838a0b282be05c803d844cbe62468b49255ccca255610f1dc878277a60ff3f08f2d06ecbea06e60fb1f382da38460db3898e69833cbde0b5839d832ce8a3a18c4d401d0aa40155533579551831c0e24b94f9f4298f9d830ce5239d4adb2ae8ad9829c916254609f4078ef52bccb6e2bc608f39d8caa2d2606331b8c4d7e0c2d60c64fef2f788727e04f033fb8f01407d0be407605703580de502605321ba01d2bccabe2bc4aeb2af8ae917dcabe17d508f424908d813cb222d18e6d811ce4e3398e6580de03639b4af33908af17eede4a13c9fb980dcd5e35390a1807c4521e85ff32a39fbd3e1d0923e15feb3c483197f8cbea0c083660f35fb31b688b17e3c99e2f047b7063838d1ecc7b22d187b57ddc2d63844f632fa8f616bac6fa2305adf2afa0456adc79e2008faa3f0d0b63f05a9b2ae88de2b55a7301b81953e9d0be3e95a5f2379f1540dd0be40d8b0d688c74673e50c743190274249025625c0da0c84c130d38c1155acac62f0556732b8d21558df7e00f40f701c80f67f482ba45ac1720e245532ff95621548e6a55a916a3ab95663399556557ce863a7555b3948e6d555ccfe554cd4e313554f2379d7d552cb5e29d8bf53cfcfee3cf54a77579d761db9cfd4f3cbbe3a752af3cc879e3ebd0aa3eb50bb4178f1b42a8f19428ce4e3928c4d40bce8e3a74fb70b688564004f772f4834a2fd905642f82d62178f753cacfb63ca50032d88bd20d281260e74fe31849ef53f2cabe2bc4aeb23c8ae93e8ca8a26789e13dfcabe2ba47230a78721049dfb20c6412304880160494f4b3288c6e3f24f230ac8add38bcbc62ae82d62d88bde3c8455355a85525558fe2529834a2198e425578e265538fa23d28aba2f6916a2ff95622d48ff64f38b7e2308e2e42d902e2b782ae0e183920cc83360d5835201b8f7d38bcbda3cb90024ab83a20698eae38b9565400c6fa3ab95653fdcb522ae82d60ac839e3078add3f8ce425578e2615495565538fa23d28aba45a8bea0d39fe20e1838a55882ae2d48ade40b90b63ea8c125548706391885a3ee93ce0b68fdf1f2879d3eecbea2df82ea7f7833e04e80aa0ae4fa33e883da5294fa30fe95620fb83f64f392ae0b58fa13edd0be4154f773ca839d304cbea22383020f043632df8c11070c2fe07041bb0d881ba0ef4e132d68aba38443f32f883f27f845533dd94a615483ee4f382d60fd92ae390955e2ff9562389954e3e8cbc62d48aba0ac8ade40b90b63c5831a0c587ca0368eae554955a5598f9b3948f972de8d1239d4f7f0bb803d2ffcbe22dd8bfd154c35a22d887e2208e8e38d83860e29f7215488313ded0be42e4f770f68e8e38d8886) (ReplayFast.packedGroup 6 0xb58e523e5a27a5979fb222c918e29d80da5868692154883e34388661f4962d2b6cbc689692da4b98f2e3cca0160ac8ce23c690560c58ada24f82953fdce520d68e8e21f841e20b88b23538dfe15ea00239d4bd32f18bd239492f253796aa0b594ce59aa1c20d2886680590562b8967e2de8e6e5908e263fd54cf394835a3a3887e40b882e5908e2634f82b25898c52036967d400c3f60f6a226400941253682d65a996525a5a2265a396668708f323c6963e0ac92df1f28319400c3f60f6900250593ae506940221c8e460b9940e2f1a26e50193fe0d2a1da3a087063cb8f323f08ce23eb88021e787661d88add400c3f60f69002535969e5a6964e21c8e460b5a26e598963a87087ca1c192ad400c3f60f6968e400a24288f94ce0b68e4621694c60ac918b1f287060c6879e432cfa63c450030f683f65a390ca400918a21388a64b78e9a39a8d623458d1237e8552048a05689f80054b7ce9e3588e264b7a0ce0d2964a59b8e1258b52df2f18f2e8058ce24158ade4b78295462c3f60f6968e43290024628e9a58d623302ba11958dc8b24b8cdfe39a518b0b58bc63a78e267ec88b246286f615480d631482b27fb962a214962d4b7ca6a0ac9635400d2de88c92e24b688720ac87ca400627f29a8a7659c50cb0b58bc62ae8bd24bc96aa595966a3918e8221ca1c20d28f2e3cca01623b90164049056432899224482963aa8a2e2948d7e28696915a3d02e389a26e5a394dd89bd02e38d8e8e0d68d62353a1ba20a8832220857a0068032050a2670b3838d86edf721ca838e00c801e065568f5aa96563849641462cbc60b5918a58682963cb8a6a3388ade0ac96423589635586c2d658656272de8f9639d9196899518b415905a8058ce20e9918a2b7518f1bd88b1462c1a67fb4d0f5a0962629d8ae2069906a3c08229341c8765a3441f1b6888222c42972f18bf5068e0164158ae105bc3fa8898d0634394125a5a22259e83da536a1ba59496a60b58a7a0368dca05b96668708f323c683160ac963d05bc2d60368aba463918a0d68e8e21f902e20a882e22c963e3898e3e1c08d3e1a482b235e8c520c589b22e28f123c58f1e0a5a0163388efe0e6841e08b819e06888e205b61bb03683da53696a689b96668708f323c6a15e58f4d0f89f8d0e3ab969d343cd0686ea2262f18eae88f968288c8a720368ae2415905e41aa0163c68f020b583160ab82b28a08d0e59162830d6887e0e388b2057869208b61bb889a1ba89fceae50661bb3aba1ba88f96825a7966e5968a722f1a1fa876627b0b5884e222961b83383a60d281a6586565f5a0a1c259762772379f5989cc71a00f626b21a968f06983a5341cb7a3414e2f21783a1341e22638b9192504969688883da53682d65a98d065948e5239d8e6e58f8d1e33c8e260ac855230280d63558c522f39685341c2d62f78aba3728e4621ca26e599a1c23a08f323cd88ee4048efe43289123aa8d7e3758dda360968e89a8e9e2ed8e8a28a8a1a0668a8208a8d7a0338d0631f898589bd02e89ace26384963d38bceae889a26a5a7941a88ca23e86e8e5259b8e6e591834a38982b238b626b506a22686e969e88ca23e596966e2f18a7e0d288562fd8f2a83361bb40b8e265a7a2322f18a7e2fd964641682b286e626733c8c09384c2d60ac87ca0c68e12898cf122e2a0163fb625f11a8525343e1c258b4cfb33e8d0e313625b88aa23287092e1895cc7a894cd32313624f11a8531892c6ce22c4ebf006817a812416f3af816d875c1aa87589fd891cd1e39d421f087839a05783460e362430f694c988fc3da538623b15a882d88dc1aa08761c30d2a1c188cc3f64bd622f0fd925d4b7c3f64b7622b0fd83da4a26227889940e2d89695889cb5a2d49411888c3f64bb621f03590a5886c3f64ba621731f89052b5cad640c89bd877e1de0e642c70b18af1884c91a286620f0218901882cb460cd60372dfa035881c1aa0e849f724589f5880cb7e3458e75071c1c600f61ff31f8909869c91686961fb3ca8bf587dc2ea06e81c20ae471f1c78e21342cd0a3134c8f323909d87ccb460cf61ef409906187ac2ea0cf61e38788add879cada878cce24168bf5877cb0627e61db215834a85b61d72e48399874c91a2ab61cf34c8d79872c0ae14961c73458e693b2c8de2f38eca2b661c3219a0cd424d09214d50230b581aa0c58f1a40861bf04e819586ecce22b74c533148add2dccb723d661b711e8e5a33161b33478d0a24161af0d68e8e86761ab02a8115869c1aa41f61a38328bc1867ce9e2f08c7a34e8d79866d54a2616197159882d864df7e065618f2c3900a254618b0d983cd860c0720454ec33b08ad5408cf32408907d85fcb6e2bc8e420ab8f7e0c588da2c1894d85ec1ae71d6047811a1778328e9d857c2da1f28321421c30642161532dd8bf9852cc7e42760ab805839940cd01a40c4173070823e05c817e82a610f05f839182adfde814c2f600f600b321890542ecce24018f1a2b78316)) (q (ReplayFast.packedGroup 6 0x35e46bf16486bd8ebccba126424b2f98be225d824a2ac63ab25d8119121cc3e121803d670ccae126598702b80aa1a1597f06a98c965eccae02b849965ac1820e2593b02e848d622d95a67284a6661588732ba39161fd96a61f988a67084aa136988561fd96a128994a65484b6139993a8e9987d622c4a212984ce134997e8e99889621c4a265a997a8e9988563bc0ae12358d763598ed8e9c0ae8e8ccae125639f2f9a39e5638be68e78d8a57f639f3618d8255f639b2f996125628d8e57e416707d81658e5c6ca22c613784da38d8e4c49600b8c4d8e0c09e8e062b732e849566ec09e1185977276a2b563bd9ba17898ed374c9762ac4cd73178dd23258cd60ff58d72f98bea17585e617b85fa65d98d602e813a07b638f028861e8e0638b55c958e21994a98e1cca22f98d3237b8db58e0cc9e117637f04e81dd8deca5229f95f98ddd0560a5cb520a563734108f698dbc0aa0775e1b32ea10167ac05a106596b65a99ea67084d66545adb2df8e75675c7621da9e1565ad96a67584de652596b13384ea65a5a5b69684de1369ad9696de1a13c9a598dac4d61389a8d8d9cb7a2df811d8d8c0c602e8a1d5a3cd3e16da1411afc1321af44230168421241e086241807a14d46bf34b85e61af968e101635f19a85798d6e35a7308776775635b1d28746725634f224a34d8d5c3ee0e463532458a4227e49ff3628a4e27f634f0f9a2a18d1e3466088a4261042a30a887aa1ca581729998158d2ca3a291981d605ca4e29c98158d1ca3629698298d0ca1a28a824a2ad50af2db90ad25cc97231c807a242623728fa2352b5cb562b54f2b2be8b062fd8f2a0e7633f064838d8cec07a31c8972241633718e8579767c18635e5a671bea2bd691da6613584be13b9a45699dd9e13884b26995d9f7679a4d8ccddd216b9bb17a5de967af9e0e1629ef17a5de9616385a276d5e9777385967a5632f8cb9e0e6f485a67bc632f8cb9baa1689b4d8cbc5ae16a9dcd8cac0720475b376cda32a7a885ae6db632b165859a6ed5b377689dda1679b356d2db4a782859a6f35b4b16785966d25b837ae9b8216b9db18c9c29e1cc632308e8266287631f12c84be770414b0eb814a0765ee70fe8f597a2c9da2ab5dc77a29dc61659ee56c3c06201a805a6c361e32d4a1e18c6cf0241a56732d496718c5db1a1659b15565d31e1aa95958c4c85621494e551fc53a51f630f5b1853a5d35d9f1329d8551fc6967674513144843949bd26e29a8a7e51f526f49f8a6649b62eb0f6a2e98c2c9fe8c1cb822fd63030f688b98bfc08a0248aed893c35a0e3505b89390598bec35a0e24b6b0d6a1ba20a49ab26a803d17dcb6a17d62f72da89898bcc2aa00f62ef17885fa7505d2317a9d21843c2ca84362eb0d383898b9c13a078628329da28141bc17e41b4cd7335a2e34108f558b7c3e622188b98b6c0820e462d720d9f198b4c1820e45c7b8b49c7a1d4874a73f62d371f9d561dd9cf5890c08289060ff83f88018b3c726387a2cb3858e9d8b0c3da8b062c70bd9f858b0c34e0e162bf0fd88b98aec3f6698507b3b890798adca0e2ab62b3007a14d8abce8e20a62ab0da87298a9c2da0b594f5814c2fe81462a307283c58a7d85a36297218a6c89207283c9863cbd6245a18d8a5cc4235e629323b8fb1851c0da20d9a3d2b5cbce2378ad571edc861d19c79049c2e6049a16d6cfe07a6ccdb328519b3e7a185ae6da614716285a61689b757a7cd6635784496cfc5961669b996ccdb3e7709b321679d9d6cfdb3e6cb85aa76a5b3f164858e6cf551b7be9bb21679e9d53bc01685154eb53b94ea21d886254654eb53a88665b454ef8a4885a21c94ed8a4c86a214886e54b628f5b2975214e96418a2c01a00c82cd7ddcbc67dd62870b581268336283036883d89fccaa3298b49896e25a287627b2f18add3b2ca5e3b2626f2d48b5a2d59469896c67a286624f3fa89b940ccbce26e90322b75a5f1c1883669762231c19345831e0c6888621b3588d6606560c7831874e886624332085ce112622375da222756623f3a3843220a622f006857988ace8e8158831888c746742621b1de9cf5831dd561d59cfd815c5be81f600301f82cd7c5dcc62b49f155a3e0923e35683061827d59ccf2a0a5565f035a0c5592cb7a344897958eccae12756370068115589c88a22c561b1b3a24d533c87e22c500329c96813fdc50a3484adb1a9822905bc3fa05b90020f6a2263948ada5a894125a5a22253696a63e58ff60b5967a599963e036a1c20ac92e73cc90bb3c683152b6d00239483da2b6940e88b94164eb941a2f18f963fd940a5018ae20d28866415a0160e881a64fe8f732229fb12b6d00239483da8898ada88694d65a7969a0b58f963fd963a59d9662036a1c20d288663a08f2e3cc8fc23c68d0f0c58f720c88bd31cf88012b6ce520fd83da2f18bd23e58ff62b6a22a53494c629d80da2b882b241690ba4174adb3948f962f182d62b68d0e80590560a58ae229a8d6259c4d0f) (ReplayFast.packedGroup 6 0x67541c7050819506fc1be071643f11e853190ecc8a111643790d886621d96e190dd80e21797296b7df7e8864af76b78af590cc1d600f62d30fda2d1872e1ca14d642f217a3b990ac3f66ba57a35e8a1c25ed61cb8728115903d45e903885e50c640f4a0945e9039431909d35e06a97fd908c6da22e5f870d39f860f1813a0bf61d3261a1d2260641f0668a29906ca2228a891a2ad64174b480da5774af78218af5904ca5a4dc640f0d281a60e8421f0b582ae0c4821d22bc3f61b588ad201c83614e8805902df728a5cc2e8a56407005801a07660030e1a0020e264030d581760e263ff2348ac22d263cf18c862e1f05bb36ec8ad26c0620b2c7a2098e7cb2a2b1872e1ef639b7ba9efa2b49cbd427c98a25f8c724274ec302a806e0464a3b29b8a6628e9389252caba2f3901503ccec225240ef03b800203c5fcb0749fc9451d14600f636b4f39969228c30222883c90bfc2fe0a6803d335c4d63354ecb2d58ec905cc26205c61f70f5a1f5422cc6e422634b34fa3cd8d1e39e8e66337605a34589aca4e8d261e3137a369675cbc6878504f1dc99d5266c2e689a48cb2328999321c7ca4134ae73218ae588cc50688c4d43350a335144c0761445fd70539fd58a6c3e68a6602716da0253b3c5b63b34adf0ac8b622f18ade40aa1e7805a0cd406cb522f1a1e5070c3d607049ab2898a2224a89a926fca6a26f901a0a562070d98bea8814adb0368ad98a8c9968d456730f5834e8a852130d3a34d3e9c8ce0fd8fa60e48022193803a42b82cd3e9c3f63e9464f0fd9aea19396728be464f0fd9aea3118c4a30f8c322df864e23088b61b592128ffa2ea22963ff096833e0ba88a53e9cfa623063fb4f383897e6cb6e3df5b832f9a3d9691cdba28a56733118c327e6464f3118c3219383911c5da4659c871676684d269d5b4b6d29b813e9c5ca3118c3206186fa35e49eb1bd8d1614c47ff035883d1fdcbbe0fd83851e8cfa62e687a21e787f61ff84ae76a49bb2658bda3c48f163de90363fa8eaa27a89b98fdc6f623048132048bc18f6c8d62b0a3c9881ce8e2f0521b219a205482ca2e5928d62481d20628d8a5a48252074868a4248163c32358ac20d38bc1416cbca28d89964168295406d01a4185d9f28ca27559cda466a79dce12b9e49592c8ce2349649479c5168f051930d292e53bed192088ceae3139672088803a4739a620e4872e8909c79193e2d276742233138eae37288ce008803a0ab91ce42b92460b38b522f18b7e22d88c21a4a3f28fd838a057864e36e92121ca91e677882ea3759fde0cf819a08e80ce44182223be8ce22b78e2639a85ca8f652132df8e5239b887e0bc9fe27eba0be1ef850e8e451e700e80361caa22a229464f47388d600e88d2193888a1b58882224864a1ca91e644192024598a2a1c1921248e63f721388ce42b92462f18b520d18ba62ef834e3a791663898ade40aa0167c5a16e4795f172df8ac22348e520bc8b4959ccc4e0f683f60fb88ce008803a4739166441913642b82d629f8b6249182ce0a596720ac905e3898f1a40b831a1cb9f0b1d987427c556732f1910644d8a7e0aca1e14b9d6720e7521306a9bf9464cc4e46491c600e83ee4499f0a47e872e48491de1c187ca4b99cc323390ad4b9d126471802200e923e0b382b2730521331391927c291fa0fb912647188ce42b923e4938b5a0ac8e520f683f645790fe0b5a1c248492e57c2cc4e46483ee44991c623380222358ac200e90ae48f82ce0ac9f0a533a3f263da3c98f3c5b635e63cb3a39f1f0d68bc17c2c02200e82ce3a3872a0d6838e641c82a63fe05620c58f763d99061d798fd484c0da035921245d9dfb2dea245464cc4e47188c231380228fc9f0a00e872e008a3f237288b646491de22291ae36e924e3619de37789f1e77e87467cf5f1f1ce8736784519347e802200e803600b87067c7a3ce46488367c09ea21f1853a45d86ce46b5f1f1e1802e1b786ca45d849a46b87c61149e517c2c8b64938dca00e802e220887e46b8dba12791de1ca8d868f29de37789f0a1d79f1d8fcc44a1b784458f2d24e372888246b8dba361a3ca1cd874677e63cb7cf878e79c635f22088b942aca8e42a59db11a88961f04ae72b98909672ce4240b4d0b33d8d09663c14e350a35d637c3ee23058d7635998e6768612637594b65299ca66785a265059cb163a3c9652d9ca65285966636057050a0562208e318fbc0160098195826c08631fa099368cdaa3688c4d8fac1aa53063e74d788564d363e33ab93598f7d66a3ab966d7a2cbe62f89e8962fc59a62f63db14786fd633ccae13e8c761108016125589f63385ae627592f050a055647c67214c4713647992e168990d100c4021c46233096a2318f5c0ae04463d330d85798f3c57e311803d8f2c58a65663c705085718f0cc7602084418efc52215458b732b8491629e3be62d98be16898a58efe3be65285aa65663bf16985ae67263bb0d2a0cd8edcc761468076110597b14399798eccc36)))) (q (q (q (ReplayFast.packedGroup 6 0x2e582ae2f9899e8058f7a0e38bc20e98eaa06389da2b2819a35f89a9408c7ca7884f173588f162fb83f640b8d6e355902285799ca38d8b7a56f8e5239d8cf230297d33be925156fcb7a38d8bee56f97d23be55bf389986e56f9e21857cf1635883f64088e8e35d8d560d6902e3ab99ca857887e20ba4f23948b7a39d94ce33ca3ce302a2632cea3d9857ce262de95be788924230297d3393a52956fce361f287d247895be3028d0a94e50233a38d76355902e389835a5f4887e20ba15e672a50293c8e5284c94ce048a3ce2cb8b3a8498bc20e389c60ab90224e9939a29c99d5857c35a3a38d565f4887e20b8d7640b8e263ab99ca93ca1323948122533a3ce2cb8b3a2f089c689890224e5a15e4b4626360b95de857c7d278857d340b8e2689899ca94097d24e9939a29ca5495f4ce262d882d629d80da95292465f48c0a1f2a15e951a2823c4985a2e2a0162678926936899a066972236c8a29940d37660e983229fa549898ce262d882d63ab8e42940a54e1f28e124e580da898654f4d297ce29da54b0ac99d5940d7b2384982d42ed05e0ac90b9898e15e898a2813bdcb620b588763bd502329d80da68c4ef736381b2940421f2458a422d882d603681aa875a54640889fa3bd821d951cb620b580da8a081aa2e2a4d941fca5206a8b5e2b8891641589fa407907d950ca52619653f42585d194ece4e39d653700e80220b365330088c4d575d2ca03695d594bc47214c652b33c8e7527fd01e80581b20e68b9227f62730d0882d70ec882394a2716bcdaf20839c398cfcaca2b187293c5c3f63c5944a3ab8d625114f170d68d6240b8e263558d763c591ce4ce979e59199ca3028a7e1ab97920a599d641a82ae3c0838e05789ce276a16e089978606699db2498a1d3c5ce8e35d902e0d68eae4cd96426728f1693c882e20c887e22aa0a28539b326528aca8494f17672978e3a38d560d6902e4728c0a3938e362d882d6220882a94a99da89ca33e3c5652b5cf9f7285388720e38aca27389da2f08be66808a525e065273478989875ca52805901e7e28ea6875630b3638a528c265231f39065947dfc6194a195946c82e2f0863618e8b2628a60ab3bd8b8a82a650379e83a592fc0d6946633f338a5011acc3160ab838e8cf815e08b86b21ab8551676ce5221f835a47299da56b80d60c582ae0e3a27305e818e42187c21ee847e89c59db4728e520d699da94783160aba4be0e3651f03380da5868d1e5d950a703890a5946c7ce0c861f30b5906a3c0905e3c69056805a1f20c865172d882d641a8f024178f1a415a016035a1f21ff651300b803623481da2874cff33f8e697e2d01e80581aa0e983a22c19f89943c2d60e9650b0aba24d340cd0233a8c4d82ccac282c65077f4a1a1940e24e40b82ae389a27993fdfd22f064fb2678a2149cc99e49c8a2993dca7e29497c585bca5285b5f8f2f99f8d93ccd3e64b857a93ae28a893643327689ce28641d3074a4318c1e1c287697b55e9d7a687097d141ccff241c61d7294a1d587cc21e0c561df036800538bc34a38b61972678a828846133222a24918ac0da08a45f72678a8217da212600971e05b8d7e18a49fb3cda01640990568c189f9802c85e18a48f32948bca2fd9056805901e23c5f772e28bf523cc99606aa1dd17dc8f217d837e278462b1a6853a18a5e7b3cda01640990568c24e2f0698e2d788c2b27dd5ae36b89e2212b9e79558cb2e0bb95612c7cb1e87c504784ca19600f4fcb057a4e92b9c08e2b94f6b4118f692bbcaee8028fc993bc08a10e64eb09e828a0668a2e27e64e71688cd5938c4ba8e0601f2458a3225350d70b9886a8074a8b2a290d55f8d7e229c8a425fe57e35f88a4e5fa64df0d6a159858cbba8589fd1936c2d67ed8399935c41277a64d302a803d933c04e109620f87f89e1275c9d688364cb80682294abd2ae0e864c729d822d930c34a48664bf05e818e4215f7f7df89ad92ec0ba07649f728c89f5518d4ee86052732c98bc149ad26a2958a7a518526b49a8a4649c64b751b948a292927d92cc58686464af1d9874220064ab35289ad85bc1aa089492323489217ffc17642152af80682250d0dffe0d0494b265894917cc40202785f1049c2d6049a16e1d292ad929cbbe0e364a3020a439927df421dd9dfd8d6e35a77a9f021d49cd1926ccba28a64971508499924e4020ae5a4730f88d231188d6691648f22d88c21b688a5922c13a921c0aa07664831f087b2395872d91fd3ea037927591ec96a2598536323c092323490324088fe821807a31c853591dcc7e23f64730fe88c191bc08a111646b31ea3497fdc6627fd646704e81d9918c29e1cb645f6529f7d916c48e12480c215059070de8bc1603ce8e64157db05685815ead7aa21988565f657ab60388725ea5ed37b6874a7b464572c887bd914c87e7dc4a0b2828bc18f9cb1e2c887b94cfe3e621988724cf644f02a81110bec7b21f082fa1cb644b11f87c1911cb162f05c7b8109c79910ce26) (ReplayFast.packedGroup 6 0x7eb83623949fe2556a0be147a3a61ef49c33528579255ce8e89c49530fb88b5253cd8270340130fb8011244c0fe7f448f70e983a22bf9f75238cf3679e90262be8a01232c30e004483f2de90891ffcb5289e471f0fda4dd1acce561c745f708c8ec10e6cd4a5f642e3804a1b908bcb5a384421f2d68c51034ca7e29d9829004c9aa087801235880d244d94a229f822e2ba8b7a5268296415a0168769452394a1a508bd4a229f834a51c822e3cba0163f090562b8829635d8b86526941a8dd944a51488362158e7908bd4722d794a229f834a07c8bee876a40e514888a84c88b204893f61a480de33380062ac899e8dd949a0a590564179062407900642389522448b065238d7e37a40d3358801208789aa0348aea08b8f368058f8641582e27f1a19635d819a7f58d7e05ba00a0e68a7e8a0972d0e6ca828659fc60a5986e5c886ae947867a7bf9e921fb9eed0b8c2e229fa5410b8e0164158f363bf8b7a2d8829661b985a06a89fa79e8912376822a03380d65818d1e26289d2261422f2ba82d60d28e2e876839a06681aa7f198665f2985a5c58a7e84c8bc657f97861f487fd034cb620b58d62004821e26a983a03482e23cc8f368058f1a3bf90560a5983261b924603689fe0c5985a0ab899e35d816e1ab822a08b819a069815e5c8a4a63a78d5638d8c0a70e883d0b8d83a03482d60d281f22fb8e2e876a3ba0e697a2213819a06a82e226785f62328e5222c86b22388e9e39a955a35b8e862c682fa28a8cba3fd48e33948e2638da54a0be92465c884827e546b32678b625e791ce5e496ce0a5a132417906a56c90063c68f0233389521ac89122ef8a2a3a78e3670e48cb2d882d65e9974242e829520fc92628a45f760e97b660c96f684c8bc6578883e1f497690b8cab25f2971684c82df0488005034cb620b58b6e2bc8e420ab955a0348f323c683167e080da5da87ca5ed40d342b88ce2db8e4255682d638ba1da8c197a22554013087834a3ab886635888fa00480d25258b522f1819e522899e7f1a1962468a8235d819a35f816e0e88f363e1a00a0b7942d067c8660d281aa2949029034c01226a821e3ab8d6223e88663a0834a0b58b628708f2e3cc8f363cf8fc23c68f86433819e2679fc6865891a2a08d760668d7e05ba00a3aa8e460348f225b282df947a25a22c40d37f1819a35d891a2de85f65f380d2556419f8708f323c68f2e3f0819e29498563c89781067e1c23cc8f1a3cb8fc22d882d62de88663a0834a4b9924261581aa3bd89fa5c789120348e9e35ba0ca3938cf239940d34908b7a38f978e34380ce035960234786ce39d898a26185322ca8b3639389c223d846e94140130878eae35888fa2198e820d289b22f795be44b912a525946e2ae8b522f18a764028ae23ca92e6415905e2c282e20b7a0163de8b9a4018eaa0e88d2a06788ca00488e2034894d56fc8663a08eae0d282d62d8a1c23cb8f323f08f1a56f8a7603692e6343978d56fe1c23cc8f1a3cb8fc260b8f225d948fb2db8e4242b8e9e23388fa486ce6e393a0c940ad21a3ca89f9402cb5e0d289fe4864f232d888663a0834a0ac8ade92b9f8139fcb5e27f4bd320d8bd12c0cb023aa49ff29d81aa56f421f26a821e5178b6239f97ee2de8d626048a7e2ba98062f1829627f97fe7f1891a2a0819a897a1f139fc9aa087945e2d882d64808a76036895660182964178f1a0c582b25d549572bc8b6e39090ae0ab8e9e23688fa0c5a0ca3c78e4e4028956399421f26a8eae0878d62516421f3ab89aa0b58b620878b7a2ba8d6260097fa40a90560a5961a8658d7e8758f3e4338f225eb88723918eaa39f8e9e3898e125d44f232d8955a3898f225d461d77f1819a34183a65b9884e94788b15feceae805a1d634197fa5b99fc6865a28394797eb19e88b1087cb620b58eae26a821e35897ea8a0980203682964178f1a0c582b25d4421f3ab89aa35891fe5faa2822bc8e4242b821e0df82ca3a788fa5fe8d5635da05a274a0ca59a9b4a249857636ca005869d55a39d8e3633c9f952bace422ba548f869839a907948d5e8c0da03597a25bda132578583b29f8a7660e63772dba375897e516033a52657349ff41582d627f96ea3c5884e29f81aa2f1a51689295cd586ca7e29497f911dc88a1b3a25e586847601d81158ddce42556628329f8a765fa554b2c69549857cb363938e4a8f69f95788e33e88a49ab0fb89a970ecdb27e559db2948f168dd55bf24589f93c5ca527e249ab0d68bee3c58d6240b8d6e6728e2638d8d5635d89aa528949a5068efa0fd928229f86ae0a599d641a82ae3c0838e05789da273822685b819a676948d26acf163588e8e35d8d5640b8e260d699ca3ab91325258c0a0fd8e4e26a887e22c882e850a4f2120a3ce18e9c3a2ce8b42331838e49c8cf20aba4b667549ab3ab8f1635883f649f835a3a38d5640b91323028e4e6729496389944e26a946e41fcb7a94a49ab21c8e460b98bc644c8a7641f8ae24b999d65229056)) (q (ReplayFast.packedGroup 6 0xd383da3ab93968b0838a514e28a01fa2194dfe1ee2fd536b4bc937d4cad36a3e593952a5ca9685443df2dd83de3d6521b4868e9d4bccd62465d3964e68bfe3ab9391464cc6e39a512f15e888215f477f1df9c8675d8772757477f1df9c821d99c891dfc7621df9d65431d0c644ad5d603880d64da50c791f946542ec58635e4f83157849a0308b49109e13610947831e09d4e7489c0d1e0c78217e861e74447836fd85ee6fc475b75284a674647531d687521e0877a1d19ccd1d6cf8242e9e161d69dd942ec74a1df9de53e0dc92726874e72847831d49cc61d59ce51d4c7821dd87527c84ef3009801a04443c391380aa0f081dd06dc1361eb81b63bc8f81423cc5e109440b1e38409422c4aa109400b117800a101506340b8e8e69983f68ae887e10c900940acb666254ff32f28a6a85a4f7b064a2e93cac0aa8b9435f0d783bd3c8dc823bdc7227544ecf0f59fdd0adc2920ad4ec3352a1d22ad4e574d5a2224cc4e130fb839d37ac0360088195352cb7a2dd8ab5269c9a628a4d472519371307c01a053a53d2d1e31a089491314d852602b849d102c5623c999ba306840923fca4e4ca48e711495a90e9ce161c941bb0d38bea2c185722e481ba2cb83410bbc34a0b988560ea42c70f0834e0f6a2c28b183a50b0cc5a10088e63fc8f5d04fdcfe1629d31042c10a7fd85d1042c08a42540ff03f9de67c8875e7c340ff03f9e161ce9f4103fc7361d19dfd03dc3ee23080fe03d41070fb88c203fc6ea2d140f70fb88c222d83362138b7e0b181060428e2638d8e9a0bb8c463568d5634c8d3a0e780f60b8900a04f8d4603f82c23ab933a5d597425e4951629f83f30b991910b0c3ee23088b61928b7e0e780f604f82c60fc978a54393325dc963e5e6816229b8ad65d889126b68976258a25a5df8d8206a9c7504fc3ee8b082ea0b08d2903dc0f6096a35503fc3ee230810a38f8b7e3a682ee3118d3a0e78b9a34c8d563568c3638d810622d83360fc82e204f900a778838a8d58dd637383560ae80fe3c88ab67d99f2e1cd9f490cdc88a21f89f904fc3ee0bb8d563568b7e0428e9a3118d3a0e7806e065813e0e180262308e3e2e68d3204188b6902900a7788d4637586ce04689126b6897640a42ef0428e9a38f8e3638981060fb88b62308b7e0b183f23be8c3e3939ada3328ca233d8caa33c8ec2172a2427e78d7a1bf818e27689ce2228892220a25a0e78726033811a0bb83360ab837a23f9de237590292cfc7068b548ff23f978a543973a4cc979a5d8977e2ae82e63918b5629ea18d23fceae3bd410b0418b7e0fc8e9e39b8e6a3a18e8a3938c6e3be41070fb88b62308b7e041902e3a78e6e39a8bbe3a18e8a3938b1e31b8f22347838a3de810a17286fe224a0ca3ca91c9041c3ee22d8b7e38d81060a88336914a0bd041ce9a38f8e260fb88b623082c60fc900a3078c363118d5a3558d3234e810623f8f222cf9fe25a8985260d986a602979669797d5041c3ee2308b7e0e7851222d82c60fc8912042810e6b686fe041888a395439f0cc833e0b08b2e2ce82ee93f410721386920fb810625d80fe04289622869fd21bf83860e2888a22482ae0578dea0e78e1235282e65f397be41697c50e7d66a59592f20b9839d244c3ee2ca8b368828b1e86782c22444b3f3a683ee23088b63b38e3e38982c60fc8f226b68b2a2cd8b3e8828b1e86782ae817a34203d837a2a9a3366d299d65a64f232df8d221b3851e87a8d45307c3ee22d8e9a4028e3e38988c22df82c60fc8f223939ada33d8cf23b085ca8909f9e35e86fe192888a2248c1e3954ec330f83ee0e2a3562ec8ba60d582ba0bba27d307cca230f818e27689ce2888c1e2ec8ba60d4956289f4c1f37a83860ab8c1d395cec25a84deb54a8dea5374c1f40a97e20348c1e4bc8e564b4502b64c99362f040d329480d1402c35a63fa2f93c8ce3e38d83ee2308f7a3c84ff728b92e53dee5328fc4f233c88e9a30283ee22d80363de8f2a0d6a2fa220a2293decbea8f04f2b47f88b62308d461b286ce4658e5645e4f234728c093bdd33a5e48a7e6754ec3602960a5e597d639ec8361c184127764deb37a94bd307d73e5e3a1da30787fd395c41220d9cfd384d7525eb95ca10487c673e4d4b35294be0e792d1352cdea0e79336352934937ad5125488d4b10488361f19de90e7c34a0e78f2e3cd8ce23bf87fe85b9855351c9fa2294b470fb88c24b886da6ba88b63a68d6237f9ada7f88b462ca8b3688282c28648d2a8be88a534ac34e8baa1be0ef4cff3938e4a3138c0a33f4c7734f8d3620b4c532df8e6d2e6c0768fc405f01d8c7611140576c380566be80666d14057015805e7274b9776f9df612f9d892e4cd4615d4b0b0f69d312c1c34e0f599692b6ca7a2b6462b29d8629281ca6a87e89990e9e0028ba82ca7e143a30e983a22c18b0a2e48b9628190c63aa48f741588f52e1c7761de87467299e4e10c9e392bfc9422394afb16ea05927fdcd2737877a72549fb2df82f2) (ReplayFast.packedGroup 6 0x3a54a391b8391523e05e0e44af72bd937f161a05d04fc13e4df948e16a859274c548f6c8858e6c6548b161a0594dfc13e4df9d2541cd072337537f6c7859e752413f890948a4df858e04f548b8909d2673b85a274c544f87da2c14d4c64292e4fcb2dea199228cb7a394a245072c1ca22849b724589963f289b54d2ce263a751e37dc8829401cd1e519436b0daa14d3dece2e29aa1f92c1c0da9314aeb0aca2851fdcb065f381c65488aea4d283f60cd97ae0d280f65138bfe5f5973e1fd8e262b7884e22d47f70fda36a3a78ba22ed8bbe1fda05e4d4a0c52c1caea4d283f60cd90ae390a10e2bc973e31fa36a1c8844a8314aeb2ba8bfe5f54aeb5f78b0621381c654880f651382d63de97ae229834a8708f3280590063c690563fc97be52297b22ba91e25f3a4f64b9548b2d88a76036829685f97cd478e19619e9fc53dec0f65138b625f78b0607195220b5835a2208e8e5b681a63418f368059026415a30a3fc97c65ef88ca7e383864028ac67dc4b0b2c286292c1c1c654880f65138bfe5f58b0623288b52c1cbfe5f597de071952203d944e0b597be3fc9056805a1c234197ae5b6835a7f0902e31e8c7635e41c707182270f688b5071cbfe5f580f65138f7a5ef8b064d28ff241a8f0229a83da478a2c28ba815e01f81c659581768149fde06682262c2c69223041c78b0a2ea01f8b063de88925b688865eb858614e81c65228b092c1c8925b688865eb83da2c181ba595973e14e88362c24f7b22496da22197ae3de965614e83da8ba817a15c9d32522c8365cf546f2188d8e3a08ea9519cb7a2624a0f2838dbd50ad42a2178862530542b52c88765734c8b322a46d2bfcc5a2bf539b3068461002cc9e34b860600249632cc8b1a2d08b2689f851e2588d214e5d39676584ca6b8539710384e26b843d30f49fdd4e4c45e8dc8cd14dfdd26752859673c52732f992714daca5a0a553538cf9f723878bc14d0e33e2f0532f80b8d3e3b4857d4cad4fe23795094c2cac61cb52f37df8bc11fecc66933479b1fe85fe1e696d1282c3b6282512b2ff96210d0c35a20583412f4c9f62d78bca4df495b329a27e2568b6e242487b3488e527e843bf097823a0ef48032db92190ccc3325b8887e22a833744a9a610ccc87a22a884e4bc96d6223833653c972a50a834a3a0930a1b796222f49d5e8ee8f2e3f088025b183321cea0d673f530b22a92f25b5833650a887a4c296222f496225618e3e5b1843e1f4a4d54c2d5864bc96d622394f222a833650a82d65ca8e820d2887a21386e64c380d68ee8f2e3cc8e423f08f1a5b1971a2d68d0d4bcc7e621e87862298e4238d96c61c987064bc95861f19f0220d962203da2c21b9942a53ba2ea4c3818a03581126a852f321e96c61c187e61e18e361c986de58888367c087ca03d94294bac0d62d69fb68ee529f0aba2c149dc17a0e25197221888e1cc503b13684c27634e1b3288d323be4c5379a84aa78249ff27f903a9274b1f1de9dd521ed6c622a8e6a38696221b786e6561930e465887a4a7942a0cd8c525b58b1e1f180ce01792764b2c74e03f529f1f480d649d874e6af805e03f52777c39aa21de805e775487b5b188aa21e877d465d6c64658e1a1719621386ce6a5b185863868fc6465d19649d929e21e87571d587421db9dd91d5ddea1d59f014a7c33273452775b1919673980fe21ec87a0d85197413903a7d04fc7145a069386c83640b96e12f4c8365b1487b5b18e163868e6e2de96f2314942a39a8c3a30b8bd221e851610f86ea3484bd322a87d21f295865b586f21b7851e21f930e588a1465b8487b3868e1621e971a314942a0ac8e6e2de96f239a8c3a30b89fe0a782ce01c8bd256186f24c380da6af9a521de9aad2f4c4a239b8b7a37f8d210d8c29e7dc887e1cb433322a8bd250a83320d8a20a5b59ada1f1851e5614bd322a884e1f487ca56196d61b7888e21f962253c972a5b888363a0834a8709c863cb8fc22f448eb0128c562508ad223a9072336480717b8d9511dd32e2ff93924e6847649d8eae041939511dc30e2018fc68a2847544ac35a3a3902e38d9f72402882911dc4760d68bfe4e4939a3ab93963a3902e3538d6638d9f723fbc82a44b88313f1c80611d939a2ff93923ab9396358835a40ba24e3598e360b8980d201cfc611d887e20182ae0d68e8e53392f240ba24e20b8e3e64b8f728d24807201905e3c682d62ff93922d8830e11d831a1f492ca21f8e8e533a1321b7835a93c882d201d36a2ff9392394939a2f2a16a3ab8a5a4ca447f224a42111dd1963fb932e4d48f9a201888a1b6939a22f847e49d84764b2912a04883da1f4929e2199ab111fce520bc8b7e314a2021f087ba810a0be11f801e046833911dcf9a3948d1611d48073fb88063f1cc124a748074c2932e4d492ea4e68e82217834a2018fc623ba3ba04192754bacd664ba4fef03d9352519929e4e69342215834a49d82da4cb87ca1c18e461e78fb223b8fed519d39a5198bfe4e45467))) (q (q (ReplayFast.packedGroup 6 0x3ab8bfe224831d1c5c7164f480da55d471703580de509438303d81c28b082be514a2e90cccd625ae42bf7309769070c1c20f988920af831f0cc88c10bfca322458aba2f388de3b590362c38fea3ff902626d42bf0f99fe5070c3e623082be1bc86e607042bf0f9888e22496de3ab9aea1fd429b69584ba76341c307088920688c32008916e1108892221919e00e8c4a4658e7a46641c3513834e0f981c2007838280041c31e18892070848e0d388860f98bea0bf95728b0a15a0af843a8baa002435906e0a683be1c5a0d231b9aea35e42ff8b0834e07083e60afa15a10e8ef63a08e462f68786224888621381a20aba28a1c882fe15c81ce3bf956e50796c25ae96be1f382da2ae8bce2d689968ba815e0c787a27fa431f21389ba0c74eff20d87067769ea26cd858a0ef9ed53bdc88622481a21e1958e5baa2c25b3a2ea1c888361c1841201f843a7764ecf148963a14d43c70d98e8e22183c620b968e8b74e7f3908e9d38bc4aa7b84adb0b687063f741cf0738ecd0f4c2ea0f449b780780ce26d480339088010eac2d60698ada0ea40f32d588de28c891603c41a32ff81a1321c9762ad41a303d81a106fc1be2884c7374784de73a48bf22288bd23dc1aa39f8f1623d4a433938ce639d499b22284291ffc7fe7b79e5a1299df11ffc7fe77284b676547ff12a84ce79147c78958e091e7c3f623044f70b6a521049c7ca04941a3068816e119d0ae3908e6a2338c7220041a3068878623088b613d846638b87c61e78eae59087ca1ffa3de22987063bda2c11ffc7860cd479f1e19646595833659187ca1e1879e8f747c738b81a21e188921b38882154a3de1f38fb62d88eae5378126590446713d88b606887865a9941258f96a21f2966a119912a22096661e7c7063c84467504966a1f282da391884e1e18d86119879e1c183365994467504884e3ec8fae11990c23aa8e8259999ca221a2267e094d913dc8b623081a26ba86f61b692e2154a03e39084f65a9941258f92ee44a96960b687ce0358a4241944f738985521e184f650693fa4ff925e39184521f1899a4eb88860e994068d6870653b848e79444f715484f65879fee2f1a0f913dc2da15484f603592f611d92da94882b21ff8fa913dc55211487ce1e184f5290d0ca32144f768e98ee74541a3290918213d965a3ab87f65da816e50081a2532962a23088b68fd92e2221855280f83a61f48ecb7549a227574a4313d81a230494e24eb8eae537a3763e6a42a531816e53594d24a297a22908a769104b0b30e8e5a1cb87b913dc1a25b69651068c1a25a9941259482d6394a3765a5816e5ed966622d88c2222833258f8a4238f8e363b296a236184f63bf88a21bc8b0a59e4eff5a89696504963e0ac85521f49f3e73494ee3bf8b7a3868e753bfc552504967a8ca80e26ab4ecb5a988660b5a3f66ba85524bb87d24ba44f78dd816e50496965a997b622d888a2908e3638f963e0ac88c20cc8e5236184f62de88a239d855210f87d23869de282f9cd913dd4120b5967a13d8b0b4bb81a63418adb8068ad913dd67a5a5941258f82b21a4816e88986f215487d20388cce0c78eca3c796863db818685684f60e4a0121d194ee8ca9aa1290c8c24b888c25ed8e525568e6a8138e9e2de8c6e3368bbe3a187be9188385068d64e0688a428dd969d290c1a2290a3763e6816e50396765ed96628708f363bf8f726ba961e11d81a62c24a438dd969e3ab9699068cace05b81a22908e2f5068eae5054a4322d888a21397b68f7834a0b592e628b8e2e389955a39a8b1a2de90023ab967e2968a425a29692355a186801500340096a938bcade5908eae59141a33e68ace05b97b62f18f722309aea8fd92e21548e2658b93fa501940a49781a238b562f2f18ace0b5965e0879fee0ac962e4b6963229d8f755edc87e22d564f59691823ab87f65da816e59383365ed576b2db97695edd65a0e58eae1fd8ace05ba48d281cbca2814aff0148afd5ecc02e00e830a8ff422b036891606b8a4a08aa09e28057af79784d678f4ce340e9a6d1ffcce21ff566f7909c361809e85435caca2af8bb280042cb2db90ae3908af23998c7284782ca8484fb753896465958fb6435966d049c87239182da3a0870604957a72209a655e8c2ae0ac8af253557932d897870b6a4bd5dad0ae3908c7e81150d7672816e0cd499b435a292266573f698a2c2229571b1b6a35d34ac34e8ba8d2a01f83855c5ca6a88756f769883862ef835271e8e9d5b8c2d28a656db30494d92dace8e35890622da41270d281255b4cbca2fd566b0ab82b22bc9695595c2ae0ac8af25a741270499ab5588c93691d9d9d586c09a25080e641e8cdd575cd3237d8d7917dc6468ad43c301b825a04e85f619483c2865819556fc06682e5567161a071102c2921024e2b16185110f0c64a0f04cdb1429565319cc6625084e21fe8f4e3d5a10a4108e2a3068cd9105cdfe10555633269391548d52273b85ae74c5523167859a73f54b3336907a) (ReplayFast.packedGroup 6 0x3128c3e30c8ed606b8d623db41af39e8a0206b89aa2fb8fb63118c4a30f8c323588f1d06bcfb60bc81ae06a8222358916106bc02e3b580363ed81de2fb8c463128c3e30c98ca7c581ae3be8d621fd41af1e4802e3b580363ed81de06b8e7a3588bee3118c4a30f8c323be925221c8882701479300b8ed600d8fb607798ca7c58022312803a451894e6ff87921ca9bf9253c02e3b5803607798c60bc8bd64598e462538a9e45389162d78b0e40d9026415a3522e08ae1253d1660bc8c4630f916236d894d06bc2f23ed802e3b580360778e7a06b98ca8f641af06a81ad3edc31a39e4a032808e7a3b582f22358ac200d802e881a3da077910a26a997d280ce7a2358ac28818a013c8cd168364a0300b8ed600d81de0bc8e7a0088f220458fb6280914e03698768f64fb73b5802200b811639e82f22948bee26a914e0368d6245982f23118c3e36d8ab24588d826b94f2339e8bee3118c4a30f8c322a78f2226a8f1d3c8ce7a2a7802e3b5803607782f22808ef72fb8f212a7ca9e5924ccf0678bee3118c4a30f8c323334ed71c78e7b0678c4a30c8bee3118c3e3588ccf3be91fd2ddccce8294a0365fa3d9088cc463128c3e30c822123dc2d64ba48f37ae9e921689db106bc1ae44f48bf0b3a2c1071cc12071475307c82f2311803630f802e023889206b8d8e37181e21278fb9067c03a1f98c4a1cb82f22ff80f622f8b76008819e4718ade2b382ce03d8bfe44982b22d688be07c82f200d802e8b081de457834a21981aa2ba9bea1cd9bed067c2f22ff80f622f8b760bc88be03d88ce008803a42b82ce1d491222d48bc6067a2c244247532d888be03d803a00888ce42b82ce0bc8a523a087528b0915a0d2886693082d606a88f27e28a0241588f51d4cb622948bc60678e7a95287524d24e7b8b091411d4ca529528e2600e87e6312872e929a2421d44b771f988ce0088c4a00e91364938a521cb91ce2dd90ae95282ce38987523a7a24292948bf22f8fa644149f34158bd922fcfde22f8fa6437808e43989f21b6a30127ccfa62ff8fb522fced62ff82f23118c4a30f8c3222f8e7a3fa89f23fd92223588ef53fdcbce2b749f339182d6219834a3a08bd62b78aba2d6a1c23cb8f323cf901640490ce27c8ea939ecbfe3fa91dd22fce7a3b58fde2ff8fea43f91ae1b588bd3fac2d6219834a0e58bfe0bc8c463128c3e30c8b62833a0164158bda3be88f539eced60b588660d28bfe3118c4a30f8c320fd90fe3be8e793b5cfde03d90da44386d6484910a3b58fea4454ed721680f62ff91260d282e62338ed642b92e64484feb222a2bd072c3e60724fdf3f78c3e31185d637180360bc80f600b8fea07b83f63638fea31187e600d85d61609d42703853a06ca2ee44e86e67534feb0f9834e233803a42ba0013f7cfea3f790dd3facbfe43f80f643688620d28eae0b58e793f7cc1203d90da21882f243b8e4651b90c23eb8ada43a4fbb7119c521e39c293edcc463128c3e30c8f6f3be91013c8cc463128c3e30c8f1f3be91613c5cefa4724b1f03f8f162c787553c5c0fe1d987553bfc03600b83e20ba847e07883c92c0c8ce42b9159280cf3e4338f364098d822198b022804ef73be92493b5c2f2293920a44c4c1723390ae49048f723390ae23d9226305921d23dc8ce42b88d623d8e7a35881864908ff62784e7b23390ae4408476305d20a4b948f70bc803600b81f229481aa23d80120778296702920e2a792412f6ca365b44aa32a896492ddc8ce42b92452b7c8ce42b923d0c6ce8e2fa836682c42f3730922e46f831a476923a3bd91562dd82f2813911e3898c1647c834a2198ade2f64c178988b773bd8c163b5831a4768e522dd92323c591f221f94ce1f08e7a3bf4f170c691da3c58b165568e26730922e3948b7648c8ef64558c1648e91be0d288662b783ee4474f17730922e0c691da3948b7648c8b523bd91563b5923a46f88ce312803a7c5911e0aca3da47c872e0d288668a19f0a2b74b772f88b768ff4eff43e9156004a24e1728de939ecc3e00b86d639e4ef70c68c124764c177f9923248e8c163ab92353b5dcc203da535017c51a017431b0c68bdb2ff92310c6d23a73091be0c680f6447431b48b8b522fb82b20b687ca0c68f1a4178bda3ab920a48d4e7b1bc84950f1c3e60f14d9f3128c323118d9b30f8ef9305c8ce008803a30c90ae041a3f60b391be11196f52f6d22e0a592312d1cb462fd49bb8c6862926dcd9a3058d9d265c60e5ba495b7139c1a1369a2d1fec64284047a31db87f90e0ce160e9a0420be803a7ea431f22c88c209083b2198a485023c3da02341c33ab96dd023c1c22af8bea2db8e422bc90ae233808e3a78c7e2efa0ca3938e662568cf2814927688541c32ff838222481c25c9971e2d488920e0972e22387f639191b222196e6213834e8b0838a0ab8fba5b2942e0b69189070c8920c797222248bfe5ca81c24c58a7e5b38bc62d4889222396de2fd905e3c680f68b094320ab82da4b7431f)) (q (ReplayFast.packedGroup 6 0x36296121be8e0237f92d666a8bfa2628a4a29495d9013c06200099721288506142988266c804e3178c964238f564108fe5016cea601699a10f3c00265c8bb22eb8baa2c98b2e191864218f99b628a98d266883ce20b86d6153870e115952d1c3cea6909454f2ec8bae000997218f882e668999a2b18aca1fa872e6644457000997219199b618f8ea666840e724d894225199a627599a9026c04e01884ce1068f523b8800265c8cd602699b60d998d1026c09a08080e5113c37e63e432b01e8abe87f400300080631d79999016c8aa6444003644805a018878e6648ac61e18aca1cc999a1f98f4e3f4800266285a220e400322a8001018d9120ca98aa0168f4e3ef8f42158800212a87d60df98fa0c498822c798d2028845617a80610cac44e0578bb22af8aca0e3838a01c832a0b340fb01c8ac22af8aca0b3959258a832a03ea491113c00212a844e644815e103999a16b88aa174a3bd018c8aa662405b01684aa2af870d000c4aa1138abe2ca8b2e1f0854e0008f5e3d180621c3cc6a669a09a62a99ea16b9999018c0023d78f462ca8b2e11387c2153805b422800f018805a63e98aa0df9911000cb2a2cb844e1f0854e668879612a8abe0038f263d0800285c846266c8c06422806a01399a625c9881000c4aa2af8002027908a423988231a99b225c99a5153c73a8cf9991003d99a66887962ca8b2e11387c212a8bb22eb8ac62b2875e20b873266487ea153870e00393992c7c06e2b08aca04ea4d12c3d9020c4988d2c0cb129114adf327a38e2b3cf6a3654aa33098c2a36e4a9f29d8a7e6084a972af8bc1280c02e00d81d927fcb566a649f327c8a6e299936d27cd36229f981d1d5c9fe101904e726876e73940ff27c875603f49f700a803207649f34b28b1d205c5ca0e3440727f904e1d78766728413334b860604ca3828258405204c81620443a314183a1270dbb26e849bf06789be27c8a9a23588d200d802e27081da37c8a29270c9c246b89f228b88ce42b91aa26f819e2a391a22a191a6237929e40649f327d89f226f88ce35891a642b964a46a91a223783f675f49f726f89c246b8d624698a5a59291a127cd0e627c89be27091ae2338d6242b964a46991aa4688a6a55349f30f686b1270c9be2a5819d26fcbfe36791b10f5d796104960906dc61206d41bb0f581b90b0c0520b0499b04e8c1d03ccbce03c49872f297151bbcaca1bb494f00d8ebd1e8c4da1e8491708ca489240cc6256f46b323586b1238da4606745c317091e522fc15a92a48af05689c1227cbca26f478349aa4b51d4e47a24046ef2cba39d1ace512067464f32b850e266997917dce4e32b9ad90f7c4821f043c73a486b103ac31203a43a302b85f5021c08682689de8bda2150d9c676786431b0c683667ee84ea1399a750d9c31a69a9e3e13b9e5d0c6c31a0d984ba12f9ab90d9c31a6a384ca7b8431b12d84c61309a9d0bfc31a0bf8b9612d84c6773431b0c697ae13384de792431b7629d8613a9d990bfc4a612c8e2d0bcca364e3429749b927a5278a6e51e422310f843a30aa129077c66a83d41b30c0a48106bcb7e0f8a1e9067cbfe06b81b24578ade2b3819e47e82f200d802e8f691c603d912694d82b28ae81de43f81aa63041b30f7819e06b8bea8f691f906bc2f23118c3e06b829606c82220bf831a0e8836637183c60f58f610f1c36630f802e12783d62f28a362a892162d7836646d8c4600d8bd22fd9056407a2a20668612187878274386ee15e43a32fb8c463128c3e30c97d10c6c19e48042ff0bc81ae0a581b2088819e0e88bee2f588ce3118c4a30f8c323be91fe2a886fa0f990ae47a91f62d7831a3638ea246796e20bf43a30a583c606c43672279671088d22a06791ee0d982f23118c3e8d38dc64698d8e0d983e6221a34e3d89d7a469886e47541b306b8bee3118c4a30f8c320e881b23be922506cc2960e882f23bd819e08891fe4948a3606c91b222088ad0e8c29606b819e0bc83a2193914a4598d8e107913d193c2f206781ae0a58aa24818aa219391ea48581b25e991a1193cbd62458b5e41891ee4808bda06c9056467a016193911a0b59a66213888a83391d22e38e4640d43a32a8906247b91ea0c6cb5e27d901e27c429706b831a1d4802e00d81de0e88bee06782f223388d222f8aa62de8d1226180ce22f829623891490a5c8ce42b8296238c02200d8c328f68d66112a21a38098a6068429729491ee47d829641a8f0288d8162359918522fc8ce42b8a5259288be06a9c7263aa3da47b91f623791e922fc8ce454914a2c0914e2379a068f647530bc83a22fb8c463128c3e30c875206a8f1d1d4cbee2ab802e00d81de0bc83a2294819e3118c4a30f8c3263a8efa8f691fd0c6c1ae0c688ce42b802200e88be06792023338bea0e88c4a00e9f161cc91d22fa9f161d48efd1e4cb7a26143a343d82221e4910106cc1b2363887623883a11e4c2f206790f228d88ce42b8476008803640b8e26886a50a67541af2fb8c46) (ReplayFast.packedGroup 4 0x938404f3288129003c9420b04003103800265c8062666804e66285a2133805a32b800e3d38f463ef8f8e02686b617580e663485fa66d812b2b18ac231ba251039ccae2af9616840878614387d6620830e0c498fa644837e174816d026d91266280e663480ba02685d619d86ba37699b5039c1f207e820208298aa62099aa01b80ae143a3a9026ccae125849e143878662087d6083831211398a9003c04e66284ce66685a2018800e106405b00399120009972016988202b804e66284ce018999a16899b231783fe3d48eee2b08abe2b2809a01e832a25aa14a826803e66a89b262a812a0858169026c05a620804e662999a16899b210399a602685d2068409b000997202b804e66284ce018999a1688c5e0ff8f4e3ef806e095837e63e809a24d81160c387e1026c04e66284ce018999a1688c5e0ff8f523fe800265c8ac62b0a4e624099b666f8cba895405b66c804e66284ce66685a21038abe0338536154809a03985d1013c06200099722b18ac201399b632e83a26208d323138c6e31e8c7e66c99be31999a5013cd7e00099722ea8b262ca8b120138a2a8378e75013c05a01383ce00099722ca8b12115842a32b8e75115c3ce2c98b1262084da57f958e))))) (ReplayFast.packedGroup 0 0xc002665409b01ea149018cc6e37e8d21016c5ee))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(1,14317174956040),(2,5378642594998538279),(3,3699591022661129),(4,14109127228945),(16,14317711826952),(19,62771923),(21,13491068016645),(22,20218437193225),(23,61164169),(24,16042563047592),(33,8177094602594952),(35,50150958),(38,28507736713),(47,32130567823),(52,8458432382542353),(58,2436269262683152583684),(59,9293627408785417),(60,4088545417140809),(61,153),(62,1949415372198354376744),(63,32795871285),(65,123545),(66,1765020941522570649228),(72,13766483845257),(73,2290928897293041177),(76,2001149307240847881),(79,23666966573),(82,6133165420781190),(84,14315832778760),(89,4829407945452687876),(92,14388450632333),(103,105667),(104,88108),(107,41759368),(108,6697837124992658),(109,2002345645007969798),(110,12805221465745),(111,2198916836733842170500),(112,6415528101178414),(113,32253993014),(114,24607800977),(115,27824827537),(116,7296520127323780),(119,32126883471),(121,14179607584911),(122,25550476442),(135,2092913033848825864),(136,12804953034917),(137,97439),(138,1984368424414622225),(139,2291915846417923609),(146,8460290924813961),(165,4331350980835713560),(166,2996169743511343652),(168,32530851479),(169,31590016667),(170,12252775786643),(173,9714466960714244),(174,13352152929414),(175,123605),(177,50953375),(178,33080847042),(183,1922070432198116286472),(184,8528661293389968),(187,19661703626254),(188,2217325329197302061584),(190,8672011197443750),(191,15966584522793),(198,15966584508457),(199,12117616694409),(204,16584767727662),(205,49114272),(208,4006598337808128171),(215,11016496293518),(216,32530851477),(217,32122162831),(218,16861418317467),(224,4421776471482787494),(230,27295046827),(231,4511213359156245128),(232,32124522121),(233,32932195507),(234,1043558275920834343441),(238,3446882592060413062),(239,6238580965450381),(240,3194717643629992585),(241,32812922551),(242,13078217174158),(244,41759374),(245,4331348501553240613),(247,8671255282409110),(252,1750392832942435871),(256,20217631100425),(257,16789602859573),(258,3588920376148969138697),(261,16111683855020),(262,10277415978813956),(263,63272623),(264,10280714513697293),(265,1025597568283200200196),(266,15828877659785),(268,32931145365),(278,10351222040580135),(279,10351220965264902),(280,10351222039006726),(281,213),(285,28491950096),(287,32392429727),(289,8139638313653380),(317,10915890115400217),(324,23801711241),(335,32936921749),(336,8142874722520726),(337,16103756617357),(338,16172475043465),(340,23129511976),(341,10492234943714826),(343,26757124263),(344,199463),(368,31319214733),(375,2272956331814239162006),(380,969752721797568008708),(381,60640921),(392,25010198699),(394,4903334301642531342),(403,31322885769),(428,14319869312144),(431,2021521471400058893),(443,28368793254),(450,10774259677816338),(452,15348108705837),(453,3609013347925107209),(455,53835409),(456,25012299413),(468,7473476685619369),(469,32792193077),(470,6203878411358757),(479,32791144501),(480,4330717387260207640),(484,15969948371080),(486,3357093644141876775),(487,90257),(488,20081805642249),(491,20493313791503),(492,25549431974),(493,27555080325),(497,2264094128876231427248),(509,32260022326),(510,15829280312975),(511,7330466345558057),(512,59878082),(513,3377775690885187002919),(516,7825388855981739),(517,23801967764),(520,25550480554),(521,16105367230107),(527,60137673),(542,581386830296207356271087766),(550,25146769038),(551,3418735600738828),(552,52784809),(555,27291900075),(559,27702433451),(562,7223873141223953),(568,32263462030),(569,4041142845100285479),(570,2111386003336866313),(571,219935),(572,3753199043803634218),(573,785105595571998831121),(574,109261),(575,3716040420875331600),(577,4187376536704606377),(578,15696547383940),(579,12885122301066798),(580,4187445390393037476),(581,11978432912009),(584,13839362495620),(588,32928516740),(594,7516303142908893722),(595,27553502854),(596,97433),(597,4006598269088651418),(598,3752774903435121166),(600,8460291593298569),(603,22860613667),(604,31328406153),(608,15970888681608),(609,3418182885061137),(611,25145463962),(613,3356808877075887147),(614,12117891686027),(617,16386830994574),(618,14112633700895),(619,16108059989642),(621,12886153900104750),(622,6362500580910572046),(623,51207214),(624,2254039801739206746124),(634,32390859912),(636,4042416641282449992),(637,11978433962127),(638,6556892674998425),(639,11970670339856969),(640,13423693340815),(641,1750498178957590033),(642,2309849608791141465743),(643,16524807330959),(646,16383207118022),(647,14321487285390),(648,16383207117966),(649,16383207115918),(650,16383071587470),(654,7895474917122637),(656,63295192),(674,14252498297486),(677,17209721459866),(679,4330647011117537297),(680,32275024558),(691,5318195852086909998),(693,4087239075467788),(694,5588619562386745881),(695,1035021001272032513551),(696,24202299085329),(697,32935873173),(698,813190148403008123929),(699,7614489052653700),(700,109204),(701,16796194261549),(702,44911236),(703,22279223282185),(704,33611420826),(705,4903334301642531340),(706,8140671665646738),(707,7434091262669337),(711,28357499529),(719,3753263213695494701),(721,896327513966534466572),(730,8531204989873324),(732,59085472),(733,3027304756852862243336),(737,1681830089650018995237),(740,17273598859435),(742,30648126089),(758,24202298039885),(765,24202299093072),(767,225),(768,59089056),(770,32944803010),(772,93855),(773,32263430228),(776,7083676930625537058),(788,3752846776486359593),(793,4123796354124297),(796,4185192351450550822),(797,31591069338),(801,4331669022240219273),(802,32927468181),(803,28507736741),(822,8460291593560743),(823,24754071572520),(824,2996169743513440806),(830,8530729728574633),(831,33215075522),(832,8531210907521730),(833,10071464107322385),(834,16661581497513),(835,389390747736080220227266423816),(842,7189453172714640),(848,16447756654218),(849,2217217242807318880265),(850,16521854556304),(870,8530729063515761),(872,8531211577296047),(879,32275012782),(880,16448965138058),(884,4331669022240743561),(890,14044990873741),(900,8810963592098440),(902,8531073333051505),(904,17212950832818),(906,23799861805),(908,48846477),(917,4041782085629797904),(922,125160),(927,128213),(938,13449173917031486),(944,2217796524988496421000),(945,7081983121665035268),(946,12254120538165),(947,3284824958128164998),(948,8811376984807051),(950,15240887951174664),(953,16524813884583),(954,20279910230056),(955,207629),(956,11565311006345),(958,8530729333014641),(960,221969),(961,7732335187937758230),(963,203541),(965,2236387737540340319796),(966,215833),(968,63263349),(970,7259957204163209),(974,8177645703238280),(975,221983),(977,201509),(978,32139219112),(982,59093152),(984,25146769567),(986,188199),(988,63270575),(989,1750639123141246489),(990,896327513761860304401),(991,32805857988),(992,2273100658525699920039),(993,217903),(997,64611017),(998,63279799),(999,203571),(1000,14252497773196),(1001,99985),(1003,215863),(1007,204601),(1008,213819),(1009,31319218341),(1010,31191304328),(1016,4293623424367744527),(1019,4511845644917355658),(1020,24202295128593),(1025,14320680915592),(1026,17205553882272),(1030,6677218756628),(1032,2093088959743933977),(1034,9856648229432337),(1035,125115),(1036,1071499419523528271884),(1038,5851883828957705),(1039,199535),(1041,2309344500429298928772),(1042,208769),(1044,7328538151643656),(1046,6677218499084),(1052,22348889886760),(1053,203625),(1054,185097),(1055,64605897),(1056,32543986370),(1057,13356179985540),(1060,4186954939486259333),(1061,44124804),(1062,46485669),(1063,1996074744839839223940),(1064,33213237442),(1065,1750639125022396953),(1066,8495405637407428),(1067,109252),(1068,14320680391304),(1069,8811376986659482),(1070,16524141238317),(1071,13081309175465),(1073,3826100923738925065),(1074,159513),(1077,55394456),(1099,16106038318730),(1114,21515281035),(1122,558052020690233587936276),(1123,63274153),(1124,125157),(1144,4512127327263077525),(1156,45956753),(1158,32809005250),(1180,8812476094559374),(1195,738988346639628114956),(1209,1750392832935080982),(1212,2310066203854308979853),(1218,28368791186),(1226,3826100226458150942),(1227,8811376980613291),(1231,6556819497172496),(1232,8811375905826458),(1236,6239131256561290),(1241,8458432946446417),(1242,24202297252425),(1247,43330093),(1252,1034912775655315754502),(1253,2143575159334315774473),(1267,125083),(1290,6555859303554600),(1299,26079998609),(1304,7472851218407561),(1305,15970888682632),(1311,1626381700530844226084),(1314,43321389),(1315,23128785036),(1320,15690632609932),(1321,16789606004789),(1324,496791068624949675822084),(1331,49114800),(1338,6556823548657215),(1339,28494080647),(1350,4401717386933198893),(1352,11704364718605),(1362,118983),(1364,32543984834),(1365,64039052),(1366,64073911),(1367,125171),(1368,2021313870263504390),(1369,51726893),(1370,17212542391450),(1381,3356599000677507629),(1397,16454610150060),(1414,1034911610443835118084),(1416,1959109050166869791292),(1417,48062639),(1421,7047339142091398),(1435,3176526907431739439),(1440,7332460547611784),(1443,46487183),(1469,22053726261),(1478,32395583136),(1487,13149893378196),(1505,9857678891561489),(1508,9858297366852113),(1514,7894105623395871),(1516,4439367833563511960),(1517,49114784),(1528,4330717391811289658),(1530,32124264079),(1541,7262026296771153),(1567,15348111329321),(1569,4367733624648847527),(1570,7858231926880297),(1575,4022990881609243150),(1577,15348108695597),(1581,16036111405223),(1583,7855743767434789),(1587,8210145443139237),(1589,4295285077714737711),(1591,90265),(1595,12530342776457),(1597,15346493843988),(1601,8811376984795789),(1607,4313617167179141768),(1611,45700749),(1614,12530342776463),(1618,15348110280749),(1629,4331880128457023117),(1630,31320526473),(1633,8385998717784711),(1635,32123213455),(1646,10351222039006729),(1648,16036109831814),(1650,109243),(1653,7984500744212),(1654,3418735867608593),(1676,14311925770760),(1686,4186036773160776233),(1688,49102996),(1692,7189451020506249),(1706,14311925769224),(1718,64606361),(1719,4512094344991283844),(1724,1921636923615767436297),(1740,12117487982637),(1741,6274522591290413),(1743,3356882414049760301),(1746,7330053753970733),(1760,54363835),(1905,3428939870628241453),(1912,16379169266741),(1918,64590505),(1928,3807630093420403338),(1954,16522659831949),(1957,8174891812573229),(1959,63261316),(1972,6274920389828629),(1977,115416),(1991,17209720673467),(2012,32528492181),(2014,30646815381),(2015,2310066203854309004941),(2019,17208109275802),(2020,32541082797),(2021,32541088450),(2022,64072388),(2025,25543124622),(2028,63274159),(2029,10103969626205192),(2031,16383207117454),(2032,13081845258906),(2033,27836912270),(2034,16383070527115),(2035,181077),(2036,26078940292),(2038,4151347050741060762),(2039,21516594318),(2040,60911257),(2041,115360),(2044,16593392079502),(2046,33611390603),(2047,6838367108799108),(2048,14590044352658),(2049,16383207119558),(2051,49903274),(2052,63530651),(2053,211743),(2056,12806297311397),(2057,25010984615),(2058,16861283309733),(2060,203557),(2061,32812401817),(2062,26486067365),(2063,45174949),(2064,32932193938),(2066,13351479479428),(2067,125079),(2068,13352958760068),(2069,50157197),(2070,45173380),(2071,45173397),(2072,16661581515970),(2073,199467),(2074,31317905573),(2075,33604335282),(2076,51730597),(2077,28506688165),(2078,25009673866),(2079,23399061130),(2080,30646815371),(2081,27432946341),(2082,46485157),(2083,8671259586045078),(2084,201515),(2086,55675533),(2088,16860746438821),(2090,18772907535374),(2091,32928518309),(2092,33612727962),(2093,10387092936347664),(2095,32932193941),(2096,13149490731179),(2098,33749059778),(2100,31599469722),(2101,32928516757),(2103,31319215759),(2104,32125832847),(2105,203559),(2106,51728549),(2107,44124717),(2108,44912805),(2111,5174429134292280346),(2112,15828877659791),(2113,44124813),(2116,8670227180917398),(2117,7367300252774537),(2118,5921439235773062),(2119,33081647817),(2121,8811376985584781),(2123,44911243),(2124,48062121),(2126,16731107871918),(2127,185137),(2128,16104159270543),(2131,32931145362),(2132,115408),(2133,4439684908055106198),(2134,27556656273),(2135,64854715),(2136,3754221038669468294),(2137,128229),(2141,32809535682),(2142,2198914543412146101777),(2144,7047339814490758),(2145,16524813914798),(2146,13081841052814),(2148,2309849608442834131588),(2149,31998188233),(2152,4151348977979720858),(2154,7047339143139972),(2155,8459533264451244),(2156,16039070225028),(2157,8389854532038313),(2159,7189451021032068),(2160,19670831480345),(2161,64086697),(2162,2143431396337335214212),(2163,16524812327084),(2166,38401764895),(2167,3753161511693201937),(2168,12112909062693),(2169,28389473530905),(2176,33080824473),(2177,28238771871),(2179,3826384948061870212),(2180,16383207118025),(2181,27432946308),(2182,16580758279300),(2183,1750639122602799633),(2186,6591733041797770),(2187,16103756617349),(2188,12185801661065),(2190,8812267649719962),(2191,8633253008848021),(2192,84621),(2194,49897129),(2195,49096844),(2198,7332601490144943),(2201,7469690121689220),(2202,7895344994361935),(2203,15420046226005),(2205,3753896878814827068),(2207,8213862748890262),(2210,28494080651),(2211,4330011915787986987),(2213,32677927084),(2215,3826312438790544980),(2217,12528164811287),(2218,16655259887259),(2219,25550480538),(2220,32931145349),(2222,49096849),(2223,49897617),(2224,81556),(2225,25543392915),(2226,65660595),(2227,48852147),(2228,45426833),(2230,22187944069),(2232,185125),(2234,81548),(2236,1792546166805637958788),(2238,49102988),(2239,29046950533),(2243,4041781529419995691),(2244,6132946891992628),(2245,3068228997557279244),(2247,6203733590430247),(2248,7297072978272909),(2249,16655125669525),(2251,8174891000975405),(2252,2253679091003568709677),(2253,8458432946422353),(2254,31326309001),(2255,55405747),(2256,1135567160955963372047497),(2257,8459597142613544),(2258,16523329626795),(2261,40183948),(2262,12254117392437),(2264,14321487269511),(2265,14934711012484),(2267,7258857692533897),(2269,109239),(2270,4330715180838440977),(2271,7258857692535430),(2272,10351839440555529),(2273,62771935),(2274,3356811769602137128),(2275,20218434833935),(2276,4367733418490417319),(2277,49897133),(2278,4402421487757457456),(2280,16035036089990),(2283,16448426692230),(2284,16523738585260),(2285,31317904009),(2286,19662107328025),(2289,12805221734029),(2290,29851489467),(2291,8667955000596118),(2292,15897598187146),(2293,5922471102452356),(2296,4330009848159958032),(2297,29175148210),(2298,3031986749650772495),(2299,14041896524423),(2300,30648126084),(2301,63263392),(2302,64045196),(2304,45432971),(2305,11978433175173),(2308,2217217242806245169680),(2309,2217218089432201048585),(2310,2217904611242115932302),(2314,123537),(2315,19661701529113),(2316,16383072373901),(2317,7894104549654047),(2318,32927468164),(2319,8178673131803272),(2322,8668436842228871),(2323,5921439236297348),(2325,16934164587686),(2326,4006810749039628455),(2327,2309632237054532589101),(2328,32529540757),(2329,6132957785692806),(2330,16868537623211),(2331,30645766805),(2332,115376),(2333,28507738309),(2341,2051487103507484191878),(2342,8141842048175758),(2344,32927468173),(2345,65874060),(2348,2309849608439075244077),(2350,6133578140294794),(2354,10103418794548232),(2362,14593667700875),(2363,23129574037),(2366,16383207119502),(2371,19662099984910),(2374,1182642945410409534152346),(2375,14252499100335),(2379,8178672192017032),(2381,28505354389),(2382,60935896),(2383,6204360818235524),(2386,4088064381053465)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28016,get4 s28016 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28016 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17286fd156c2da613855a5fc885a3918bfe6118b624624a4303d855a5fc984e219834a3a08bfe61194762d8a1c20b58f2e3cc8fc23c68fae29083f611d8d0e5ee8d0603580da57988a26064d0f15697f26138e462b6976d290cbfe611855a5fc834a613886651da1c23cc8f1a3cb8fc20b58b623a08a42612a42a8fd847657980d6341cd0e5db4a432ff98463ab984d156d21e341984e2ff98463d88a4211d8bfe611976e156984e8fd971a57996fe21d81a63db810651d4f6f2d882d61f480d67eda50d341d536221c8860b14a432ff9846613a42a3d8455b5db835a15683ee21f947629087d25798e8e20b902e22c918e91a4a432ff98460f695366138a4221d96fe1078f61290c55a21f99e6678835a3a3882e40b88b238f85b68d29fb2255455b0f6953615696fe5ee984e2ff984648782e60fb83f651d84765db902e34187ca38d8e3e3ab8f326128f1a3538a4240a8b7a606455b220835a7f08e8e0d683f640b882a38d82e10dac55a22088223a38e9e0da9fc13d8ceae61247331cc93e13d6c8be2044f578bf909106ccf6206c4b772d980e22dd45d322f8bc1154db3217485513d4c0764254f4f12c9e553d0c19e2f9a0b13afcebe3d085a21699bd93d0e3327be4ebf7859dd216a9b553a8d5aa5668a5a56748f323c8ebe1658ea13afcebe78242870fd82853c9c2562304f1f6a4859669e43ff31583fd17edec217e9c2d3bfdb0268583126e54a432908c4d014c0525864ef77ba9ba21679e8d3b8e13e1b04edf69f9ec23b5c05a78b4ecb6869bd60169b613afc8f21639dc93a8deba1629eed3a4ce7a3a485961689d253a4dcf21639ced39edcfe74c858a7524e7323488d6286819d03cd49251e948603c946938ed7aa5479526216954538bc14215f409b519809a25e4e230558389384dbc66e785a26d04bcf050912d27fcbce27f4da33689dea7aa858a7b64da33689e821689da5368c5961639dbd367ce8638e8e9d333cdae0678da12f5ccce90d94f22189545252cbd62524d975468d966f685927b14d9716a858e6e34d7f33ba0c9335cd7e3359cb935fded2335ccd61d8873e7b54cd772f873672d45eb17a9e2d15dc57215d802600c8c3631084961cb87b1333e4365494c732c08f5924cc0768ed893239a4c6315d857230aa08130bce5281387c1307cdda3aa4c0734c8dee8614bfb21996cd2f4ce820d2886683fa1c12e5ceae5d44543150a27e0bf4b8f29495a12e0cce63024b5f140a0692d5c69208682026bc49d72758c7274549d72759d6212a9d05275c4b21319cf91e1c0da52d477f4b492d63ab92cd1d3ceae4b543cb2ff88b60f2887e1ba86de1de87421d389d68ac877d1ded5ae56c8eae56a474f1d0836210c8c2e91b87790f2c6ea1b783ca1e146271e386250f2c7420f2877a82f96f50f2c3ca1d0c74e1d09d562d5875e1d99cf63229d591d0c73a1d087361cf9d7673f8c8a721474f7579d523b2874a1d39c823229d652d5dd52755876271f4b0b3ab87f5275c77e90e96f51e1c9d61e14ac330ea139275d5ae3ab95b11ded4a6275877a1d99cf9275dd661d79d091dbc76e4b48a664b0476f29f8a6a57b43cb0f2877e810801e90e43cb022a46230b84450c0df3278083021db876a7d5a0be73843037cc9e021ce9f1106ce2c60c083ca06c8b0a840490350aa38923ad58a214d5863ab958d20ec83a2188852570483b56d886e57347e390593f11f5c34e17283891e1dfe656a47334f988de4fa43cf0f395a90dbc57a22b85760db8bc11cacd0a39a470f166859e6554677309a3b117cc4ca1818511158cbe636f454f38d8e21144c04617c43bb3028e6d02dc0b60ee44cf2de897d116e31211694f5118c75691880fd116c85621796ad05bc16e69b44571389cfd113c47a1f0440f00781190eac85e0ea43ff0288c9a17a93910f3d5ba1c195c505bc16e79b433b180861279c432b1749b3206842c36a484ca7bc416f1389d8d05acaca4c2412b6e0819d03ac5ee03a40fb2b18ac234fa06103ac4b61e38c9e11640e7090a44d000cbb22eb8ac62b2800220b883221f8729000cac62b2872e03980fa62a800264f8b2a2cb87be03a988201d84fe42540e703998aa03ec002890993d039cac62b2872e664999a000993e03a988201d909613f9972665878e1cd800264f80e6057807642584a2662999a16a8bb203e838d03ac0ce057800264f8bb20e38bae2ea8ac22af8aca2c4808a38482cd039c00264f85c6000993e04aa0ae0399882000993e04aa0d663e804a12884fa145997266599b20278c9a05a99a625080ea3b7856211887861e3a0a2664416b000a07264f412b000993e2ca8b1266f812a05a851639c416b000a4ee64f412b66580e662098fa012800264f8abe2cb8b120c4833a04a84a213e851665c99b20278c9a31588ea669a07624d94b104ac0e66208312000993e2ea8abe2c9a03a6698ad24fa84c213c997266c98ce837864637f99b628a949a5258d8252040e7000993e1448002171993d) (ReplayFast.packedGroup 6 0x455c29a4559dc147bcefa45e51eb28a8ab1479cb9e89f4c2b73f9d1a12a9d5d10ec43e10e8c2a88b4f3b2db8b7a81d491f17f88e921ecb7a5198f3a24740c303088790fac3ea8a251df17d91db39d8b7a04851d703683125bb99d65bc4b0f2c399dd474d5fa4b481aa52f51bf38f88e244551b72388d0946cd93a3049351441d1065c14c533149f351e6da7e69b9ac21e69aa53a8c6de0f28ea2562518b2ad8cf23b050f722a90f5459c8aa32683c943dc4ae0f2503b79a9eba1819f69338dada86a852d27cca7a27c44af12b8ce279544af43d84ae40e9de943dda5612a9aad401c99e8d84ea322a9185182d54a40146031828601326d18a3269f3a12a9e0d24fd2c257480da4f9493b6b29a1a07f9a2920ed16679a47171c590f649847af7db87ae71846171829f5e180c9466b145ff17f8601182c93a24f9acd17fc60a70885fe70b460b185860a78b476b0e09dda1cf9c990e0c73a1da9cc50c0c3821ec883a7d383023a846037159e621809eb1326cc9a46251af8fb813a919819601fa2c135fcc6e35f51ab46a9e0e69584f277a51ab46a84da1379acd46adf3a1389aad469df6e7af86127184c9b13184b277a4c27124848e30980161104c5f6f59b621819b75132d18622a906d0aec0aa01c82b9108cc9a3178cd28b8842105bc4ca05b4aa73e6954a28a8aa5465c48e12480268f444cb46584b21329a55468c9020c0956d467d0a239d519b69f9ad21849a29465de0e6b384ae79b506f41b9d19461d1964619e7217f9ec1465deb27d48606798518b79b9d8e1379e55461c61a1839e2d1e4ca2a1e48aa5460de6a69b8206708433b0ce9e7278b8612708433b460833a1819c65460dec21879c2d45bd6fa4c18a525c051677da861e717515b175865e790a31e456515f0149a912a3ddfa2a3819e428515b0289561455c4ae6a450634189b99454c20670d432f0cb83262d2511b0869119305cc1647291324089161135c4d612984be78344d776384d679b427b0fd8279453e0527f7514b7df8f69178c5e270b85da70845eb64788b1178c5e217a421b086820e6f350ff43f9aca0829a29244c52632e8911443d10e70051477639c1278383fe7855093424853544fc0768f5513b2509ee944dd0861ef4d933278d9144ac08e0ec85e5449d4ee04451236f585ee6d8465b0538659447c3f65284663053866202d511b686821605442030809a1a07e9a292c6cb1a28a4203080820e6bb511730290a239d8b1a33144ef13b84ba79b46bb2c68e65002da7e6b49a6e17686ba3e48f8a839a066002510f0809a3d13ac4ea6b384e67ce44eb13b84ea6ab510b0c49bed17ed4aa4ac958655f99da56045e717e85e61789c65134c4d269584ee78344d313584d26b3429b0a684d21299a6d0aec2ba04451074c48a6a5c9419306481a1156c8d2156465b196a4b943fc21a0809c5d2b3cc9e2b3a3813dac3762f04e070c482b5223c88e22c45b31888e8e0db43c732b850a31b8d3e809862e8e498b630283c5151c5b21514967259a085321cdfa3214b9b381897643f41670598a9f29a8a9d0bcc2f24e148070168f6a2014a673208b99059c166299a41143fc2722ad41674e18a724d8412f04b816511fc3da11f50fb161819543cc0d643c4a5f89a9826297983d362ca5e4e04d87352a111360cd8a3618d81362d86236297291e1c7864ee80de4ea50f74c080e24ac4f5706987151e1c0d61e14aef2db8f562bb50f303695d943bd27a0379469439c88a22d50df34f839a3b485810a9c2a62f050db4ef93c623793b942ac5a673f50a76ee9dea1669ea9424c06e8724d833609711177d87e177508f36094850f7ce5a0f7508b7849bd61669ec1072c6a61a7960906cc88e0f981ca06c50831f487ca56e507b7b685a677a444f396844d41bdd721819d31090c2421a250676a49eee24f9ee9418da9207d9c35364c45e3da8d91413c0da03793f53decbca3de48073278805102c73e102454f392854d253c02625350432f9a51940dc9b25884d2b0f68d29255c35a255431f053831d2bacb5a2ba4a0b2f98a09386cc6e386500b3a39009102c4c2102502b03393952b7c9ee1878add2bbc2ae2bb502723488d6156501f29da1dd405c19e2a68e71404cb6e399500f39b8e6a3938d21400c8228aa882d3ffca5a4294ffb287819d3fdcce63824d1307d9bb903bccde41e80ed262cd122de90a91f1cd122dea11e2628e0a38d8cb61f14feb3639c3d3f9ca7a5d84fe34ca95013f7cdbe0798d8e71b4fd334882fd3eedc363f89e85239c8e65ce4edb5f8980a5f897e65f88a465fd4dc71299e092ddcb760388eda403491f2478dc53edcfba3ed9856361970d3eee29e61b4fb73638d825c74f8f9068aad3dbcbb63a74f635e190ca13d4f2f35d81a1343cca239d4d071b29625290c3621ef455b28a819d0f4c0ba05242eb4208e6906bca4254d83da290953615694760f482ea487a2c25138d2a90082ba02a81ad156ca4254d8c125eea2c20ab855a5db485b)) (q (ReplayFast.packedGroup 6 0xced20a31785920ce405b6e6805a6d840a3359a03d01ac3da0e4406301880a20ca806a3c985210cede2e17b9ec101ac0a20ca8062128833a155852214988b21a0808e24581368ce8c8601a84a6441468348291861308522230912a2454557028832a0188522149806e6618d1e132d8de045442710984a73758de67bd44277bb8dda7da433b028832a0188d623598d5e0ce81a28fb8dea006994a1f6a1923a68d7e832a03614a8e4e84781150cec0a20ca8062886806e3458529028c0621bc80a10a3c8aa25d40a31a0806202884ca04d42571e883c23558d9a02d41cb44080b504dc7a226f83c235580b71ca8d0a44540a301881ca1a080b61b781a242280a21e8819a1a48d7a311880209584ca04d42573738dd66d28ab63478add04dd1064c497065c987de5c740a3068908a0ce87a204d80a2018413706882566d28dd644140b701886821b7813646b80b62768cf61b791ae39c83c27e5413701881ca1b787a204d89da095413701881ca1a084a6028c3c235591b646f8e6901ac33a25b9e6a7829eba7da9c5e7d69f363278d2e8e380a204d88c601a8c6a3d784268248c223b1873a1558e0e0a39f1a1f9872d129c0621e8833a1b786820728d7a34ea41a1298c2a45b8a3a4414c2b67d99f22c34c1f3778dd67db476f0039f651aec6ba33146a7000870e62e46873e382562eda1651a0c6ce01844a701884a275c9d1a74c84a675a43c338d955d095cd7a34e8f8d072ce0239c8dfe0188d4e357911687140b714b954a90c8f29018c062095832a02d81ca0f0906e23a43c302d82560ca868608d88c1072e42a02dc2560ca80620f0868223a84c2461920a04e80b6307877e1a681ca1a981a245e8d763568d721db90a240e8aae3618ab5307d98217b99f91a0c3c2095832a05780621a18682066888a22088921df8c2a35d8d721df884e32982e658395ba57a94ba5718e4629ba1da3a0834a3cf92ae4338c1d0b9c76e3ab917e57095ce53088020b9834a4b99605329d60a45e87f657294be1db88020b9834a4b9960130ac32a068994a1f68c2a04f8c531e88b0d30ac32a27688f230a960a1ab8dd67bd4c2b29f8a768dea1965774b0f35e88530dda0d11f6d956671858a00043c335982560f083291e8cc7a46443c33588d4e3578dea2e08249095c06209586fa1b584ca23a425701882561e883c21f686fe0f28ea222a88510f0c5ca1bf83c21a3874e22a875a2769d691e8c06209587a21f686fe3a890f6214d18621447db1b281a24228062095874e25d88aa1a3819a2468ea6584960e1f68dce2b7de0e6f4859a7af47db4b588aa1f680128ba94c1246de027ac859a6f147db31b81a21a4841631188021f68eae4b595f258187df05891551f6d2d258495ee3a981626f147a31f68e6a1f6825631e8e421e8a09a2768ec11f6c06209585ca1bf8c6e1e89e8a2768d7a2ab8ab603d8d3a34d891a7f289a6065864a01f88b63da99fa67b8b0e3a993f51e8c25617286fe39c806209585d62b788aa1d39aca7d39f3679a9e0a7daa3823a987963d78f665838f463ef88021e887de1f6a54a581474f1d3960a4b38a5629b8a7a57d95ea94795d91d3cc2a29f874d30ac76e4b4a37a29da51e5774adf22d9d1a74c9d6a75c864a129cd2e3758ade70042573808e7237f824b39a8c7a3539115018c0620ca829a09580620ca829a135920e33a88c222c91ea129912a376891613093121aa81a235d8c864418dc5018c24a01849b709689775489b21092c4ae09a8c29018c062326407301c9125018ccea12b8c2a22a91864878dd247a8ea60188c5237589b661c406331b89622e689760928fba0188ca60cb49b73a989b5374d98265584aa67749b74e98eb2434903e26d89e62948dd2314521f7cc9e6212a9e01486cc0a486521703d81211d6c5ca8fb80f68464257095875a73f520f01b868647ed8de9134ceb3588d4e359a42a35791fa0ca988a0a684d637aa3ee01b9fd2046a21a33a8d02051a0ca55a44a779084a6770506f130823641b520b7909e861819ef5481cc6e3538b81455cbca2d48b452e0cce62e0a175371deee3719e69135c4d6790a31e7bc429b455829a7905203302a1752e6cc6e2588b9947ade7278484aa7cf4b9b2e6897627191e9454d15268f51fb37f8c993eec97684544eb08d84e9179c5e63ee51f732b8cbe17d9dfa42444eb02e83b291944e313a9ef27b684f26a444d31349dc26a484e27bc510f0ec8659014da9270d9eea0149ef143fdeea2509ef124ed0fe4439a91186c61a68f45e31788939030ccae8e880c603051f313c8d133449c49115c45668f5153700820675a51237f885f612744571159d6d418d3124e38d8e4e942030809061016d12282d9a1a0169bd5443d1527bb50734439d492bfc94241c8afd364d30e3ab9315186db2207d9c01178c5e26f381f671745e308482066bb44c3178966d12fc07690e44bb1868d910b0c2c212f84ba6b344b713084ba12d9aad130da921309ed9129c4aa1299ed9) (ReplayFast.packedGroup 6 0x78184227d7429b3209201085c4d6085a32d0a0c2f60d742771629eb5095c8d22358ff9082c20a6bb424b3578d3207fcdaa480406370d81fe7bb400b002806283c85ba34f824a053912e81fa07a84c8e8e40ba0a281b424b092800902ac7062f44063095806214980a9047cd3e16c40ab01882561358062095805a02a800a34f917a0474273169914502dce3234f80b509bc35a478420b6e6820a6f342170858ebd095c00a5a3824b409806234f811f1e8811d02dcd7a31e902d02ac00a02d85ba320a2422be9f7a00680a902dcd6202d42430099635085db9a6d883fe6bb415b00d8ef24289ad902dc06202d8e0a35981a20028d3e0af815a2a688be08598a60a2a3ca086857e05583ea0e3421734f8d5e40590a23828a9a38c992e08f8e8e1a2880e15395523318b262cc8f59056c06202d800a35981a2056814e81e8216629828a04a800a0188d66056814e81e902e34f8d5e4288e8e3028cc60d6892617442173598dea092415b409824902dcd66357800a34f8e0239c82be42880b61b4a202151a07e93a8621047d11639a40b73808e720028d3e3578062428968e359a42a1b69ada15188ae81f8ef2288816e17892c24b392b24b18a3620e40630028d3e31b806216e811e83c88b244b80360f080b5047c00a01885ba31b85161708442006808a02ae24e81e40630188c6e0028d3e04780aa0c7902633d920102ac15a35d811e1e780a9083c26e23041cb0fd828102ac06231b80aa0028d3e0478c861098e72428831e23081ca2de8cf20ee41cb348812232a83e2289936637191d2717415b0028062047827631b8d3e06898a60a281ca0c788b2409912e056815633da1a1072c0aa31b800a34f8d7a047806209d81a20a298a6072820e0908026006815a0558bc28688e9a8d98cf2403420f31b80aa0028d3e35e811e018827608341cb30f819e8658d21047c0620028d3e16d968e105902604781ca1b5827218888ae40b89e23908971072c00a01880aa5a390260478c6e34f85b6105851e2e686fe18c83c23138cf20488b7e20088b625c83262788baa479411f34f8c6e1478e32815825a3a3902e0d6882a3858c4e33c921502acd6602a40e708581fa71740ab37f806200280aa346879e34f8dfe22c912e006802613240ab0398dfa0028dfe072806239c80aa047424334f912e81f824222e40ab0fd80a9039c11e37f806200280e6083e2ea6378d3e3bc812244ba07e865a36e1a240e738c992e815806e5c6868a0fb80e5047c1a237f8062002a42a08398a60a2a42a37e8e7237f8d3e08683ee3bc811e44ba07e89382ba1a2421b0e2a2fa20940ab0a0a15a02aa161047cd6634f857e4cb80260068e86340811d083c14269c40630868522095821a0a6800a09d820e1e780610a2d95667185a662e406309d8c6e34f877e080806235d8ab62ab8d4a33c895e2f980fa04c8b4a19888b1018c06222c420f04d820e1df427781588b1095c00a34f8dfa39c8c6e2e0421b31b800a34f8dfe16d968e10590260f08c4e3428cf232a821a2718a2a2ac86d609d862212b88b623a82562049982638861e67e42578d199fd086c00a34f85b608686d6151862222ba07e67289e20068909086d68e93e85b61bf84ae18c874e1df99f27da9c5e7d385e23a98e3227395fe881a3e9083c3f60a2413704d820e7bb821a6b2420f08482166a441cb38c992e815971a08d868904ddb9a0869a19018cd3e815912e0538201017dada77e8115016c05a176400b018800a29980763209e9e01790968168d7635688b239a954a3898e9a38d91163d08c3e235819e15683b63bea34249288a2043809330587f5017c062017800b1b08062320800a04da24239a954a14ca3f238d86f21b38016006802202480b63f28d5634e8ab628693660789f667da85e2373906104dc00a01885161e7800a347806214586c204d85ce35da0862ad90ae15584264e784764dc9386059a27504dc00a33d8d1e018851612886c232081a20f0a2420ce84a62ad8ab20958d5604d89e6072962608385ed129cc8239c855610988027e593721398c8e419400b1b0806284184a680fa0ea16185c635d82c21a081f2002805a17c9b991a0cec2155877d129c0628418c82447868201886c21298d76356a10632084b61df85562598d4a462813239b90960088c0904cce4a47b90a1002c00a0b09e427a19ef66a481326e646c301884ef27a80a10b0c2c213b9e411a0c0621718fc5176def63739ef1016cdda3789f6d002c4ee002805913bc2c213b44e71398dda7b085926f5420f08387f66d89bba1a0878e2799bb60678ab2828955e33e4403320840113bc4ee69b4403841911d002c6c60028f9283986c279c9ec27db85da10045f37909e867bd9a927bc90fe17c47db6c19bca2b49bd91b0c6be3b544e70ce86c23e4a0e63b285923b744b712d9a6e79584e6790420f164820e69f46836f59b626dd9a1a34b880517bde427a19ef66a48d2e2b345574469a926e682127bb44a780f8061))) (q (q (ReplayFast.packedGroup 6 0x34c8cba2a88ac231340e70f08c0a1ca40ab3028e69026ce7e826407b8cd98366148a32617400f0d48bc1002c00a01e879d002c07a00380e60028d3202a8c0636e8cb202685321498e766b680762dea1a9026c00a02a8c0601e800e14c852601d80e634c8dba32c9dfa02689322be8d761308ab6018820a4c4409b00280aa301807a026800d02ac07a00380e600288b219e866604c832a056853222c867a175808e199832a0568e6a22087a284c8d3238d8e4224c8d760608ab62ab810e77e8db24288efa47f916247291321fd80aa494418322c884e1e88256018820a42884764e7935a4a987f677e81660fc415b1e88d32328851a08092023128e1a4404133003807a026800e01e813205689da321415b0028d32328807a22c867a09587a248041338908521026e242149407b00380e60028d3202686523018dbe36e8cb201e86e2091823a19d8fa239d8f3a14b407b00280e634c809a1948dba32c8c3e36f8a122838ac22a88c0600386de1ca9dfa19d8e4205689e204ca20e01e852d056e24214b806e338409b00380e60028d3205685623018dbe36e8ac22388cb632c86de1ca9dfa6b68e7619d8e263a68e422c48b2226c899e7e3836e2878a2e27689d20268a66060861a22a835a17f844e1c983b61e68d1207d91d67089c561e59421060c0e6002815a1588d3236e8cb2301800e39d8b121b788e22b0872a3a6836e1bc835e00380e6002815a34c86de36e88e22b0872a32c8c063a68e762c885622c4836e026867636f8cb62678a1e27688aa523409b34c8dba1b7867636f8cb62678a1e27681a22b090a6026828e113891a40087266cd878a1fd81c25b5415b1b3800d04ce072278a1cd02fdf1e4cb40b33a68b01026c28e17f400f0268c8207f800a039800e02c809a056a10632082c210f909683a8d76022a2d21a0409b02c800e039800a05684d602f832a663866a077858635d8dbe28399ca285820a04c8b7a026413357b9602577a47623782b902fc0be01b823247e40bf060823e08d820a75b813202f95de021860275a41831df9976082960a04c80be577808629d9f666b289427d6413334c8b7a20f946632d8131056d7ea30140b302c840202c800e056818208381c9060c0b20038f25056c0e605680b207c800e002818231f8d7231e8aa206885d6093a32e0858de2092424f06882860988339060c0b2003827a093818202c424f03980b2003800a87396822768279092c24a44e9a91082c20a3798dde7bc420b7bb8de27d9416f6058a5d056c0b2039800a34c8c6e3288f4a36d8a9208240b300380e6056a10602c877e3d4820102cc15a32080b20038271056c0b200380e60028d32135877e04d816e0938d7235d8aae3528ab625a90ae0b9832a056813236c8cb23709ada01ca24d04cc1323998e3647b8c090b9c0e602c800e135816e002877e04d824e35d8aae35c8d3216f84c223a962619f8db20da884e2248e6a3298e363be424f34c824e0ca82e62a8815a15e42e719988b1093c06e276a3ee03d811105bc0e600380b21df8136002806205b85be13088ea00380e61df806200280b204d816e16f8d7635c962619f836a21388921df8e6a32982e60e995ea0f38a6e7c6416f485883e87389de0c94137080907224e89da3b0a09a0df8af102cc00e039800a34c8ca23d28db67f180b212d800a34c800e32880e636d8f4a7f18c6e02c8c068738d062de877e08085be19f884e224888232982e645d81320ee40b331b8c86082400f003968e02c824e08e909a1b9897606840b300280e634c800e1948dba32c8dbe28489262838aa20c786fe4269ada45980b205b887a0f28d7639a8e763a68b020eb835a0c091a102cc1229138b7a01e8979003c0e60028d3200386e61b58dbe36e89262a28675003c0e60c7909a326800e16d91661b2891d003c00a0c78d32039909a326877e02c81a21bf85d618e874e6d2800e1e895d64858b7a94783e239d400f1e895d626c89d20ed81360fa81f6708800e71643eb69f859a69543b76d89bd2686800e6f240b3039831e0028d324268c9a1df85ca1bf874e0ed921602c875a9479ada0f8ce4e36d43b700285ca1bf85d60ed87a257543b726c89de2769f5a6b2876e460435f17f8d924c440b33bc85ca01b819627789da02c431f039800a34c8c6e3018ca23d28db694786ca575420b095920104ddace07d9c61039cd6604d406308280e6018427313582c207fc076111413704d893207f42178cb9b3213582163af8272315915a70d41ff0028df6068831e0a298a66cc8d5e37c998e0958d3207f811d0cec8ba8158e790c9d8de02cc1228468b7a02c89790c7c13601b800a37b8df634c8d5e90aa21a14981590bddebe1649bd1092c2c27909b9a7bc85126a4413713b800a37b8df614a82c20688df234c8d5e358a42a092a32e04d90e24b082be42884761f1a4764af860289d424b90a8d620028dee37d852a0b081a237c8dea09291ae64b84c223c958655e8a6a4ac42bb6f29e66) (ReplayFast.packedGroup 6 0x8268abe8dda459031c05201380c200284a289087a20318e6a552853639086de826810e42c823228980e626c815a307861603b80d260d415b7d69aca09a9f6503bcc1e1859371039d36630a9d69031c7a2030800a32b850a34788c209282560838235014c052030804e00280b203180e61bf85c617881dd039c5e20828159031c00a030804e01480b203186fe35d8d723568ec235288ce46740c700280c2013805202c82020438d763b0a0ea134877d02cccae31ba3a262d8d22005802e031a3762de80ee3018d563568686427405301380c2002805203986de13e81a20438256178860a02c8ade6d282163778d45043c0fa3f288e2274810e1a140fb5528ab62ac8d562718ee628a40e700280c2013805239a8e42389820214d8476039820a182939e4dc933681d861695280f649f40e714d8e6a390954a03e8d5635d89c6274a05a3f280222aca49a03940fb1d48ec1014ccae1428502347832a34f80fa014825603940532ad8ab235d8be6047404f002805218f8182013800a254a231013c00a01486461b3818229986ca06886da18b863e01385d62b7891a4228dce3a996123a98dce3ac979e434841240f9daa34b890d060c0521b38182841804e46a818201486ce1b286da0028646409804e030874e0708d6e35589de27690a22609aca7d99ada08f87e1070c68607099f267d8c5243941df46a877d070c6768fb8499060c0521b281a21b386da002864618b863e01380c280f82162b7891a4228dce3a9961247c93a504cc7a24288f95014c00a030804e014813202b81828469fe217d8499060c00a030804e01481323d48182409832a34f80ab1e880aa42891dd060c0ae197a3ae7f8a11a44f8329051c1fe7a5894207741330138052070a10613481320608e0a276815e00296261578a2e0308d6635382be068a3ee826847e03d87922ea8b9e2648bb605189ae3dba1927fc8e26007830a9258b4e22c865607f81de368893e43187320c49031070c20201381320608e0a28b805a409805217580c23578d6635380a20af81a242884d211d92b68cb9ada4b381c249682b24064183014804e093820284184d2060424f04c804e0168052030815b13892d104cc052030800a32e865e0568131083cd32480415b002962612680160099096886832904cc00a32e805204c802e589849904cc05201380c204ca1061348159060c05201380c2056c1361df4133002865e32e8d320a68329017e2023e59091014c04e00280521e884fe11b80c223088b219c8656409832a01b805e2ca8b3621490a1014c00a11c846a01385d617a88b214d8656220820e890805a14d84a20808052068a07207240530808e0a01685361e884a21618d5235a842e2a3a216014815a1ad8f923e29076819818204c420f01687f6409954a39a87a2030920204d93360e98d5635689a64e7935a1a181a20bc8b3d013c04e37b9026481404f01386ca068800a19190260938cae18b863e31b80c20f0a03e7e58686083896265e875a39490e66d2891a422827a1a990a60cb874e0a58ea637587d25e7420f002804e1918cae0938c6e34886ca03090260f09f961a19fbe80f81a218b820e8fb99c28dd90e682684ce2c98b322c3420f1789b4a4228dd6026c2f24e7404f093800a32b8c6e348962615799c265e802e08384ce832809a013420f002824e0309626670802e01389da083a3ed013c276670802e32b8c6e3488b7a34c804e8e190a23e0424f002850a22c86721958d1609341ff07f9a91093c00a14285020ca8236230424b2768ab508dcd1e409800a1428c6e32b80c24808d5634e8d5a2ada41a30a842601e40c390a800a092879e09380c21728272099825a095826264b825e84182367f88e528dd8e6a39d91aa3898b7a23a91a608f827d08dd92e841855e124808619d89b211588ea469919a08d826b08f8afd098ccae31ba3a237f8d2203184ce200a099093c6d61e7420f3568d7209841c313481c208340c390a80c103bccae3488b7a48640c31e786d61b9824e409800a03080b334f83c602c40c3002824a1e786e61b5a03e09390261e8880206880ee39486a6422827a0308e6a7f88e762b78e262de8dce09f826a26d427f46a88ea577960a4fc95ae580919a251a54909ed95a62f999d03bc79e1b981a21b5824e09281f2002849262d98ee3098cbe19d91aa39d88ea2de80ed09dc7a24098cae3488b7a4868d5a34f8b5e0ca426332b9201093c24a0028cba0938df637c827e10a865e3d48329093c00a32e8d32098824d09cccba34c82631918db9093c00a34ca2be32e867236e424b1bc879d08fcc1e3739f6908dc2367d840b315e88ae05587a239a90a202c8e7503bc9b246690a64228ade3738afe08d89d22729b4a288894660a8e6a03b89ee2b9910908ddc5a1849eb508ccd323b942170fa9a19083d15e70d41ff69f858a69541df78182767ba41cb01485e60bd815a070cee2060cc5a3378cd22508c966b4415b6f29f621af9eb504cc7ae7af410f)) (q (ReplayFast.packedGroup 6 0x8b87fe08295a508bc14a0599331082c7fe67595a9080c84e38d812a7e4826a38f8d5a428817617385be88a82a28cfa14e00a89f609f820a083848e398831a1de41b72ff8d7640b8e363a3812a7e4826a2ad82e603d835a0bb94ce07d99ca06d847605282027dc94ee860883216e8ece4319a31080e24e05d85ce88aa14e09f820a431905106dd9ca35d902e38d8e8e04a9f9209aa4761618bfe00287e62118fda4128e3e35690a20b980f60d682ee5338e2607da26e0c982ae7dc94ee8a2a18220c81da16e8ece123832e398831a09d81b652e82024a141b706d814a6758eb608b95b90cbc26a2ad832239d9de232a8a264d999d63608eb90c9cbfe40b8e363a3812a7e4826a03da26e6728d7691d8ab60b9835a0bb88b22138e3e35690a25338e2607da24e05d85ce16fa22a0a8a33e853802a27d827e082848e0838e620c682760c981b64a14327052905295290f106dc1b640892b909dd3d209d93ee49693e628193d9083c26a0c881360838be663585f90c8ce4e343431f47180de5d8826a7e443037139c421e39c250bfcc022dc8aa9049d3a24cc92a24d181264d542f73a785c63a184610bbc5b622a882d056ce6a30b955a31b815909ecbae2e8a27e8324203080a54a07b422b08a82790b9d7b60cd414b2a781490b7e4ca9434277048925609d93a90b0c30e12880d60b742bb21f80a1052c14a60d8a62614429b0c390f20b7428f0629ffd0a1c34a5d883aa5b1427f00a801e0458ecd03fc0fe1c8875508fccf694e422b08f928e21b822909ed34e4aa886a4c542774ec90da1e1869e6a5427339a831a12f82fd072cb7a072426b393907d094c3ca230423f21c822906dd3324d1823e00241974f787324f593da1c19f29060cbca2f181ad029cbde11d933e2ae81824e093564e8927a4d193320d28e820b58b5a39182522b68faa3ec8fae25288ee3c190c20bb80a606d41834cf81960d2826a2ba818109ad2823ab927d08fd39e4c3823e4b3426355b8f7a56742533a0870639182522b6420329a8201094cfaa3f0880908fc4521a8823d093c43240242470609331090c99a076423f2e19d8508dc8da262422b4bf88764a5421728088e1084d70a21a97c106dc1b63aa420f61f85de1508fd1082c02a103420329f953907fceae54b41f7220a39507bd5123ab9515078d36a7f389fd077cc3e3118dba39c41cb393a155070cb965d541b32c29741065e3e24d741834cd816f3ab9339056cb7a33640e729a80e501ec16e01e414b07c89f1003caca003412f1d78381011c04604b41473a1854d04ecb662dd4137393a08d043ce9688e40fb363822903bccba38240e72f281622d140cf14e869651f9e8212a9e29031c7ce03884f64328321012c04a38140c3065a19204e8b2e7f740b303694fd02ad446544a1c25d4406314e9a81017d04e578404f0139af60849c75013c20607d9be5002c00a013805e018824619085060164063018804e017968e002864283780b21be8e021bd86ea358993a06880aa0858ade6d289463e69fe246a95da24f8a6a4af40b3002805e01380b21fe8cbe33086420d9993a83780ba39d8e6a3a69ffa46c825206c86e607ba00619d40b3018804e017800a1b781a2030864208c86de1bc968e83788a239487a255280b22ad91ae35e9b4a34e8a1a4d940c301786de002804e19080ba838849e3308cbe19d80b31bc864283780ba39d8e6a2c48e9a7fe93520789f8e8018a0a0f488b5018c00a822805f017879e002804e01880ba840993a8e88cbe39a888e39d8e9a7fe81d902bcbca3ff40ab35991ad018c00a013805e1e780ba22c88c244384ea0ec814a0ca8a0290189f614091221e88802899405f002804e19b88b1016c42a32f80ae8e89122476405305d9fd20dfa2f1013c00a014805a141804e0e8902602ba3a215280c202a405b002805202b804e030805a10a854a8e88c3e02a405b002805202b804e030850e13f912202c90260168d663538cfe04c805e09080c5016c00a01480ae013850e44884fe030805a47d9092228849d016c05200280ae013850e4488e6a3898e4203080b201680ce40987a213f832a0188d3e03e90a277e40cf01480ce030939e49f84764cd8bc60ac88c20f6821e0b592a502cc0ae143912239a84fe34c8cba2448c0a228802204540a30d6882d014c04e030800a0148d5e3588d6635382be06880b2028992e841a3ee37aa09a8e8849612390a232e8cc203b8e022898e6a39d80e63a68b122c5914a45440ef05185e61348f9a55d40a302c805235982be3538d6203080a237f8df6380a03e17880e711d902646a954a04c92c24af8a2640d92c5028c0b20148d6201380c200280e68e884961238cba38280a22a9832a5338399039cd6600580267a780c781f832902cc052013800a34584a235981a23538d5e37286f614da2427a7a072080801a008a07e4808cba072405301380c201480c6216800a030804e01480c602c80e684184d204d820a4b440e72769e8a3b08d4a) (ReplayFast.packedGroup 6 0x45c886669688f5045c6ce1bd821503cc01603d819e2f988ce2358c4630f8c323988e5e1058dfe5ec89e22a080f284c8d21042c8ce42ba5360e440ff7cc9dee1659ead03cc19e0858a861ac40df04a8885031c58e6bf8ad26df40a716a859e72a8ad27a340976cb9b721379b85024de968f1a32d01cc6361bf405f6c79b221689b15015c8ae2068b01014d5228c58975011c05e4b5401700586e61e740430b680c500ad14200f4017359801600a83da1f5402b00583da23040172ff800a03d81b60058d068dd8216011824600a94ee8a281da01086de17180720148e3638fa0be7e48c3609a858235d822e2ad8096070805622a825225680926a287f26aa40933d58785015ce528f982fa6218e75014c092056404300a8bfe00580460918d06085a37606d80f623088b20248e3682f9f9209a8d76518822e2ad80a6015402b2ff801601182463418216394a37606d80f635d802a1a486de0148e3638f9f9230d826a08b8ab6025818201080de6218e768f988aa1728391037c7b21ef88aa0a38391010c12280480420e38716431878605781a689b8b4500acd762ff801601182463418216394a37606d80f623088b20378e367e4826a08b8ab602581c200a805611ea45608f40570858e367e4826a0488056054a43a92887161e1a4060699af1015ce3e0858e367e48c363948e9a015988633082321228e760908b122c58a26437914a0ca40571bb87be1ff8b3a0a390de154402b1c0872e1e9802a00781166aa8056431878690ea26e1ff8261037cd762ff80160118246341821639481b603d8e6a8138e9e556820a31b8d5a3a18b4e2de8d4a1ca988608b812202587be01087fe07082621e140470058d060858e528dd81b603d8bfe01186de0bd85c638d8e3e03794ee8a2807282f81da7e48c3609a858235d8ab603a9a321c580f26218e768f988aa1d040f339487b21ef88aa2c882520c8895a778861e1849e3503ac14a059936e362939d037c1b601182f638d85c62ff800a04ba01220540470058d06085a37606d80f62ff88c222c80468a2837e0248e367e48c3609a8582518832a32280a733da43d024ce523418e6a8138e9e31b8d5a3a1872a6218a41011c00a35d804638d80923359f9209a8ab607d814a0598de64e740930118e3e38d8e2635d884e394816a1ea87a6810a0127e4802a00c801e27d838e30d826a05785822ad8116015a43a0838e9a2d38e622c08272264809201090c624f90322b582b24f8409305281664b3405733d8531011c20a1d5401706d80f62ffa2ce05180161b286de01180a60378e4253b848e024826a35d822e2ad805609140df01180161b786ca06da2ce03d8bfe39aa04e3a782160918c6e09e98b635d8b7a352822e015c05602540a701180161b786ca06da2ce05180f62ff8d76014809209a822e2ad8122172839222a824602581c2015845a07b993a6b58f5671a4097510974e54382865e5405722981b2070845a7c99f461e39e75014c5ca555404700586de17186ca06da2ce0518bfe00280f616182f63898e4204b82ae01ca53653ba28a076848e7e4826a35d8ab601180520159a321c590c61e1902a06999d60c095b9015c8a63328c0632a9de22898fb667580f22f590827d14053229822a11d9f266758e55011c29605281664a89082029401706da2ce0518bfe00280f616188c222c8202005884a3f58eee09180520ab837e0118e26390809253b826a8608d7608b8ab609d800601590c6675831d011c58639aa04e3a78c6e35d8d5a2eb8ba203fa27e09a8cf62db8d4a518822e04280062d59af20119ba5014cbfe08080160918586002884a3f3a0e680c85d622c88c206da2ce05180f635d81360248c3e324826a08b8ab601485ce0e380de1288cf611c842e14c9fd286a80961179e466d981fa70940df12f800601582c20379435015d3d656a92b64079599014cd7609a8ab608b8af291d814604d85863a680520ca805619586661ff841a03a405309a8e4e30f8c3606281760dd81265528e768728b122c58b22048914a0aa8052074848603240eb77c9dca7659dde03a9e25024ce3e389809104dcd7639a8e9e555820a31b8d5a03f812709a8cf632b824a08b81221ff80064f592b6036959903fcf16832401708088c222c81b68b3814603d8bfe00582ae0df80fe3898e4294d94ee7e4826a35da4768608ab609d8c8a0ca865604990c611d814a00141272ada26e04da26e1ff99d6065829a049427733da52d03fc8c20dfa2ce05180f639a80fe35d8d5a16e808a94f872a86c9f9a94d40178b38146002812e35d80162d38b7a35281f604dc296052816604940170828e3e38985ce0e38bb22e98352024823e04da43a0058309024cd5a7e48efa0249249082c5ce555420322c81b622941f707d87621d29f0507ddcca1cd9cd504be35a04b87621cd9c9106dc0f62ff82e66728d763a381f60d6902e04a82ee3898e367e488b2533826a2ad81b6080a24e0ab9f7253ba18220c85ba3b3848e)))) (q (q (q (ReplayFast.packedGroup 6 0xeecdca31e90ba0c79b9a34f9bae6cc8dce0aa9baa0b0822d0eddd6a6c985ae74043b364399261ce99210ebc3ae29f8a7654c43af4a68a724a943ab3ab80350e8c85e2fe439f26e8ae10e6cb522d8943d065ccc6060402b065945a0798bee00a4197005835a0e682e60fd902e0f08e3e42e834234f8c7606582a721f82a50e6c0de4f281e626a82e502dc58602d424716182450e5c58638b40c316180c1042c58604240731618071068c5866cf40571618055024c586024401700581a10e0c58686f436f16184390dac5868fb411f161811d0d9c586465421b16182190d7c58615d434316186750cec5864cb4337161a0790cbc58693b432716184150c7c586873431b16195d50c0c58634a42ff1618b690bdc5860d042f3161912d0bbc5862e442eb16188ad0b8c58625542cb16186210b1c5868a542c3161a3b50acc58681f42ab161a0d50a9c5860b842a3161a1ad0a6c58680a4297161a0a10a3c5868084287161844909fc5861bf427b1618571093c58615f41e72ff80bf00581a200280be602883600d40bf00580be07980b661c8e8e0d6902e26380a231e888221f8d7a873843234ea2ba46ba41a09e41e709380be0058d3e35e8c7a40b81e5093c0be05381e7602802b00581a200a8035053c0163a3835a893898e028a2960d840bf00d801606880be05341ab164858a6f1a242780414f00a980902fce8e0a181aa02f88aa3a7824e69840bf1c7939e037954206a88825c981a600581a21a6828661c8e8e0d680be263a33e7e3985e36f81e63fa40bf34f888200588ae8308e8e0d681a20318152253814e8179c3662798da02f41ab61c80de55082861fd88721c7939e3a3835a20a80a28cf9f8e617827e06a856a0a588b10a1c71e4e7987203795423a3835a00581a221f80a20a1856615a828e53386ce8508d4205d83d649c985e06a8ea6707428f3a3887e028828615a871e4e780de550828e61781aa533829700581a21b3a14205d83d6705428f0a1887e3a3835a267904253342873a3887e028871e4e7987203795420d6972621d81a609f9f8e2cb8b2a639865a1f0427f4e795425c981a661c88763f7985d09ed7266178dbe363939e6178aae026a179071c8960718277225a44909cc00209c858e162995509cd9c61659945098c2321d29caa1679b01095ce1238c9dc5094c05e7529cf238c824b1659d25091c07e0dea126864424300581a205d815e6cc8d3e22c912e009801a23087a207383ee8a2819d08cc2326e4858e6db423316a859e79f422f08b822308885aa1639a1108bc23216a859e08b42333bf858e6dc83126bf422f7a0831272a4223685859e69e42171ab8efd031ce8e0058fed029cd96029a39a1f6859272b8ad27ad40a702980c62704023008827904cc02204c420f0089135082c022453420300882e907ec02242841f7008872907bc02255441df00882c9074c02281441cf0088801071c02241141bf008839d06ec02242141b7008a0c906cc022302419f008a049065c0227f6418b0089f95060c022313403f008803d05dc01680f41731319b2905ac4de12c9b5d059c1661378f4d059dd8e1319de9054c0162f3414b7e9889a85341372ca8b36849412b05a82a5049ddba16b9b89044c016044411765899662f0411331886ce088409b04581120268a3e2949851026c09a045ca3a0458a4e2959381045ca3a4de8a7e60f411361782f229a984102adee60fe8b1a0bf403b04b876900dc0362ff979500dc0f602a83f600d86d6230403702a8036544803a00581a25d483f651196ca8a3a42e3cc8f1a43586220448bba0d493ce31e81160e4a05e0144117008803a5d4a42e80590562d8817e06197768738bca2f68f765e08a2e06f411364582d62d8838a8568386834a2420ab8d7a73b831631b8c7e31e9d3e74d8c66751403700880aa00581a20f99212304834e0b982265cf80360e281ba01fa15a8148172816977607383be5e08a3623c40ab51180aa54483da4cd8b620b98022071834e30483da2fa944600582c60e2808e8b390d65e78f6205195ae834872a042c7a23a6a12635e40ab51180aa4cd803a5d487f6876a0164158ff25dd8f323c6979256b88ca5d487f68768f363e18856005a2ce23086921b396ca188a28e0699d2e1899d2902ac03a0e5933651180165e780aa394a376805978e4158bc63fc8ae25dd97660049dfa43986fe230403b00e933603cc3f60b9403b00581f200e83c20d682e640b801238f82e235e8d3e263403b0d6887e3a394ce5ed882e056801291a40370d5916900bc5ae76d402b20d8009008cfa62ff80f623390ae008802a0058dea276819e35888d63118c4a2348c3e30ca5368b086b23bea25a44c924a458910223288b900ac0160088dea358802a1b389da077402b005802237a8d621bf819e23489da90c8652095402304a88ce42b8bfe00581a203d8022312803a00d8c3200ba2ea042a5361cb844a5559b3e22a80f20458112002812e00a91ce43a91c246e9112) (ReplayFast.packedGroup 6 0x2f88b1622da0560058d4e045825a099897e07bc07a05941172f98ba62e78be20269e8a67d811616599ad078c9aa0a841df07784de1658131077c1de167808e13c9a0d077c13213c9a49075c052005408f0239bb906ade621679e31069ca2e0269fbe03a417324a81d6287416b05a8a4629c977d05ad762293975d059dd3a75a8596740415f059815e16b859e04c84c6760415f023816a05c4147022a2d9032cb2e2c98aca03240fb0008596642402f2b7802e16780f904cdda66dc85ae7aa41077cf859e6f040fb1659b4d039cd3a3db8c7a42e40cf192a465021c2ea204808502cdb726e5858e6ee40af1639ba9023db721659b39021c2ea0bb8ed209e402f00b9b85010cbfe010406334f82f1010c08e005808602c8272652832a01880ae07c80423a39add010c062010801e0068d4e0d6902e85380c502cc062024c016890937e893408f018808602388220248e1e02840930108062021808e3a39001023c8aa0b980630248086018804202388a61b6832a005822665280ae07ca2ce02c8d1635786da149853611c806e06d9add02cc0861b68016368832a02b81f2358813e0fb836a353a11a04c80ee0af81460808dfa3899e9602c95aa0e8959902cc6aa87884f26934093005a0ee1bd948a01d80420a3808e01888a60f1814607b408f005808e463a0ed023c0920238009024c0620109fb2024408f02180160399dc61bd808600580e677186da0238df601080ce16b80b1039c1aa1689dad033c086010801602b808e1a682563808df637f80b21659eca7b380ce78c88e612c8a6a358959d033d8ee64e9a820819c3102cddae78786121819c1664e9d91024c08e11694fa21a9731021c0920fb8085024c0b200580921b686f60db80420d982ea5a386f600580ae3808df637f8a2227583b62e395a902cc0921b6992d024d8de021c086010809238c88823a383ca0bf4093021804200580920cd8026006803206782be0b340930d6888240ba23e8934087005992e0b282b289382be8a240630f6847e00580ae023869a03d81f24358bea005a2c2037a2ea01f815e52282521bd8e0237f8d62091a21a0c08e9a8a28ef22c88b420218f7d017ce8e4d0a2ad010cc12358804202b8bfe3dc808e06980161a68f9a8dd810601780625e6944221d976203683d5018c01602b839a039405f00580ae5d697720779439010c0422ff950d010c05e1b68062010887e22a89fa4ed406301089524ed405f02b801601794ae1aa88b252b801621f888a53ea0ee023853a0b29e8251f80ce13684de3c7864e024405f017950e01093b60fba3f5017c6f691c404302b8f9a02c8c1202b80163e68f7253f808e1a6951603e80ae2d8893629d806201086da11fa2a601782368fd8d1687188b21078012389884e0928ff20789056417a0163c6a3ba0c58aee5d2424b5d1834a4b9832d08dc6da02b8a7624d830e00581f2048800609282362328a8668d86aa568424b1b680ae00581f23fc8162415906a8058f0222c841e2c1884e8ee959508dd736567977a5e4a21e21c8f122e2a1e5017c6da02b8a7624d830e07c94f65418dae017812252b80062618a86540405f24d8d168718e0a38987a22a1950224181e242b9509010c0ae29d8bee005808e1a681de08d800a010a3f687183da0af8e265428d620789501010c08e00580420f6805d08dc08e24d830e02b81f21bd812201083da092404353d951601094ad018c0ae29d89360c3801607c8c123dc808e07795165418be608d86f60488282018a37635882e291d8fe2624406302394fa0d78862018428322a824b3809a4108dc01602b8f7202381f222c887e53e853a8dd83320b28d6291d8fe20489a85077c2d61a681a60e7a0aa18a40ef07783e23398daa03b8305077ce3638f81ee3338ff502be42a02b405f83b805e73c992e09240af02b929200583da077801e0a0a2ea3588381077c0ae4a483da0d380f60afa00102bc0ae2ff933102bc1de4c68d624c9810649982be11d80ae4c88d5e08d81fa3e540af02b81e23c892b508dcc3608d41df0778d624c941df077810649941df4ce81de3e69321077cbfe4cc8b622f28a5a2fd9056805a1c24c78e8e0d6887e40b8c7620a8d5e38983ea0788e5a07784750f8c3e23a743cb8b281450e8d59e07895a50cce1c60f283e50cbc2be06b423731081ed017c3920cb805d023cbfe02342278908271023d6c608d94e6023822508dc3f290a82be4be96c2041941e0b582365ac834a0e892e629a833108dc3f20af96c290a92fa0058d6240b96ba3898162078905a22796b608d96bd0fcc0363ab96cd0c1ce4e1ae41ab16381a9015c81e01540432d9804109dc30609d404b1cf80490bcc2f200543eb38581810bfc2fe005413b29181390f9ce3607b43cb36983c90f8ce8607b43d729882dd0f4d3c229293b90f3d37e6cc40cb032803d03bccae03b405f0f3805e16a90a90f3c05e75285ae73c43cb2498cee86d43c733ba52d0efc7f61f280290b0c2aa0b08efd)) (q (ReplayFast.packedGroup 6 0x38e87ea07087361d18119025c01e0d5894e0e283ee23ea289019c01662981a2230801a00c8356268894e0fb8a960b3405b0169dae16b812500bc01e355801600b82ca0ca955e4f3838a0fd81f609f402f0078d5600b955e07d402f0078d56005802e62981a20ca806608683ee025402f005801e4f3838a0fe802e22a83ee3a78ba22eb955e118818a55586d61a4a2ea056a04e39a81ca8c98f4a32b9b3600d868e033819a37580620268e565108e3a43c82dd026c01205b40635458eae543402f4f3838a0fb801655580960cd401f005802e34f80620c9801e91a8e69007c06200b8d3e007801602688aa086409b0af80621b6801600b82ca22d83ee0ac801e93a406300b809a22ca12e018409f0458289026c016007802e629806634f821a0fb88b20188097119a289019e4a6893838e2ec833900bc01e00b832a02580160aaa4a6029809e08c80660269afe1d2804200b8016026801e0ca80960aaa4a6029809e08c80666bf874a6da8c820c7817e3768035026c09e019802e007832a02580160aaa4a602983920fd83fa01a8c8216a80aa42e831e0908d3a0e384a222c83560268f8e02b81da067866e01d81a5026de9203aa21202640af1288ab63e3810202e81a502ac01600b801e0ca80960aaa4a6029809e16a8262010409f00b801e0ca809600582aa0e483fa002406700b801e0ca809600582aa0e483fa019858e0024067027802e007832a02580160aaa4a60299b9a6c082626e482921fc817655988421288ef63f380663e790763c3870a0ad8c0e30682c20ee8cd202b40a7005829a0ae8295027c01e005802e0ca80960aa83920fe859e0024097005802e00783ce007802e0058d960ca8af632380a606b83920fd847605880968d58c82010828650f803601d8215025c01602c87661dc9b0500bc01e005802e0e480960aaa3f9025c01e00b81d5023c1c25d3405b246859e049402f04c802e00783fa00288aa0f683ee005a00e0168d2634e8d3634c8d4e0398e9e128808e29982aa0a684fa14587b202780966f89bbe6879b0a6f783123738029025d4ea1fb80965179a266c48312041409f6de9b8a6849b5a02d94ea02784b9023e00e005808e04980aa3a9812a025c7ee265405b22aa00e04c802e00783fa00283da005805a04980961fb815e37d80aa1838ea65ba40970058326007809624086f6057413300b83fa00288aa0fb80161b686ce05780e7005801e05d8126023814e0398d3634c80aa3a9812a1fb945e57387d25d5412b62b9b2e04a875e6cd87ea5d5402f00783fa00288aa00585ae167800200b86da1b380e605d814e650813276b81aa34d8d328348e9e00380aa0dc8ea606f87625d5a0421fa9da106ac016057c7a242e402f005802e3a78e8a0c98e69016c01632081761bd90b900bc8aa803801600783fa00283f60f681aa09f8dfe05d801616785ae22a9dae00b8902077805a05741ab00588aa00783fa00283f60f686f60b181aa82fa0120e341ab16785ae06a813276b9da22f587ea1cd81c106aca660aa84fa1ec804a08a94ea058821254f404b06a9cb27ab9a827a9840a3c2804906fc1be166859e72641bf72b85ae72341a700585aa16781be08c9e9a78a8c9e06941bf16a859e7a041a700582221cd878e3ba99b905fc17e6e240af6e180ae6f4417f6eb858e6f541272469b7a1659b41046d9526538bc1045d8b216898a103ec0fa41e85ae16a9dbd03edb966ee85a26ce40cf02a908902ddb8a3739b8502ac12616785966d4407b23c8dde7a5401f007801601e83423a787a206d407b007902e3a78e868908462010401f0058c7a3a6807a1e7a47223083da0dd88b281580b6353837e08980ce92c801e020800a03e83ea26380a903ec07a22ca05600588c20f683761e78c7a3a6a47202d8226033a4b2020800a007837e30e80aa0a98831033e24265240b70da831e42e80e602da37e0e08be602082722f040b70398f8e069800a02da0d2674858e66b40b7000858e673407b3a68c7a005831a01e83fa22a825e0fb83760df80ce42e80b631da24203981162f0800a000859663c996e65381be6578ea601b87ee517831261e40cf005807a097837e22a83fa35386f61b6854605da00e00280ce43e803202a40cf22a86da151a00e1bd81760df801e02ac042810812d01ecc7a005807a02a90ba8fd81765bd804102ac07a0e18bba2eca2c204688b68158c7a005831a3a68d4e03e836a92c80ce05180aa3e381a605940fb353807a0e183520d58bba22da05631e80160c686f2096826608e817e2ff817628881ee2de8922119909d01ec11a22da05631e80160c68e9a01f837a0aa853e03e8d3a353a0d231c8b022c9800a000859606f825a099a32225f807a65841bf0e081a63e3996103ec0160aa807e04688b68158e9a31e90ba90a8e0292c8c0203e8009046c8b63a68c7a0058b162cc8b9e2e983864df807e14f81f20c990ba90aa3f638080420daa21a25e811a06fa28a36783620ec41f32f98b32) (ReplayFast.packedGroup 6 0x2ac812268c80464318056675804e07990f24234007048800e006800667580e243c944100dc052005827e004800a00b888222d835a07a863a159810e0df8e8e0f080c6029801e27389da04d818a1ed800e02d826a0178122682989a0309a0100ce18a052a04d00bc0520028016637827e220895100ac0162208085008c0da03340132ff8011006d78a26a9509004c092002c01a0048009006c0260148e3200b401300580120209489004c016004802223083ee00a948a006808a522833601d822d00ad44220d9455008c012005802238a8112002817652286ce13e8082022814601a955622a829a00e804a6de9bbe6c287628c3402300880160078d56253824e00040230088016007806e000402300480160f688aa0df80221b68bd601640230df802d004c01600880120b28e3204486da00b40130098022005956605d948a1bc86ce13e8082022814610da2ea8d595560e388aa007829a0d18bba27887b228b802a004809608a92e6073847500ac022005948a0518176020808a007a3568ba86f61bc800a00a806200d402b005883607f803d008c0160028022009948a230879e020808a01d83ee555822e0a68066014802a1ab8eae0989449009c002007402300582ca0cd8e32009801a00c815615ba2ea0078d6e06780b2010a28a3a796262db81fa0c28022404406f38c8e220cd403f00a952a232935900ecbd642f8e39003c03600380aa5dfa51e3f99331003c03629f8a724c8a51e04040033cb800e04f8f2e2ff8002003832a276800a3a1818a3a68bbe035837e10183da23c8bfe00d80e2018807a0048a7a33c9761003cd620008e9a2ef80d63a18e8e3a28bfe3cb846200d800e22a83ee0f680e2018801207d815a5ea944256a973a1f380fd003c0023a38e9a3a1846200d8bbe00389da0358bfe3cb81660388a7e29e809a5d8400f358802d000cd62000871e061802d000cd62000800e0d6802d003c32a3a78d62003802d000cd563588bfe3cb89da0008b162fa8b362e98be66528e9e003800a0f081b203d8e4200f806e0df826a0398cae0be80fa00e809e01880e202e80125ea9a0101bd916165990d00fd94a2f98bfe22a80ae059826a0ec80b9003c0a2263888221f88aa10c973d000c18e05e89ce3cb800e00080a20d6a3ca220887e788400f00383da0d381d201b8a962c0833e80040033cb8d6e27689ce0038e9e810818e05e803e3558bfe11981fa06c826a24b808e00e80023da88b601f900605c820e229407f2ff807d000c26a2768b12000800a0c8859690c80ba658408f03d94ed01fc0ba05940430aa80420ca98a6023811e3a6833a1598d3e0bc88b1010cc7a010807e04290b901fce9a0aa89ce0df80dd010c0420aa8105010c04234f81b1010c2aa010807e09c80ee64b407f0108e9a0aa8ff63588c3636a8da664b994a0de92f1010cd623a6807e0aa8c7a37c8dfa0108116050a45d045cdfa37c8c3a30d807e43e837a2a692f22cd8b326528cc60e5992e120865609b404330d8b2a2b282720108142121992d042cd5600741070df8e91030cea6011406f01b8bea030817a8498b1e082405b0b28059040c03623f9331029c0a6007404b167804903ece160be83a503ac23e06c40e739d83c23938189038c0564ce40df1c49906642991a1689929035c3f685640cf1e189aa57640cb4b389aa4a140bf02f80d6038936e26a929902fc06643b80120f440bb05a803502dc71a06e81c502cc3ee0e240af80483860a7a001010cb262b1819500dc04200d40ab28b8a4e295a1524cc40a7064801e05e818e0d686da2ff888222d810e0df803a1d580a62b2800a04298f61d8877665440a700fa14e3948275027c03a00d409b09a8b7a39b8e4a062405b0168919011c04602693760359471026c04641380e2019403b00ea359025c0660b582da4a5408f027828a16a85ae65140674a0805702688b201581762ff800a03d80160078d62355809602394ce029806603e40a70ef8eae4209279026c01e02683c2062408f0258836023409b01580f609a812230d846611d81762ff800a005801e358809609f8836023835a0b98e8e40b8882037882a803863a18d856618b9272026a24e273818e032810a63d87621dd8119026cab240b82ae0df8ae610c89e20f78baa2e782d2026927a02f938a4db92ce1f48139026d02e38981e20eb99d5015cbfe002801602686ce1bd83c20258836023835a0b98e8e22a801e20aa00e062805608f409b0298cf631b8bfe0028052005809606d88360268e9d029cbfe00280520058e6a0258836026c08e22c88820d680160f0801e355818a08f8b122c582f604283ce89340970ea9331023d35a3ab9355019c1523684053358801d00bcbfe0f0802e3a6801e3558d6e005818201980960938052005800a02688aa01680a60dca01204b9b361fa808d029c016029801e0e3a0be6cd87ea09a9f8e42d8eda6d240a7000870e16598a1026e2ea0058b3a2cd8b9e2e9838a0e388aa82f805a6cd87ba))) (q (q (ReplayFast.packedGroup 2 0x40b992e010a24d001c036014801609f800a00b888222d835a07a863a15980720438e8e0f084660318032007818a49ca15e09a838e40b8ab20ab9f72389a3ce0b48006002835a0e382ae3a392720038782006802211d80560878bf24e8402303481e62958a7a609401b02f8022032400f) (ReplayFast.packedGroup 1 0x8bfe03c8009000cbfe001800a00480160078d56000902e03a8b122c5802a892811d001c00a004801600188b22208026)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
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
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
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
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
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
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  intro h16 h64 h78 h81 h90 h92 h94 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28016 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,21,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1489,(zp true [28,41,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z177,(zp true [7,55] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1019,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1019,Z1019⟩,⟨Z1779,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1779,Z1779⟩,⟨Z2666,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2666,Z2666⟩⟩,⟨⟨Z359,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z359,Z359⟩,⟨Z1160,(zp true [19,41,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2021,(zp false [30,39] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u118 Z2882 118),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,22,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1254,(zp true [22,37,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3399,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,(zb 42 3 (by decide)),Z35,Z35⟩,⟨(R Z932 u81 81),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1542 u14 14) u32 32) u62 62),(zp true [37,38,55] [] 0 0 (by decide)),(R (R (R Z1542 u14 14) u32 32) u62 62),(R (R (R Z1542 u14 14) u32 32) u62 62)⟩,⟨bk113.1.2.1.1.1,(zp false [6,24,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1062,(zp true [14,47,55] [] 0 0 (by decide)),Z1062,Z1062⟩,⟨Z1853,(zp false [17,20] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z384,(zp true [41,55] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1180,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1180,Z1180⟩,⟨Z2054,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,26,41] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1311,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u90 90) u127 127),Z1311,Z1311⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3488,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 54 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z980,(zp true [11,38,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R u96 Z1600 96),(zp false [3,20] [40] 1 0 (by decide)),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨(R u78 Z287 78),(zp true [21,26] [32] 0 1 (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1094 u81 81),(zp true [19,22,41] [] 0 0 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1886,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨Z2795,(zp false [17,18,20] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z403,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z403,Z403⟩,⟨Z1196,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),Z1196,Z1196⟩,⟨Z2076,(zp false [3,20,30] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(zp true [7,37,47] [] 0 0 (by decide)),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1327,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨bk45.1.2.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z997,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z997,Z997⟩,⟨(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),(zp false [6,9] [46] 0 1 (by decide)),(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z331,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z331,Z331⟩,⟨Z1133,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1133,Z1133⟩,⟨Z1970,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1970,Z1970⟩,⟨(R Z2838 u127 127),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,19,37] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1226 u32 32),(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3318,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z773,(zp true [11,14,38] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R Z1411 u92 92),(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 36 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(zp true [11,21,47] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1506,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z1506,Z1506⟩,⟨bk49.1.1.1.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z188,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),Z188,Z188⟩,⟨Z1027,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1027,Z1027⟩,⟨Z1784,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1784,Z1784⟩,⟨(R u124 Z2671 124),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z366,(zp true [35,47] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1164,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1164,Z1164⟩,⟨Z2038,(zp false [3,5,20] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z579,(zp true [7,22,55] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1278,(zp true [22,38,47] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,9,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3432,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z941,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z941,Z941⟩,⟨Z1583,(zp true [37,47,55] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2522,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1067,(zp true [19,21,26] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1862,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1862,Z1862⟩,⟨(R u118 Z2764 118),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z389,(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),Z389,Z389⟩,⟨Z1184,(zp true [21,26,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2058,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2058,Z2058⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,28,41] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1315,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1315,Z1315⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3495,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 9 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z984 u81 81),(zp true [11,41,47] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1606 96),(zp false [3,33] [40] 1 0 (by decide)),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2575,(zp false [9,17,24] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z293 78),(zp true [21,47] [32] 0 1 (by decide)),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1098,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1098,Z1098⟩,⟨Z1890,(zp false [20,24] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2809,(zp false [17,18,30] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1201,(zp true [21,38,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2082,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [7,41,47] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1363,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u90 90) u127 127),Z1363,Z1363⟩,⟨bk45.1.2.1.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 63 0 (by decide)),Z154,Z154⟩,⟨Z1001,(zp true [14,21,35] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2650 u60 60),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z342,(zp true [26,28] [32] 0 1 (by decide)),Z342,Z342⟩,⟨(R Z1142 u94 94),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u118 Z1981 118),(zp false [23,39] [46] 0 1 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2847,(zp false [17,23,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z512,(zp true [7,19,55] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1234,(zp true [22,26,28] [] 0 0 (by decide)),Z1234,Z1234⟩,⟨Z2175,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨Z3324,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z804 78),(zp true [11,19,22] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1427,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1427,Z1427⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z906,(zp true [11,22,26] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R Z1513 u94 94),(zp true [35,37,55] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2505 49),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,(zp true [11,41] [32] 0 1 (by decide)),Z192,Z192⟩,⟨(R Z1036 u92 92),(zp true [14,26,55] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2677,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2677,Z2677⟩⟩,⟨⟨Z376,(zp true [37,47] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1168,(zp true [21,22,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2046,(zp false [3,5,39] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2942,(zp false [17,39,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3437,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z960,(zp true [11,35,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1587,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1587,Z1587⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z263,(zp true [14,55] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1077,(zp true [19,21,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1873,(zp false [17,39] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z394,(zp true [7,11,22] [] 0 0 (by decide)),Z394,Z394⟩,⟨Z1188,(zp true [21,28,41] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2062,(zp false [3,17,51] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u124 Z3092 124),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,37] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1319,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3501,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 57 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z989,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z989,Z989⟩,⟨Z1615,(zp false [5,17] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z305,(zp true [22,35] [32] 0 1 (by decide)),Z305,Z305⟩,⟨Z1106,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1106,Z1106⟩,⟨bk109.1.1.2.1.2,(zp false [20,30] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2817,(zp false [17,20,24] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,14,47] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1208,(zp true [21,47,55] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2094,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),Z2094,Z2094⟩,⟨(R u64 Z3216 64),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1385,(zp true [26,28,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [7,19] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1005,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1005,Z1005⟩,⟨Z1746,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1746,Z1746⟩,⟨(R Z2654 u60 60),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z349,(zp true [26,55] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1151,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z1151,Z1151⟩,⟨(R Z1991 u110 110),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u64 Z2858 64),(zp false [17,24,54] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [7,21,28] [] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1239,(zp true [22,28,47] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2179,(zp false [3,39,51] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3357,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z809 96),(zp true [11,19,35] [] 0 0 (by decide)),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R Z1439 u32 32) u60 60),(zp true [28,35,38] [] 0 0 (by decide)),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 30 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z922,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z922,Z922⟩,⟨(R Z1517 u94 94),(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,20,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1040 u92 92),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1833,Z1833⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z380,(zp true [38,47] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1176,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1176,Z1176⟩,⟨Z2050,(zp false [3,9,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2972 u60 60) u62 62),(zp false [18,20,30] [] 0 0 (by decide)),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1306 u81 81),(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3463,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z969,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z969,Z969⟩,⟨Z1591,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z275 78),(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1089 u81 81),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1879,(zp false [18,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z398,(zp true [7,11,38] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1192,(zp true [21,35,37] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2066,(zp false [3,18,39] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [7,35,55] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1323,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z993,(zp true [14,19,28] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),(zp false [5,23] [40] 1 0 (by decide)),(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128)⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z320,(zp true [22,55] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1124,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1124,Z1124⟩,⟨Z1943,(zp false [20,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2832,(zp false [17,20,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z475,(zp true [7,19,22] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1220,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1220,Z1220⟩,⟨Z2100,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2100,Z2100⟩,⟨(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u60 60) u62 62) 64)⟩⟩,⟨⟨Z758,(zp true [11,14,22] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R Z1407 u92 92),(zp true [26,35,55] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [7,28] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1009,(zp true [14,22,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1768,(zp false [9,17] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R u124 Z2662 124),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,(zp true [28,38] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1156,(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),Z1156,Z1156⟩,⟨Z2008,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2008,Z2008⟩,⟨(R u118 Z2869 118),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,21,55] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u96 Z1244 96),(zp true [22,35,47] [] 0 0 (by decide)),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2204 u110 110),(zp false [5,6,39] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3388,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z816 78),(zp true [11,19,55] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1471,(zp true [28,37,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u64 Z2449 64),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(zb 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 35 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,21,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1490,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1490,Z1490⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z182,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),Z182,Z182⟩,⟨Z1021,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1021,Z1021⟩,⟨Z1780,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,(zp true [35,37] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1161,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1161,Z1161⟩,⟨Z2022,(zp false [33,39] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2885,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,37] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1255,(zp true [22,37,55] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3401,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3401,Z3401⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z933 u81 81) u90 90),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R (R Z1543 u14 14) u32 32) u62 62),(zp true [37,41,47] [] 0 0 (by decide)),(R (R (R Z1543 u14 14) u32 32) u62 62),(R (R (R Z1543 u14 14) u32 32) u62 62)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1063,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1063,Z1063⟩,⟨Z1856,(zp false [17,23] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z385,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z385,Z385⟩,⟨Z1181,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1181,Z1181⟩,⟨Z2055,(zp false [3,17,18] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z618,(zp true [7,26,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1312,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3489,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z981,(zp true [11,38,47] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R u96 Z1601 96),(zp false [3,23] [46] 0 1 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z288 78),(zp true [21,28] [32] 0 1 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1095,(zp true [19,22,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1887,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1887,Z1887⟩,⟨Z2796,(zp false [17,18,23] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z404,(zp true [7,14,19] [] 0 0 (by decide)),Z404,Z404⟩,⟨Z1197,(zp true [21,37,47] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2078,(zp false [3,20,33] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(zp true [7,37,55] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1360,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u90 90) u127 127),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(zp false [5,20,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z998,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [6,15] [40] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z333,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z333,Z333⟩,⟨(R u118 Z1134 118),(zp true [19,28,47] [] 0 0 (by decide)),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1972 118),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R Z2839 u127 127),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,19,38] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1227 u32 32),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3319,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z774,(zp true [11,14,41] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1415,(zp true [26,38,55] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z898,(zp true [11,21,55] [] 0 0 (by decide)),Z898,Z898⟩,⟨Z1507,(zp true [35,37,38] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,17,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [11,26] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1028,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u90 90) u127 127),Z1028,Z1028⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2672 124),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z369,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z369,Z369⟩,⟨Z1165,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨Z2041,(zp false [3,5,23] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1279,(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),Z1279,Z1279⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3433,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z957,(zp true [11,28,47] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1584,(zp true [38,41,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1068,(zp true [19,21,28] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1863,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z390,(zp true [7,11,14] [] 0 0 (by decide)),Z390,Z390⟩,⟨Z1185,(zp true [21,26,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2059,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2059,Z2059⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,28,47] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1316,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u127 127),Z1316,Z1316⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3496,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,(zb 57 0 (by decide)),Z88,Z88⟩,⟨(R Z985 u81 81),(zp true [11,41,55] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1609,(zp false [3,39] [40] 1 0 (by decide)),Z1609,Z1609⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z296,(zp true [21,55] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1100,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨bk45.1.1.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2810,(zp false [17,18,39] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z429,(zp true [7,14,26] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1202,(zp true [21,41,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2083,(zp false [3,23,33] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨bk109.2.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z724,(zp true [7,41,55] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1365,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 63 5 (by decide)),Z158,Z158⟩,⟨Z1002,(zp true [14,21,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2651,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z345,(zp true [26,37] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1148,(zp true [19,35,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1982,(zp false [23,51] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨(R u64 Z2848 64),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u96 Z1235 96),(zp true [22,26,47] [] 0 0 (by decide)),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2176,(zp false [3,30,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3327,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1434 u32 32),(zp true [26,47,55] [] 0 0 (by decide)),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z907,(zp true [11,22,35] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R Z1514 u94 94),(zp true [35,38,47] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.1.1.2.1,(zp false [6,18,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z193,(zp true [11,47] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R Z1037 u92 92),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2681,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),(zp true [37,55] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1169,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1169,Z1169⟩,⟨Z2047,(zp false [3,5,54] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2946,(zp false [17,39,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z596,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z596,Z596⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [22,47,55] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3439,(zp false [24,30,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z962,(zp true [11,35,41] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1588,(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),Z1588,Z1588⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1082,(zp true [19,21,55] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1875,(zp false [17,39] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z395,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z395,Z395⟩,⟨Z1189,(zp true [21,28,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2063,(zp false [3,18,23] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R (R u124 Z3099 124) u128 128),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,35,38] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1320,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1320,Z1320⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3503,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 2 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z990,(zp true [14,19,21] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R Z1624 u127 127),(zp false [5,17] [46] 0 1 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.2.1.2.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z308,(zp true [22,37] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1107,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1107,Z1107⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2819,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,14,55] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1211,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1211,Z1211⟩,⟨Z2097,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2097,Z2097⟩,⟨(R u64 Z3220 64),(zp false [20,24,30] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1397,(zp true [26,28,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk109.2.1.1.1.2,(zp false [5,23,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [7,22] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1006,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1006,Z1006⟩,⟨Z1754,(zp false [6,30] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨(R u124 Z2659 124),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z350,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Z350,Z350⟩,⟨Z1152,(zp true [19,37,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1996,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1996,Z1996⟩,⟨(R u64 Z2860 64),(zp false [17,24,57] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,21,35] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u96 Z1241 96),(zp true [22,28,55] [] 0 0 (by decide)),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2201,(zp false [3,39,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3372,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u96 Z811 96),(zp true [11,19,37] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1466,(zp true [28,35,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,39,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 30 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z925,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z925,Z925⟩,⟨Z1524,(zp true [35,47,55] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1041 u92 92),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1837,Z1837⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z381,(zp true [38,55] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1177,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1177,Z1177⟩,⟨Z2051,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,⟨(R u126 (R u124 Z2973 124) 126),(zp false [18,20,39] [] 0 0 (by decide)),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1308,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1308,Z1308⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3464,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z970,(zp true [11,37,41] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1592,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1592,Z1592⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z281 78),(zp true [19,47] [32] 0 1 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1090 u81 81),(zp true [19,22,35] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1882,(zp false [18,20] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z399,(zp true [7,11,41] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1193,(zp true [21,35,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2067,(zp false [3,18,51] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(zp false [18,30,39] [] 0 0 (by decide)),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1324,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 7 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z994,(zp true [14,19,35] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),(zp false [5,23] [46] 0 1 (by decide)),(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128)⟩,⟨bk113.2.1.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z323,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),Z323,Z323⟩,⟨(R u118 Z1125 118),(zp true [19,26,28] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1965,(zp false [20,54] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2834 u127 127),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1222 u32 32),(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2101,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2101,Z2101⟩,⟨(R u64 (R (R (R Z3287 u32 32) u60 60) u62 62) 64),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R (R (R Z3287 u32 32) u60 60) u62 62) 64),(R u64 (R (R (R Z3287 u32 32) u60 60) u62 62) 64)⟩⟩,⟨⟨Z764,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z764,Z764⟩,⟨(R Z1408 u92 92),(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [7,37] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1015,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1015,Z1015⟩,⟨Z1770,(zp false [9,17] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨(R u124 Z2663 124),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z354,(zp true [28,41] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1157,(zp true [19,38,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2017,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2017,Z2017⟩,⟨(R u118 Z2870 118),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 Z1245 96),(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2206 u110 110),(zp false [5,6,54] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3392,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u96 (R u78 Z817 78) 96),(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨Z1472,(zp true [28,38,47] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨(R Z2457 u16 16),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,21,35] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1492,(zp true [28,47,55] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z185,(zp true [11,14] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1022,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1022,Z1022⟩,⟨Z1781,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z363,(zp true [35,38] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1162,(zp true [19,47,55] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2026,(zp false [39,54] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R Z2891 u128 128),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z559,(zp true [7,22,41] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1275,(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),Z1275,Z1275⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,9,30] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3412,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 44 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R Z934 u81 81) u90 90),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u90 90) u127 127),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R (R Z1545 u14 14) u32 32) u62 62),(zp true [37,41,55] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u32 32) u62 62),(R (R (R Z1545 u14 14) u32 32) u62 62)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1064,(zp true [19,21,22] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1858,(zp false [17,23] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z386,(zp true [47,55] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1182,(zp true [21,26,28] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2056,(zp false [3,17,20] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [18,23,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,26,55] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1313,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨(R u107 Z2241 107),(zp false [5,17,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3491,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 54 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z982,(zp true [11,38,55] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u96 Z1603 96),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z290 78),(zp true [21,47] [16] 0 0 (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1096,(zp true [19,22,55] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1888,(zp false [20,23] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2797,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨Z405,(zp true [7,14,21] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1199,(zp true [21,37,55] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2079,(zp false [3,20,39] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [20,23,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(zp true [7,38,47] [] 0 0 (by decide)),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1361,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 62 4 (by decide)),Z139,Z139⟩,⟨Z999,(zp true [14,21,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2628,(zp false [9,24,39] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z334,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z334,Z334⟩,⟨(R u118 Z1137 118),(zp true [19,28,55] [] 0 0 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1975 118),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2840,(zp false [17,23,39] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,19,41] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 Z1229 96),(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3320,(zp false [20,30,39] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z775,(zp true [11,14,55] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1416,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1416,Z1416⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z904,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),Z904,Z904⟩,⟨Z1509,(zp true [35,37,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,17,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zp true [11,28] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1031,(zp true [14,26,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2673,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z372,(zp true [37,38] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1166,(zp true [21,22,28] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2043,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1292,(zp true [22,41,47] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3434,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z958,(zp true [11,28,55] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1585,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1070,(zp true [19,21,35] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1866,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1866,Z1866⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z391,(zp true [7,11,19] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1186,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1186,Z1186⟩,⟨Z2060,(zp false [3,17,30] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,28,55] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1317,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨bk43.2.1.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3498,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 57 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z986 u81 81),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1610,(zp false [3,39] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z300,Z300⟩,⟨Z1101,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1101,Z1101⟩,⟨Z1913,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1913,Z1913⟩,⟨Z2811,(zp false [17,18,51] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,14,35] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1204,(zp true [21,41,55] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2085,(zp false [3,23,39] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u126 (R u118 Z3189 118) 126),(zp false [20,23,54] [] 0 0 (by decide)),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1371,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u127 127),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,11] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1003,(zp true [14,21,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1731,(zp false [6,23] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2652 u60 60),(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z347,(zp true [26,38] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1149,(zp true [19,35,47] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u118 Z1985 118),(zp false [23,54] [46] 0 1 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u64 Z2849 64),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u96 Z1236 96),(zp true [22,26,55] [] 0 0 (by decide)),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2177,(zp false [3,30,51] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3339,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u96 (R u78 Z806 78) 96),(zp true [11,19,26] [] 0 0 (by decide)),(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z908,(zp true [11,22,47] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R Z1515 u94 94),(zp true [35,38,55] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z194,(zp true [11,55] [16] 0 0 (by decide)),Z194,Z194⟩,⟨Z1038,(zp true [14,28,55] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1172,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1172,Z1172⟩,⟨Z2048,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2048,Z2048⟩,⟨(R (R Z2968 u60 60) u62 62),(zp false [18,20,23] [] 0 0 (by decide)),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z602,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z602,Z602⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3460,(zp false [24,33,39] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z967,(zp true [11,35,47] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1589,(zp true [41,47,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z270,(zp true [19,21] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1083,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1083,Z1083⟩,⟨Z1876,(zp false [17,51] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨(R u118 Z2776 118),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z396,(zp true [7,11,35] [] 0 0 (by decide)),Z396,Z396⟩,⟨Z1190,(zp true [21,28,55] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2064,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2064,Z2064⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,35,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1321,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u90 90) u127 127),Z1321,Z1321⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3506,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 8 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z991,(zp true [14,19,22] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u96 Z1659 96),(zp false [5,20] [40] 1 0 (by decide)),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z309,(zp true [22,41] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1109,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1109,Z1109⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2820,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨Z455,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z455,Z455⟩,⟨Z1213,(R (zp true [21,55,62] [] 0 0 (by decide)) u127 127),Z1213,Z1213⟩,⟨Z2098,(zp false [3,24,39] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨Z3237,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z750,(zp true [11,14,19] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1398,(zp true [26,28,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),Z165,Z165⟩,⟨Z1007,(zp true [14,22,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1755,(zp false [6,39] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨Z2660,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩⟩,⟨⟨Z351,(zp true [28,35] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1154,(zp true [19,37,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2002,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2002,Z2002⟩,⟨(R Z2863 u54 54),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,41] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u96 Z1242 96),(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2202 u110 110),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3373,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z814 78),(zp true [11,19,41] [] 0 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1467,(zp true [28,35,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,9,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 42 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z930 u81 81) u90 90),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk113.1.1.2.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,21] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1044,(zp true [14,37,55] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1849,(zp false [17,18] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z382,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z382,Z382⟩,⟨Z1178,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1178,Z1178⟩,⟨Z2052,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2052,Z2052⟩,⟨(R u126 Z2978 126),(zp false [18,23,24] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,25,62] [] 0 0 (by decide)) u90 90) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1309,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1309,Z1309⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3465,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z971,(zp true [11,37,47] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R Z1594 u32 32),(zp false [3,17] [40] 1 0 (by decide)),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨(R u78 Z282 78),(zp true [19,55] [32] 0 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1091 u81 81),(zp true [19,22,37] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1884,(zp false [18,23] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R u118 Z2783 118),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z400,(zp true [7,11,47] [] 0 0 (by decide)),Z400,Z400⟩,⟨Z1194,(zp true [21,35,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2068,(zp false [3,20,23] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(zp false [18,39,51] [] 0 0 (by decide)),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [7,37,38] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1325,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u127 127),Z1325,Z1325⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [5,20,30] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z995,(zp true [14,19,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R u96 (R Z1675 u94 94) 96) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z328,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z328,Z328⟩,⟨(R u118 Z1128 118),(zp true [19,26,47] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1967 u54 54),(zp false [20,54] [46] 0 1 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R Z2835 u127 127),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,19,26] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1223 u32 32),(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u60 60) u62 62) 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R (R (R Z3290 u32 32) u60 60) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u60 60) u62 62) 64)⟩⟩,⟨⟨Z767,(zp true [11,14,35] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R Z1409 u92 92),(zp true [26,37,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [7,38] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1016,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1016,Z1016⟩,⟨Z1774,(zp false [9,20] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨Z2664,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z2664,Z2664⟩⟩,⟨⟨Z356,(zp true [28,47] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1158,(zp true [19,38,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2018,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2018,Z2018⟩,⟨(R u118 Z2878 118),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u96 Z1247 96),(zp true [22,37,38] [] 0 0 (by decide)),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,9,17] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3393,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u96 (R u78 Z819 78) 96),(zp true [11,21,22] [] 0 0 (by decide)),(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨Z1477,(zp true [28,38,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R (R Z2482 u110 110) u128 128),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 35 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z883,(zp true [11,21,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1503,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1503,Z1503⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z187,(zp true [11,22] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1025,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1025,Z1025⟩,⟨Z1782,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1782,Z1782⟩,⟨Z2670,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨Z365,(zp true [35,41] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1163,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1163,Z1163⟩,⟨Z2032,(zp false [3,5,17] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2893,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z565,(zp true [7,22,47] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1276,(zp true [22,38,41] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R u43 Z2225 43),(zp false [5,9,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3415,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 44 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z936,(zp true [11,26,55] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1572,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1065,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨Z1859,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1859,Z1859⟩,⟨(R u126 (R u118 Z2762 118) 126),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z387,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z387,Z387⟩,⟨Z1183,(zp true [21,26,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2057,(zp false [3,17,23] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [18,23,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1314,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1314,Z1314⟩,⟨Z2242,(zp false [5,17,51] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3493,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 55 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z983 u81 81),(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1604 96),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z291 78),(zp true [21,47] [32] 0 0 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1097,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1097,Z1097⟩,⟨Z1889,(zp false [20,23] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2807,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z406,(zp true [7,14,22] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1200,(zp true [21,38,47] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2081,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2081,Z2081⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [20,23,33] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(zp true [7,38,55] [] 0 0 (by decide)),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1362,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1362,Z1362⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 5 (by decide)),Z141,Z141⟩,⟨Z1000,(zp true [14,21,28] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2647,(zp false [9,24,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z335,(R (R (zp true [25,62] [32] 0 1 (by decide)) u90 90) u127 127),Z335,Z335⟩,⟨(R u118 Z1140 118),(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1979 118),(zp false [23,39] [40] 1 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u64 Z2845 64),(zp false [17,23,51] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [7,19,47] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 Z1232 96),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u90 90) u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2155,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨Z3322,(zp false [20,30,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z776,(zp true [11,19,21] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1421,(zp true [26,41,55] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z905,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z905,Z905⟩,⟨Z1510,(zp true [35,37,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(zp true [11,38] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1034,(zp true [14,26,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 Z2674 124),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [37,41] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1167,(zp true [21,22,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2044,(zp false [3,5,30] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z589,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z589,Z589⟩,⟨Z1293,(zp true [22,41,55] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3436,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 47 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z959,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z959,Z959⟩,⟨Z1586,(zp true [38,47,55] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z247,(zp true [14,47] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1076,(zp true [19,21,41] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1869,(zp false [17,30] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z393,(zp true [7,11,21] [] 0 0 (by decide)),Z393,Z393⟩,⟨Z1187,(zp true [21,28,35] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2061,(zp false [3,17,39] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u124 Z3080 124),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1318,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3500,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 57 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z988 u81 81),(zp true [11,47,55] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1612,(zp false [5,6] [46] 0 1 (by decide)),Z1612,Z1612⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z302,(zp true [22,28] [32] 0 1 (by decide)),Z302,Z302⟩,⟨Z1103,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1103,Z1103⟩,⟨bk109.1.1.2.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2812,(zp false [17,20,23] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,41] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1207,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1207,Z1207⟩,⟨Z2087,(zp false [3,23,51] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(zp false [20,23,57] [] 0 0 (by decide)),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,47,55] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1383,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u90 90) u127 127),Z1383,Z1383⟩,⟨bk109.2.1.1.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [7,14] [32] 0 1 (by decide)),Z160,Z160⟩,⟨Z1004,(zp true [14,21,55] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1742,(zp false [6,23] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨(R Z2653 u60 60),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z348,(zp true [26,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1150,(zp true [19,35,55] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u118 Z1988 118),(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u64 Z2857 64),(zp false [17,24,39] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [7,21,26] [] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u96 Z1238 96),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2178,(zp false [3,33,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3351,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z807 78),(zp true [11,19,28] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1438 u32 32) u60 60),(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,30,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z921,(zp true [11,22,55] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R Z1516 u94 94),(zp true [35,41,55] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,55] [32] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1039 u92 92),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1175,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1175,Z1175⟩,⟨Z2049,(zp false [3,6,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2970 u60 60),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z609,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z609,Z609⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk107.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3462,(zp false [24,39,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 48 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z968,(zp true [11,35,55] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1590,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),Z1590,Z1590⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [6,30,54] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨(R Z272 u14 14),(zp true [19,22] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1084,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1084,Z1084⟩,⟨Z1877,(zp false [17,54] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z397,(zp true [7,11,37] [] 0 0 (by decide)),Z397,Z397⟩,⟨Z1191,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1191,Z1191⟩,⟨Z2065,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2065,Z2065⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,35,47] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1322,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1322,Z1322⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [5,20,24] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3512,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z992,Z992⟩,⟨(R u96 (R (R Z1672 u92 92) u94 94) 96),(zp false [5,20] [46] 0 1 (by decide)),(R u96 (R (R Z1672 u92 92) u94 94) 96),(R u96 (R (R Z1672 u92 92) u94 94) 96)⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z310,(zp true [22,47] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1112,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1112,Z1112⟩,⟨Z1939,(zp false [20,39] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2823,(zp false [17,20,30] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z459,(zp true [7,19,21] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1217,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1217,Z1217⟩,⟨Z2099,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2099,Z2099⟩,⟨(R u64 Z3272 64),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z752,(zp true [11,14,21] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1400,(zp true [26,28,55] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk109.1.2.2.1.1,(zp false [5,23,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [7,26] [32] 0 1 (by decide)),Z166,Z166⟩,⟨Z1008,(zp true [14,22,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1756,(zp false [6,54] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨Z2661,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2661,Z2661⟩⟩,⟨⟨Z352,(zp true [28,37] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1155,(zp true [19,37,55] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2006,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R u118 Z2867 118),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,47] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1243,(zp true [22,35,41] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨(R Z2203 u110 110),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3378,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u96 (R u78 Z815 78) 96),(zp true [11,19,47] [] 0 0 (by decide)),(R u96 (R u78 Z815 78) 96),(R u96 (R u78 Z815 78) 96)⟩,⟨Z1468,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1468,Z1468⟩,⟨Z2435,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 42 2 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z931 u81 81) u90 90),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R (R Z1541 u32 32) u62 62),(zp true [37,38,47] [] 0 0 (by decide)),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,23,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1057,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1057,Z1057⟩,⟨Z1850,(zp false [17,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨Z383,(zp true [41,47] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1179,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1179,Z1179⟩,⟨Z2053,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2053,Z2053⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,26,28] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1310,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1310,Z1310⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3467,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z979,(zp true [11,37,55] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R u96 Z1599 96),(zp false [3,17] [46] 0 1 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨(R u78 Z284 78),(R (zp true [19,62] [32] 0 1 (by decide)) u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1093 u81 81),(zp true [19,22,38] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1885,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1885,Z1885⟩,⟨Z2787,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨Z402,(zp true [7,11,55] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1195,(zp true [21,35,55] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2069,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2069,Z2069⟩,⟨Z3105,(zp false [20,23,24] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z708 78),(zp true [7,37,41] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1326,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [5,20,33] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 6 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z996,(zp true [14,19,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R (R u96 (R Z1676 u92 92) 96) u128 128),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R (R u96 (R Z1676 u92 92) 96) u128 128),(R (R u96 (R Z1676 u92 92) 96) u128 128)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z330,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z330,Z330⟩,⟨(R u118 Z1131 118),(zp true [19,26,55] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1969 u54 54),(zp false [20,57] [40] 1 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R Z2837 u127 127),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,19,35] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1224,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1224,Z1224⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3317,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z772,(zp true [11,14,37] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R Z1410 u92 92),(zp true [26,37,55] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [7,47] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1018,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1018,Z1018⟩,⟨Z1778,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1778,Z1778⟩,⟨(R u124 Z2665 124),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z357,(zp true [28,55] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1159,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1159,Z1159⟩,⟨Z2020,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u118 Z2879 118),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,22,26] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1250,(zp true [22,37,41] [] 0 0 (by decide)),Z1250,Z1250⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,9,20] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3395,(zp false [23,30,39] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1483,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1483,Z1483⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(zb 35 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
