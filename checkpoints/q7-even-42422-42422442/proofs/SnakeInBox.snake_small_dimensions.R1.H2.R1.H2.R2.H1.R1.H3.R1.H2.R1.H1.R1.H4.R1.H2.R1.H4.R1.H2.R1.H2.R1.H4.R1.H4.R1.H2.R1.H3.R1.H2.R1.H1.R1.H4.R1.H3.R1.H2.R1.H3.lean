import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s29637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 6715371526736136437776) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691372703) (lf 9371810782835944980538) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 1098966279404814348) (lf 6778560549) (lf 6778560549))) (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289447) (lf 9371720692151699734552) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 1071972719187050508) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735147) (lf 792711603769704462) (lf 8523735147) (lf 8523735147))) (node (node (lf 9961593089371192508422) (lf 92369915805724) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040386703) (lf 1117002666804314140) (lf 16040386703) (lf 16040386703)) (node (lf 5436465225) (lf 116010288382000) (lf 5436465225) (lf 5436465225)) (node (lf 8121131113) (lf 765702100364902436) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150449844055423057960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 6125057697579801018376) (lf 16711885013) (lf 16711885013)) (node (lf 3408145) (lf 936842186350624810) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 7527091316375616405520) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581121) (lf 7600977398250670227520) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 747674507984289804) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736881380117200906) (lf 9371846792941266337816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7969930299079227113608) (lf 950357387842568212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860241) (lf 936836693356052500) (lf 860241) (lf 860241))) (node (node (lf 26939175854093) (lf 136352529055772) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 9150341752166807830558) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 116011630624824) (lf 14027399313) (lf 14027399313)) (node (lf 2056427) (lf 8560090981101837107236) (lf 2056427) (lf 2056427))) (node (node (lf 10330428896601853558792) (lf 927848738507571264) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638710399019) (lf 9150404810258172526636) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 7010528434717234380808) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 1044931877553012784) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 9150512881256066826256) (lf 11342766215) (lf 11342766215)) (node (lf 106115624206496) (lf 9371900864724097204300) (lf 106115624206496) (lf 106115624206496)) (node (lf 108807751456828358694338600) (lf 8560081960708442816524) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 878301992559493136) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 774711497837576220) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 950352990869733412) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675403390463279188) (lf 90170691387428) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 97317584773263) (lf 1144003926154002462) (lf 97317584773263) (lf 97317584773263)) (node (lf 11289668611578869858322) (lf 9371783745845017919518) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 972894631594852500) (lf 1044951125986181200) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1148555360443678910) (lf 9003056033251550101540) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3959676955) (lf 1144026468625399884) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 9150503889449974857772) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1769632) (lf 1098953083654176776) (lf 1769632) (lf 1769632)) (node (lf 3227941) (lf 130849266171960) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 6346436649659320827928) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 950363984107126792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056427) (lf 1098955282677465100) (lf 2056427) (lf 2056427))) (node (node (lf 80999653353768227677749252) (lf 774708756306296856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879669903) (lf 1144008871808172060) (lf 11879669903) (lf 11879669903)) (node (lf 43435743043599) (lf 950373881725190182) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 107762877497404) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 900814494413422636) (lf 10403094675) (lf 10403094675)) (node (lf 16375906452) (lf 6862963506918730334248) (lf 16375906452) (lf 16375906452)) (node (lf 1728711) (lf 720654014831771656) (lf 1728711) (lf 1728711)) (node (lf 3547567) (lf 1044926379994873894) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399822) (lf 7600743184681767469072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 9371810780636921724982) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 720657313635139596) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 9002947964452679057476) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 90119) (lf 3244349) (lf 90119) (lf 90119)) (node (lf 864779649745617040) (lf 7527028265980833103888) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200686117023) (lf 9150503897146556252218) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 6567779557548658819084) (lf 15638241445) (lf 15638241445))) (node (node (lf 79790579942186610048679940) (lf 3195253) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 9371765728147973521432) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 950349690858405902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523735119) (lf 882783596854083598) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431691) (lf 107214597963804) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731369614) (lf 1144026463994478620) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388905489) (lf 1044951123838697520) (lf 44535388905489) (lf 44535388905489)) (node (lf 113643491687329514818043960) (lf 8560054952304818077732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893331) (lf 927848738104918074) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 9371846801737359360040) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777817) (lf 738665109706276872) (lf 1777817) (lf 1777817)) (node (lf 3522833) (lf 8560145027595900534826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 11342749829) (lf 9150422809263519252496) (lf 11342749829) (lf 11342749829)) (node (lf 35738356228145) (lf 7822347334334842257472) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577847527) (lf 765688906493804556) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550758539) (lf 9150512885654113337368) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443753096) (lf 950367283447365652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1657385142991847472) (lf 747678906030800916) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 26939175837705) (lf 774706001822973982) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460905) (lf 7084324430306089467934) (lf 12953460905) (lf 12953460905)) (node (lf 1745107) (lf 134154579509304) (lf 1745107) (lf 1745107)) (node (lf 17114816699) (lf 1098968476816965668) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573028832560988168) (lf 1116999922857476160) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 67624059232307) (lf 9150422824656682041388) (lf 67624059232307) (lf 67624059232307)) (node (lf 1663131) (lf 792708304966385672) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 8560172052492199690288) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 12282290311) (lf 756688302966538264) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 9372062995410194464846) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 801717703512834060) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 900812289282998300) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094493458444) (lf 90165524004900) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2007283) (lf 792727003643379754) (lf 2007283) (lf 2007283))) (node (node (lf 97316510998665) (lf 864783498371137576) (lf 97316510998665) (lf 97316510998665)) (node (lf 12550856883) (lf 9150449838557864919070) (lf 12550856883) (lf 12550856883)) (node (lf 778329) (lf 1099005866588143720) (lf 778329) (lf 778329)) (node (lf 991297) (lf 792724797640802342) (lf 991297) (lf 991297))) (node (node (lf 12550627475) (lf 1144027568137027662) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9371873825534146887724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1044909887320457224) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 1098982770468175932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 7379454317788934766616) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 1071972718918615048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 8560226075896518934540) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 864780748853870616) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468647) (lf 954863182198259740) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 950356289807319082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114800375) (lf 134151156957244) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 1116987276527599660) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 9150359772062875484200) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 6272559592575707807752) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 792726996664057898) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282395) (lf 756683904920027152) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956063) (lf 9371864823832450269238) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 6567707499954620760076) (lf 1892515) (lf 1892515)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 9371702673355143708688) (lf 417827) (lf 417827)) (node (lf 12819325087) (lf 9150539925943575281722) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 7231862344203410636812) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 3277175) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044931881915957384) (lf 9150422813661565763608) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485861384) (lf 116008006647822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114718439) (lf 1098956382189092878) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124972175) (lf 107215269134364) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 1117009263874179100) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448525) (lf 116010422599730) (lf 14027448525) (lf 14027448525)) (node (lf 136905708437720) (lf 792723698397610020) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671546515) (lf 1116999922454822970) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023593) (lf 9371900844932887904296) (lf 66524816023593) (lf 66524816023593)) (node (lf 778333) (lf 6494001586253917896712) (lf 778333) (lf 778333)) (node (lf 3227925) (lf 801737494722134064) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 9150449830861283524624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575921) (lf 9371900858127027437632) (lf 4362575921) (lf 4362575921)) (node (lf 15503777959) (lf 8560054939110678544396) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 9372062965723380514840) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 1098994317488193556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 855765297222090772) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 878307491057238046) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318390276241) (lf 9371720695450234617886) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 127557509644348) (lf 1744981) (lf 1744981)) (node (lf 8523800639) (lf 1044925280483246116) (lf 8523800639) (lf 8523800639))) (node (node (lf 119307817394325) (lf 954873083104755784) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550600218) (lf 7600923344060025405484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 7674638242969750470664) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 9003056039848619868208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 918817891967795224) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 950340894362599432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 1044912086343680012) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 15944059559947) (lf 1116982327450206224) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234445) (lf 819749693805658140) (lf 11611234445) (lf 11611234445)) (node (lf 13758980237) (lf 1071972720797663268) (lf 13758980237) (lf 13758980237)) (node (lf 136905641205973) (lf 882798996190953514) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114910844559501) (lf 1116999921246863400) (lf 114910844559501) (lf 114910844559501)) (node (lf 12013838485) (lf 9371846796239801221150) (lf 12013838485) (lf 12013838485)) (node (lf 974919) (lf 6272523563778688778248) (lf 974919) (lf 974919)) (node (lf 3195139) (lf 801731996895559718) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 1144030866671910996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738221912093) (lf 7084387493895012302902) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 7674728314962298044424) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 1044949469739221052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 6715389545532692463640) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 950350790235832332) (lf 13893181639) (lf 13893181639)) (node (lf 1925325) (lf 87970460172302) (lf 1925325) (lf 1925325))) (node (node (lf 918813498284261508) (lf 927848735823216664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819194023) (lf 1116994970222805020) (lf 12819194023) (lf 12819194023)) (node (lf 936862535504150670) (lf 950363986388828202) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880247) (lf 1071984265401319528) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 837769597188259894) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 7822239234749645635624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 8559955857719852957704) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 8560081977201117233194) (lf 3260685) (lf 3260685))) (node (node (lf 855771900802187414) (lf 1116971880478375952) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216672799) (lf 9150539923744552026166) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 738678309214519308) (lf 1990851) (lf 1990851)) (lf 3277107)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 9150359758868735950864) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 7600959383852160712768) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 9002749775282748817420) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994520700901422022666) (lf 9150449835259330035736) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595131529) (lf 950349691261059092) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944145) (lf 8781695092272004923406) (lf 7449944145) (lf 7449944145))) (node (node (lf 13892837519) (lf 113262784528412) (lf 13892837519) (lf 13892837519)) (node (lf 35737416572945) (lf 6715371534432717832222) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448465) (lf 1044951123972915250) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 8781442902787499622436) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 7379517379178834346028) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 679963) (lf 8560036922513145774088) (lf 679963) (lf 679963)) (node (lf 3375385) (lf 1098975073886732336) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 9150485859658302554128) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115624206496) (lf 9371900862525073948744) (lf 106115624206496) (lf 106115624206496)) (node (lf 8121032777) (lf 792710503989641228) (lf 8121032777) (lf 8121032777))) (node (node (lf 2885804043) (lf 107212047613968) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 927828389891653660) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 14161281084) (lf 13893197963) (lf 13893197963)) (node (lf 2007157) (lf 1071938082557100052) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 954852741804097566) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1044951124778221630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204511772910) (lf 8560145024297365651492) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1269787) (lf 954875282128011340) (lf 1269787) (lf 1269787)) (node (lf 138001528610987) (lf 7822320301741961707564) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 7674647250169005228040) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 8560145031993947045938) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 6346391613663047041048) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 950356287525617672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020815994978472) (lf 882782497342455820) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 24740957921293) (lf 89620398440472) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 918828887084204060) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 116009617260582) (lf 13758931085) (lf 13758931085)) (node (lf 2007269) (lf 1044931881311469616) (lf 2007269) (lf 2007269))) (node (node (lf 7674566190327676371080) (lf 864785690750451747) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11946721428) (lf 9150539910550412492830) (lf 11946721428) (lf 11946721428)) (node (lf 1777875) (lf 7010393326728413020168) (lf 1777875) (lf 1777875)) (node (lf 3285391) (lf 1044926379994841126) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038557708) (lf 6198790635077291409424) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1423171021246398492) (lf 7527136373262611120182) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 106994141370981130044981282) (lf 720654015100207116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 1099005860212703292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 7527046284777389129752) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 76971384438796) (lf 1646665) (lf 1646665)) (node (lf 1876141) (lf 765690005736996878) (lf 1876141) (lf 1876141))) (node (node (lf 918828891648401540) (lf 1116999920173121560) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583339) (lf 954868679756480540) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 1071972721200316458) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968363702) (lf 747687702123823140) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10268876933) (lf 1116992774085738550) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161190) (lf 7379562412976084877352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 87970057519112) (lf 5973286937) (lf 5973286937)) (node (lf 3211535) (lf 8560090984400371990570) (lf 3211535) (lf 3211535))) (node (node (lf 10805829785) (lf 7084261372214724771856) (lf 10805829785) (lf 10805829785)) (node (lf 12953575611) (lf 7527136375461634375738) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 87970325954572) (lf 7047258181) (lf 7047258181)) (lf 3178809))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 6862945479326081286160) (lf 10805780625) (lf 10805780625)) (node (lf 140200686117047) (lf 7822320309438543102010) (lf 140200686117047) (lf 140200686117047)) (node (lf 1908965) (lf 6125057699778824273932) (lf 1908965) (lf 1908965))) (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 6863008534118911098904) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1098994316951322636) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 7010555459613533536270) (lf 7449960527) (lf 7449960527))) (node (node (lf 9961593097067841052682) (lf 107213658325020) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040583311) (lf 1144024264971190300) (lf 16040583311) (lf 16040583311)) (node (lf 44535523123217) (lf 950363986791481392) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121131065) (lf 765702100633337892) (lf 8121131065) (lf 8121131065))) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558569) (lf 9371810772940340330536) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 6272631650169745866760) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 1044928579018129450) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 9150404794865009737744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260921) (lf 7822338327135587500096) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577798375) (lf 6494019602851450667020) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550774955) (lf 9150503878454858579992) (lf 12550774955) (lf 12550774955)) (node (lf 8560226109437932765320) (lf 116008409301012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860209) (lf 1044923084413141012) (lf 860209) (lf 860209))) (node (node (lf 26939175854089) (lf 139651063988252) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686313) (lf 9371702681051725103134) (lf 11879686313) (lf 11879686313)) (node (lf 941365585509941392) (lf 116012436029496) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 90163980468260) (lf 2056379) (lf 2056379))) (node (node (lf 10330573011789929414664) (lf 954868685058244672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624193466427) (lf 9371765739143089799212) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056403) (lf 7231889363602151653384) (lf 2056403) (lf 2056403)) (node (lf 3522841) (lf 1071953475719888944) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 9150539902853831098384) (lf 15503532199) (lf 15503532199)) (node (lf 12953452704) (lf 9372062994310682837068) (lf 12953452704) (lf 12953452704)) (node (lf 136904835915977) (lf 8781442889593360089100) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403045515) (lf 878304191582781456) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 819747494782369820) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094493458500) (lf 950356289404665892) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1675405039932047444) (lf 1044925284241702948) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 114909770817679) (lf 1144021518340046878) (lf 114909770817679) (lf 114909770817679)) (node (lf 11289920815357227327522) (lf 7379562407478526738462) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098997070630109332) (lf 1071972723750453328) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1040505) (lf 765703200144965670) (lf 1040505) (lf 1040505))) (node (node (lf 10671579283) (lf 954876381639639118) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 9371864818334892130348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1704096) (lf 855758700152324104) (lf 1704096) (lf 1704096)) (node (lf 3260709) (lf 134148203708472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 950373879711924232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925323) (lf 7231979437793722482700) (lf 1925323) (lf 1925323))) (node (node (lf 81000833945388945089052676) (lf 878296495538143256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468651) (lf 837769590141796380) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465414) (lf 1044951123167608870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800631) (lf 114359947362364) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7084324435803647606824) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 639585917903945736) (lf 2023635) (lf 2023635)) (node (lf 3178761) (lf 1071947978161750054) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777367054) (lf 7822104113566684741648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956091) (lf 9150485880549023481910) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 6124985642184786214924) (lf 1876131) (lf 1876131)) (lf 3506477)))) (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (node (lf 303139) (lf 7600815242275805528080) (lf 303139) (lf 303139)) (node (lf 12819325111) (lf 9371864826031473524794) (lf 12819325111) (lf 12819325111)) (node (lf 2007269) (lf 738667308461096972) (lf 2007269) (lf 2007269))) (node (node (lf 79791760533807327459983364) (lf 3228021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792726454291169416) (lf 7084387477402337886232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135164195684672269221896) (lf 950352989393338382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773485263) (lf 936826793187835918) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956871) (lf 102265520603164) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176731336846) (lf 954876376337989660) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436448785) (lf 1071972721602969648) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554793) (lf 8781415881189735350308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671562903) (lf 954865386523361338) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136297) (lf 9150503887250951602216) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 7231862342004387381256) (lf 16711885001) (lf 16711885001)) (node (lf 3391763) (lf 7674728333653995716650) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 9371783738148436525072) (lf 15369314469) (lf 15369314469)) (node (lf 4362592313) (lf 9150512907644345892928) (lf 4362592313) (lf 4362592313)) (node (lf 16040911047) (lf 7010528436916257636364) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772115115) (lf 9371873814539030609944) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 950373880517230612) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 6494019607249497178132) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 878296495940796446) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879653521) (lf 7379472335485979164702) (lf 11879653521) (lf 11879653521)) (node (lf 1728707) (lf 116011227922492) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 855774093315112996) (lf 2056437) (lf 2056437))) (node (node (lf 10330573028832560971784) (lf 1144019869408149568) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 9371783753541599313964) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 792708305234821128) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 8781532981377116962864) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 774702701744455704) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 9372062998708729348180) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 8560090967907697573900) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 13624500363) (lf 13624500363)) (node (lf 11879686315) (lf 954855485616750620) (lf 11879686315) (lf 11879686315)) (node (lf 12249052440094493409292) (lf 116009483075620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16712114405) (lf 801734202898137130) (lf 16712114405) (lf 16712114405))) (node (node (lf 114908697043081) (lf 878307491728326696) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953267) (lf 9371810767442782191646) (lf 16308953267) (lf 16308953267)) (node (lf 974937) (lf 5460866824533992112136) (lf 974937) (lf 974937)) (node (lf 211114689232960) (lf 792724797909237798) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 12550627467) (lf 1117009266760155220) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 9150539918246993887276) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 1071931485487333384) (lf 942181) (lf 942181)) (node (lf 3227943) (lf 936856480001851452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 7822176175558769311768) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 950340894631034892) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9003056020057410568204) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 878307490654584856) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819243151) (lf 1116992771199516700) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967695) (lf 950357389318963242) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130791) (lf 1044942876427747396) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 1116999921515298860) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170178103) (lf 9371720700947792756776) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023575) (lf 666607515668217864) (lf 2023575) (lf 2023575)) (node (lf 3178765) (lf 792726996932493354) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 774698303697944592) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148511) (lf 7822347328837284118582) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 666609714691473420) (lf 1990891) (lf 1990891)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 9371900854828492554298) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 7674584201973245181964) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044931881915941000) (lf 9371783742546483036184) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035271) (lf 116008006680590) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114718415) (lf 7674701296663068655630) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892722831) (lf 109964249595932) (lf 13892722831) (lf 13892722831)) (node (lf 3288703017) (lf 1144030862041055260) (lf 3288703017) (lf 3288703017)) (node (lf 114912858316945) (lf 950363986925699122) (lf 114912858316945) (lf 114912858316945)) (node (lf 1121531563521933528) (lf 7231916400593078714404) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 1144016570873266234) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 9372062974519473537064) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 747672308692598792) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 8560090987698906873904) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 9371810759746200797200) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 9372062987713613070400) (lf 4362543153) (lf 4362543153)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3178881) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350187) (lf 774706000279355420) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214411) (lf 116009886548010) (lf 13893214411) (lf 13893214411)) (node (lf 16577880243) (lf 882786895388966932) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750796) (lf 900827138461597726) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 6863008537417445982238) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 130856044576828) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735103) (lf 1071946878650122276) (lf 8523735103) (lf 8523735103))) (node (node (lf 720660063086346376) (lf 954873085252239432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 8560081958509419560968) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 855781789896474674) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 954846689523630104) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 116009215262728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425576) (lf 1071933684510556172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 24740152582155) (lf 1116999919636250640) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318390243469) (lf 837764092583575580) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 950352991003951142) (lf 14027432133) (lf 14027432133)) (node (lf 16712114405) (lf 1044928582776586282) (lf 16712114405) (lf 16712114405))) (node (node (lf 114909770817673) (lf 1144021519011135528) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443138213) (lf 9150503881753393463326) (lf 16443138213) (lf 16443138213)) (node (lf 581655) (lf 6493884492663606050824) (lf 581655) (lf 581655)) (node (lf 3219847) (lf 801731997163995174) (lf 3219847) (lf 3219847))) (node (node (lf 10478164980977407000588) (lf 1144050655733727352) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658630518499585654812) (lf 9150422830154240180278) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 942187) (lf 8560226073697495678984) (lf 942187) (lf 942187)) (node (lf 3457321) (lf 1071971067906097212) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 6862963498122637312024) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 950352989259120652) (lf 15503794375) (lf 15503794375)) (node (lf 1925293) (lf 6272631653468280750094) (lf 1925293) (lf 1925293))) (node (node (lf 7527046280383705464964) (lf 954852741401444376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11476983951) (lf 1144016568389681180) (lf 11476983951) (lf 11476983951)) (node (lf 1071971074416656526) (lf 950367284923760682) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114783975) (lf 6272640672762163413028) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981046451145187332) (lf 878304194132918326) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407757334) (lf 9150404808059149271080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 8781316786604770230280) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 8781442906086034505770) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802187406) (lf 1143993478645252112) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11732696719620923932726) (lf 9371900852629469298742) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 8929278100447367282850) (lf 765699906978791436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9371720687753653223440) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 7822320312737077985344) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 6272640659568023879692) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 9371810764144247308312) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668971721) (lf 950350790772703252) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944113) (lf 765699907515662356) (lf 7449944113) (lf 7449944113))) (node (node (lf 7600770206283894702214) (lf 116559171977244) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 6862945487022662680606) (lf 4362477609) (lf 4362477609)) (node (lf 14027432137) (lf 1071972721737187378) (lf 14027432137) (lf 14027432137)) (node (lf 8523833403) (lf 9002803831672416895012) (lf 8523833403) (lf 8523833403))) (node (node (lf 6715326495144419672198) (lf 918839888039215168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308769138242289688) (lf 7527091331768779194412) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1007691) (lf 6494019600652427411464) (lf 1007691) (lf 1007691)) (node (lf 3408153) (lf 855780690384879664) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 9371846788543219826704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953567408) (lf 9372062992111659581512) (lf 12953567408) (lf 12953567408)) (node (lf 8121032745) (lf 792710504258076684) (lf 8121032745) (lf 8121032745))) (node (node (lf 9597722763) (lf 878288798419763216) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 954849988058529820) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 127557510103144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528306159701) (lf 1098959680723976212) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114908697059469) (lf 954870333990141982) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284424723) (lf 7379535385880762466334) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974708232082422267924) (lf 1071972722542493758) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204511772862) (lf 7674728330355460833316) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 2080612379) (lf 954875284275494988) (lf 2080612379) (lf 2080612379)) (node (lf 102816351084699) (lf 9150485875051465343020) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564335777) (lf 74770817679368) (lf 14564335777) (lf 14564335777)) (node (lf 3522847) (lf 107756703416376) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 7822131139562495524888) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 950357387037261832) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 936825693676208140) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 107212584484888) (lf 42333143965709) (lf 42333143965709)) (node (lf 792728653582860428) (lf 927836086473162780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 116009617293350) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007253) (lf 97867272781874) (lf 2007253) (lf 2007253))) (node (node (lf 7674638247921714299016) (lf 864785697394393132) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16376021156) (lf 9371900839435329765406) (lf 16376021156) (lf 16376021156)) (node (lf 1777863) (lf 7231754255613330292744) (lf 1777863) (lf 1777863)) (node (lf 3293443) (lf 855775192826740774) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 6346364587667236257808) (lf 1302559) (lf 1302559)) (node (lf 1423172670715166748) (lf 7600923349557583544374) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1892581) (lf 6051171644292049518604) (lf 1892581) (lf 1892581)) (node (lf 3260715) (lf 1099009158747635772) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121824421) (lf 7600833261072361553944) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 116007872430092) (lf 57729259987013) (lf 57729259987013)) (node (lf 1679533) (lf 765690006005432334) (lf 1679533) (lf 1679533))) (node (node (lf 1171471) (lf 1144003925751349272) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 1116998268757737500) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 1098994318964588586) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 14295441557) (lf 1116999922186387510) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220161174) (lf 7527136365566029725736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 936836692550746120) (lf 8120901657) (lf 8120901657)) (node (lf 3244303) (lf 93462515351594) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910161) (lf 9150296708473952649232) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405471) (lf 7600923351756606799930) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 882793497290637324) (lf 7047258149) (lf 7047258149)) (lf 3211577))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (node (lf 12953329817) (lf 7084306408210998558736) (lf 12953329817) (lf 12953329817)) (node (lf 12953575583) (lf 9371846811632964010042) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 6272631652368769122316) (lf 16443580645) (lf 16443580645))) (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121808009) (lf 7084369463003828371480) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 950340894765252622) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 78069352562702) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593097067841052678) (lf 94568939094044) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176731369638) (lf 927853678659469340) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5436465169) (lf 950367285326413872) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077753) (lf 7010528450110397169700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 7822320299542938452008) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777865) (lf 6493992579054663139336) (lf 1777865) (lf 1777865)) (node (lf 3457297) (lf 1071950177185005610) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 9371765723749927010320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260913) (lf 9150503900445091135552) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257863) (lf 6567806579146423091212) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234443) (lf 9371864807339775852568) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 116008409333780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047094321) (lf 1071944682177413140) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898505) (lf 774706000279396382) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460909) (lf 6715389548831227346974) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 127557509644344) (lf 696403) (lf 696403)) (node (lf 17114816755) (lf 855774093315080228) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33539064487979) (lf 7084387488397454164012) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 7674611221371986198536) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 1098975073886765104) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 9371900831738748370960) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 9150539936938691559502) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 9002803818478277361676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 11068262641749675245580) (lf 837761893560287260) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344237589254090412032012) (lf 950357388916310052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712114419) (lf 765703206855852070) (lf 16712114419) (lf 16712114419))) (node (node (lf 114910844559503) (lf 837761900606865448) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289920813158002606098) (lf 7600923336363444011038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9002984002601856041108) (lf 1098994321514725456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817025) (lf 7010528451209908797478) (lf 8523817025) (lf 8523817025))) (node (node (lf 10671579275) (lf 954876383787122766) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998013082) (lf 7822347323339725979692) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14497218720) (lf 882780298319200264) (lf 14497218720) (lf 14497218720)) (node (lf 3309861) (lf 882809985133166652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 6862945483724127797272) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 1044909887320645640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925291) (lf 7674728317161321299980) (lf 1925291) (lf 1925291))) (node (node (lf 81000834017446539126980612) (lf 878301993096364056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243175) (lf 918834384642424860) (lf 12819243175) (lf 12819243175)) (node (lf 100948774286038799349235726) (lf 1071972720931880998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 113039213253971786519593014) (lf 127554087092284) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12013756563) (lf 954857689941966892) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930803) (lf 7600833269868454576168) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 7674485120582419595272) (lf 1728663) (lf 1728663)) (node (lf 3227913) (lf 1098969576328626214) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 9150269686876188377104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 9371846809433940754486) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351)) (lf 3178801)))) (node (node (node (node (lf 155659) (lf 3162431) (lf 155659) (lf 155659)) (node (lf 319523) (lf 7822176171160722800656) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 9150512904345811009594) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876165) (lf 738667308729532428) (lf 1876165) (lf 1876165))) (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 7379535382582227583000) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527523827993837576) (lf 950356287928270862) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17114718443) (lf 1044913185855340558) (lf 17114718443) (lf 17114718443))) (node (node (lf 113809185431687) (lf 107214866432028) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176328683662) (lf 1117005965339246620) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436416017) (lf 1098994319367241776) (lf 5436416017) (lf 5436416017)) (node (lf 1121531563521933528) (lf 6567833613938326896676) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893319) (lf 954870335869190202) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 9150512894450206359592) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 7674584199774221926408) (lf 14564270233) (lf 14564270233)) (node (lf 3178773) (lf 8560172049193664806954) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 7527136352371890192400) (lf 11611185285) (lf 11611185285)) (node (lf 35738222010417) (lf 9371873836529263165504) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 7231889365801174908940) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399558) (lf 3473791) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 9150539907251877609496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 1044951121959649300) (lf 5302231115) (lf 5302231115)) (node (lf 7852679219) (lf 765693304540315668) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398541) (lf 878304192522305566) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460881) (lf 7822194193255813709854) (lf 12953460881) (lf 12953460881)) (node (lf 1990867) (lf 116011630624828) (lf 1990867) (lf 1990867)) (node (lf 2048244) (lf 882795691481989156) (lf 2048244) (lf 2048244))) (node (node (lf 88520954929301) (lf 1144021520621748288) (lf 88520954929301) (lf 88520954929301)) (node (lf 67624193450035) (lf 7379562415175108132908) (lf 67624193450035) (lf 67624193450035)) (node (lf 137453047988378) (lf 7010555456314998652936) (lf 137453047988378) (lf 137453047988378)) (node (lf 3490077) (lf 8560226095687728234544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 837753097467166744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 950336496316022792) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 76969840934924) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 954852740864573456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1116985074618007580) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432139) (lf 950363985986175012) (lf 14027432139) (lf 14027432139)) (node (lf 16712114389) (lf 93469226237994) (lf 16712114389) (lf 16712114389))) (node (node (lf 97317584773261) (lf 954870334661230632) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550824083) (lf 7822320294045380313118) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 720652915320127496) (lf 729111) (lf 729111)) (node (lf 3162371) (lf 7674638259462424887334) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 1117009268907638868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026781) (lf 9371900847131911159852) (lf 35738222026781) (lf 35738222026781)) (node (lf 827427) (lf 1098953083654209544) (lf 827427) (lf 827427)) (node (lf 3260711) (lf 1044942872669356092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 9150341748868272947224) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 116009215295500) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 666610814203101198) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552868493) (lf 900827138058944536) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583345) (lf 1144014369366392860) (lf 16040583345) (lf 16040583345)) (node (lf 131405532717199) (lf 116009885696042) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 1071964474192019524) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 1144008874291871788) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424767508519) (lf 6863008542915004121128) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004269683425430) (lf 7231790284410349322248) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195149) (lf 7231916403891613597738) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282391) (lf 819734300642738192) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705591) (lf 9150512902146787754038) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315)) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 9372062984415078187066) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 8560027917512914272268) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 950363984509779982) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983758) (lf 8781532962685419290638) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671480971) (lf 112161125400604) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605713) (lf 1144050653250650140) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448521) (lf 950367285460631602) (lf 14027448521) (lf 14027448521)) (node (lf 136905708339416) (lf 7674638258362913259556) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 66524279021593) (lf 6863008545114027376684) (lf 66524279021593) (lf 66524279021593)) (node (lf 761883) (lf 747672308961034248) (lf 761883) (lf 761883)) (node (lf 3293461) (lf 96761050234928) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3539273) (lf 2483101701) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 7600959357463881646096) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 11806208975238779568176) (lf 7822347338732888768584) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 9002776796880513089548) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 878285499884830736) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 819741997224149020) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 116010289201200) (lf 13758980235) (lf 13758980235)) (node (lf 16846315699) (lf 936830091722719252) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605750792) (lf 918841536971112478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751733905) (lf 7084369466302363254814) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632900) (lf 134154579509308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 115457101795695841518534718) (lf 1098968476816998436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972861642219094152) (lf 1117002671837872200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276699) (lf 9150449846254446313516) (lf 105015911276699) (lf 105015911276699)) (node (lf 778319) (lf 8781442887394336833544) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 882803388063383602) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1116976278524887064) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 950350789967396872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 1098955282677432332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 1144003925214478352) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879686309) (lf 864785690750451740) (lf 11879686309) (lf 11879686309)) (node (lf 114912724033677) (lf 950356289538883622) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712114389) (lf 1098971778305130538) (lf 16712114389) (lf 16712114389))) (node (node (lf 114910844690577) (lf 837764099630121004) (lf 114910844690577) (lf 114910844690577)) (node (lf 16443138197) (lf 9371864810638310735902) (lf 16443138197) (lf 16443138197)) (node (lf 974871) (lf 6567671468958578475016) (lf 974871) (lf 974871)) (node (lf 3227907) (lf 8560090982201348735014) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020038606868) (lf 1144050657881211000) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1423172670715281452) (lf 9371783759039157452854) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 942147) (lf 8781587002582412951560) (lf 942147) (lf 942147)) (node (lf 3162411) (lf 1098992666072973372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 7084324427007554584600) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 950356287794053132) (lf 13490512007) (lf 13490512007)) (node (lf 15772262573) (lf 738668408241160206) (lf 15772262573) (lf 15772262573))) (node (node (lf 918828891648401546) (lf 954870333587488792) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040419495) (lf 900825483422728220) (lf 16040419495) (lf 16040419495)) (node (lf 1071971074416623758) (lf 950373881993625642) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114783927) (lf 6494001601647080685604) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876947) (lf 878307492667850806) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 9371765736944066543656) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 765699906710355976) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 9002803834970951778346) (lf 3326221) (lf 3326221))) (node (node (lf 855771900802154638) (lf 6198817656675055681552) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11732696719620923899934) (lf 9372062982216054931510) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1876069) (lf 792721504743063564) (lf 1876069) (lf 1876069)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 6863008529720864587792) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 9150485886046581620800) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 6494001588452941152268) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 7822320290746845429784) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035209) (lf 950352989795991572) (lf 128107132035209) (lf 128107132035209)) (node (lf 909393) (lf 87970862825492) (lf 909393) (lf 909393))) (node (node (lf 1187857) (lf 116561319460892) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 7084306415907579953182) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 14160461880) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089211) (lf 801730897652367396) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 7600878308063751618604) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 765686707202113544) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 882802288551755824) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 9150503874056812068880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953567392) (lf 9150512914241415659596) (lf 12953567392) (lf 12953567392)) (node (lf 7047028777) (lf 7231916387398939181068) (lf 7047028777) (lf 7047028777))) (node (node (lf 10403029131) (lf 774708755769425936) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 1116979577059786780) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 130856044986478) (lf 1679437) (lf 1679437)) (node (lf 1675405039932162148) (lf 8560172037099036901396) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 88520417992841) (lf 1116982328389730334) (lf 88520417992841) (lf 88520417992841)) (node (lf 63225878470707) (lf 7822257243650597011486) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 1098994320306765886) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204511707326) (lf 8560172045895129923620) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3959660571) (lf 1117004868713644108) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 9371846803936382615596) (lf 138001260109995) (lf 138001260109995)) (node (lf 1769680) (lf 936823494652919816) (lf 1769680) (lf 1769680)) (node (lf 3178789) (lf 114354578489400) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 9150296712871999160344) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907571875973) (lf 116007603994632) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960491) (lf 1044912086343712780) (lf 7449960491) (lf 7449960491))) (node (node (lf 42334217707533) (lf 878288798956634136) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879669927) (lf 954857684640038940) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 950363986120392742) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 10737909816) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 864785690951942188) (lf 3422724115) (lf 3422724115)) (node (lf 16376021140) (lf 9372062969021915398174) (lf 16376021140) (lf 16376021140)) (node (lf 2023641) (lf 7674476113383164837896) (lf 2023641) (lf 2023641)) (node (lf 3318163) (lf 882796790993616934) (lf 3318163) (lf 3318163))) (node (node (lf 10551960965571011592206) (lf 7084234350616960499728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 6272532573176966791180) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 8560172060188781084734) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209159) (lf 3309929) (lf 40133852209159) (lf 40133852209159)) (node (lf 92919941079177) (lf 7822194189957278826520) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 116007872462860) (lf 40136939708425) (lf 40136939708425)) (node (lf 128658162942124) (lf 7010528438015769264142) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 43432789811215) (lf 1144021517937393688) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 1144019866924613660) (lf 12819161231) (lf 12819161231)) (node (lf 5436465229) (lf 950357389721616432) (lf 5436465229) (lf 5436465229)) (node (lf 8121147509) (lf 6494019616045590200356) (lf 8121147509) (lf 8121147509))) (node (node (lf 14295408773) (lf 1144014371850010678) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 7600923341861002149928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777877) (lf 1044923083607834632) (lf 1777877) (lf 1777877)) (node (lf 3293455) (lf 855777391849996330) (lf 3293455) (lf 3293455))) (node (node (lf 10805829777) (lf 9371657637358869921808) (lf 10805829777) (lf 10805829777)) (node (lf 140200686117051) (lf 7822284280641524072506) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852564549) (lf 1044923083876270092) (lf 7852564549) (lf 7852564549)) (lf 3227961))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 7379454313390888255504) (lf 12953329809) (lf 12953329809)) (node (lf 17114341567) (lf 7600977394952135344186) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 6493992581253686394892) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 3178869) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 9150404799263056248856) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 116009215311886) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927759) (lf 855761998687207438) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956875) (lf 107213926793244) (lf 9731956875) (lf 9731956875)) (node (lf 1071953479747289230) (lf 1117004865827602460) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436448841) (lf 950373882396278832) (lf 5436448841) (lf 5436448841)) (node (lf 8121032761) (lf 7674611236765148987428) (lf 8121032761) (lf 8121032761))) (node (node (lf 3691241495) (lf 918841538850160698) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023607) (lf 9150485872852442087464) (lf 66524816023607) (lf 66524816023607)) (node (lf 2040025) (lf 738665109437841416) (lf 2040025) (lf 2040025)) (node (lf 3490065) (lf 1098971775351881770) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 11611218085) (lf 7084387473004291375120) (lf 11611218085) (lf 11611218085)) (node (lf 4362592317) (lf 9371864829330008408128) (lf 4362592317) (lf 4362592317)) (node (lf 15638257831) (lf 765688906225369100) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 7822347312344609701912) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 950363984912433172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 663601) (lf 738671706776043540) (lf 663601) (lf 663601))) (node (node (lf 44533509398543) (lf 774708756708950046) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 679955) (lf 130856044576824) (lf 679955) (lf 679955)) (node (lf 17114816747) (lf 1044925280483213348) (lf 17114816747) (lf 17114816747))) (node (node (lf 84628054252196339615170568) (lf 1116998271643877440) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064487963) (lf 7822257251347178405932) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056395) (lf 8560054936911655288840) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 7674728336952530599984) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 9372062961325334003728) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 9371900865823608832078) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 801717703244398604) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 11068316686594672459788) (lf 864783491727163420) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12248998395249496195084) (lf 116009483042852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662549) (lf 91270203015206) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417976457) (lf 878304193193394216) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 7822284265248361283614) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 1071984268823871592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040449) (lf 8560054953404329705510) (lf 1040449) (lf 1040449))) (node (node (lf 12550660251) (lf 1117005970372755534) (lf 12550660251) (lf 12550660251)) (node (lf 1126002723126591642) (lf 9150512896649229615148) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 936823494652952584) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 1044939574134423612) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 7084306412609045069848) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 1044951121154342920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 8560172032700990390284) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136196747268) (lf 878304192119652376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879637135) (lf 927841584031383580) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 1098994318696153126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130803) (lf 130852622024764) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 954870334929666092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 7822194198753371848744) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 8781289765007005958152) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 6567833617236861780010) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 9371630615761105649680) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 9150503894947532996662) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892547) (lf 6493920523659648335884) (lf 1892547) (lf 1892547)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211583) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150341744470226436112) (lf 352291) (lf 352291)) (node (lf 140200551866551) (lf 9371873833230728282170) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876133) (lf 7010501415318493364236) (lf 1876133) (lf 1876133))) (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 7822257240352062128152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 950357387439915022) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773452495) (lf 1071934784022216718) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671497359) (lf 105564055535644) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 1144027563506122780) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 116010422566962) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905708437736) (lf 792723698129174564) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282175639) (lf 1116994973108994106) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 9150539916047970631720) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711884953) (lf 8560027915313891016712) (lf 16711884953) (lf 16711884953)) (node (lf 3195157) (lf 8560226092389193351210) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 7822284257551779889168) (lf 15369347237) (lf 15369347237)) (node (lf 4362575929) (lf 9150539929242110165056) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 7674611223571009454092) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 9371900836136794882072) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 1071972719723921428) (lf 5302214667) (lf 5302214667)) (node (lf 8255365235) (lf 792714902304587796) (lf 8255365235) (lf 8255365235))) (node (node (lf 44533509398537) (lf 864780749256523806) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 9150359766565317345310) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 116012436029500) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 936838887815741476) (lf 2089087) (lf 2089087))) (node (node (lf 88520954912905) (lf 927851487487967304) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 7527136367765052981292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 7231916385199915925512) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 8781695110963702595632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 864774695634042904) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 950337595827666952) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 855760899175546892) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155085) (lf 954870333050617872) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 1144006672784883740) (lf 11611234469) (lf 11611234469)) (node (lf 13758980293) (lf 1044951123033391140) (lf 13758980293) (lf 13758980293)) (node (lf 2040053) (lf 93469226270762) (lf 2040053) (lf 2040053))) (node (node (lf 114909770817677) (lf 1116985077504344104) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 9150485867354883948574) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680007) (lf 6051162634893771505672) (lf 680007) (lf 680007)) (node (lf 3187075) (lf 8560081975002093977638) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1144030864524427348) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 9372062976718496792620) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 7674701293364533772296) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 1071964470836232252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 9371702677753190219800) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 950349690724188172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 792721504877281294) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 918841536568459288) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468623) (lf 864793387331960860) (lf 16040468623) (lf 16040468623)) (node (lf 1071971074416656582) (lf 116009885728810) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114783987) (lf 1044949473497514064) (lf 17114783987) (lf 17114783987))) (node (node (lf 10182981044251920580612) (lf 1144021519279570988) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 7084369471799921393704) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 7674638261661448142890) (lf 3244301) (lf 3244301))) (node (node (lf 720663361889681550) (lf 864770297587531792) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 9371873831031705026614) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 8559955859918876213260) (lf 1925283) (lf 1925283)) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 7822194185559232315408) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 7527172407557188288576) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 8781388846397831544844) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3424633) (lf 110512261111943) (lf 110512261111943)) (node (lf 58827831877675) (lf 7822284261949826400280) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 1071972719321268238) (lf 114912455598217) (lf 114912455598217)) (node (lf 909417) (lf 8781587005880947834894) (lf 909417) (lf 909417))) (node (node (lf 10671480967) (lf 112163272884252) (lf 10671480967) (lf 10671480967)) (node (lf 3288702993) (lf 6346436652957855711262) (lf 3288702993) (lf 3288702993)) (node (lf 114912858284177) (lf 950373882530496562) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905574121688) (lf 8560081973902582349860) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12282224791) (lf 900825489529700416) (lf 12282224791) (lf 12282224791)) (node (lf 11511056563710617518104) (lf 7084369473998944649260) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 680011) (lf 7674593206973476683784) (lf 680011) (lf 680011)) (node (lf 3326229) (lf 1044931877552980016) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 7822320286348798918672) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691323553) (lf 9150539933640156676168) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258185) (lf 6567833600744187363340) (lf 7047258185) (lf 7047258185))) (node (node (lf 5033271307) (lf 89619861569552) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 900806791724777500) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 116010423418930) (lf 15772278987) (lf 15772278987)) (node (lf 9224480056519836713138) (lf 1044916484390223892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605734408) (lf 927848736225869854) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 9150404802561591132190) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762089264516544363790356) (lf 950367286265937982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204578824383) (lf 7674701308757696561188) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 972865490711117960) (lf 1144024269602144328) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911211163) (lf 9371810775139363586092) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 801715504489578504) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 1044932977064640562) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 1143997876691763224) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 950352988990685192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129196200) (lf 855760899175579660) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 15944059559941) (lf 1144021517400522768) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686285) (lf 900814488306286620) (lf 11879686285) (lf 11879686285)) (node (lf 14027432077) (lf 950357389050527782) (lf 14027432077) (lf 14027432077)) (node (lf 16443547861) (lf 96767761154096) (lf 16443547861) (lf 16443547861))) (node (node (lf 6493974569610265067656) (lf 878304193461829676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443023509) (lf 9150512888952648220702) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038938879508502) (lf 630578718649188360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3252619) (lf 91263492096038) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020038606860) (lf 684626310076760080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1423172670715281436) (lf 7379562420672666271798) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942115) (lf 9002947931467330224136) (lf 942115) (lf 942115)) (node (lf 3195179) (lf 1071984262045827132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 7379472332187444281368) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 950357387305697292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876173) (lf 747675607495917582) (lf 1876173) (lf 1876173))) (node (node (lf 918828891447050372) (lf 1116982327987077144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819193999) (lf 918839882200645660) (lf 12819193999) (lf 12819193999)) (node (lf 1071970524325265550) (lf 1044951123436044330) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 747687701855387684) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 927848737836482614) (lf 14295408787) (lf 14295408787)) (node (lf 855784546461073558) (lf 7084387486198430908456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 792721504474628104) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 801734196187250730) (lf 3162383) (lf 3162383))) (node (node (lf 855771350710796430) (lf 6346391609265000529936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405495) (lf 7379562422871689527354) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852597349) (lf 87970325921804) (lf 7852597349) (lf 7852597349)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 7084369458605781860368) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9371810785588751548574) (lf 9371846814931498893376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6912794663) (lf 747674507715854348) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 9150485864056349065240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769540) (lf 950356288330924052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909361) (lf 882793497827508244) (lf 909361) (lf 909361))) (node (node (lf 9346855575561) (lf 136350381572124) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 7379454321087469649950) (lf 4362477585) (lf 4362477585)) (node (lf 14027432081) (lf 116011227922488) (lf 14027432081) (lf 14027432081)) (node (lf 2056435) (lf 7010564478907416199204) (lf 2056435) (lf 2056435))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399027) (lf 7822239236948668891180) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608356753915930) (lf 765686707470549000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473689) (lf 936845484885508144) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 12282306727) (lf 9371864802941729341456) (lf 12282306727) (lf 12282306727)) (node (lf 106115624206496) (lf 9150539935839179931724) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500509225) (lf 7674638245168773726220) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 878296495001272336) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1144001175226662940) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 950350791846445092) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724918087124272316500) (lf 765702107344224292) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 114908697059465) (lf 1116999920575774750) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225878437907) (lf 9150422816960100646942) (lf 63225878437907) (lf 63225878437907)) (node (lf 1098997070630109380) (lf 1044951125180874820) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204243271870) (lf 8560226089090658467876) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2080595987) (lf 1117004870861127756) (lf 2080595987) (lf 2080595987)) (node (lf 855786745484361882) (lf 7822338316140471222316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14497218720) (lf 1044909887320424456) (lf 14497218720) (lf 14497218720)) (node (lf 3195173) (lf 127550328635448) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 9371657641756916432920) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 116007604027400) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958123) (lf 1071933684510588940) (lf 1958123) (lf 1958123))) (node (node (lf 42334217805837) (lf 878294296514854936) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243179) (lf 1116987273641295900) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806735) (lf 950367284655325222) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523817079) (lf 127554087092280) (lf 8523817079) (lf 8523817079))) (node (node (lf 82814444134824463330082835) (lf 878307491996762156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134152365310100) (lf 6715389554328785485864) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777815) (lf 8559919828922833928200) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 936839987327369254) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 7526956208386795044880) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 9150449851752004452406) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 639588116927201292) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 8560226106682844512324) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852209157) (lf 3342697) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402149) (lf 9150359763266782461976) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 1044951121422778380) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8560054940210190172174) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 107212987154460) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583335) (lf 954873077803057180) (lf 16040583335) (lf 16040583335)) (node (lf 44535523155985) (lf 116010288349232) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528440393785) (lf 6567806592340562624548) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 954846693886673028) (lf 1144021519950659638) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 7822284270745919422504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 1071944681372106760) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 882798990016872490) (lf 3375377) (lf 3375377))) (node (node (lf 12953329823) (lf 6346436645261274316816) (lf 12953329823) (lf 12953329823)) (node (lf 12953575607) (lf 9150449853951027707962) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1071944681640542220) (lf 7852564517) (lf 7852564517)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p29637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc1ed88090eae222c38186c2a04f416c6dc90270952014c1ae502784220f5c6d88dc7085a0b3c8138da4a0e701d42b650718c421952837c6210ca54176412888d91022232813c3a520ba409c1ea506d809e0b64254506985fe373a254c2130951416e6e3905b059e41a2835c8a10fcd41a682d861307ae36c4109823106ae0d4c009802f009e35bc6de8db91aba073c216906904260e7443d5069842205741e9880510121d3c3ab87eb0f221afc0b683650712373c5b083f916c5416e30983d71b62084c6d2820f20b608c41ab8353009e35bc6de8db91b8e357421683a5209d416e6d28dc720d20e9482d506985b235746e38da5041e0f5c6d883571ade10c48275067913e1f1a832c7570f9521d63ef875f8bb21d7c43a50638cc2198c2d6505d87ae41746d850618f8e227c3f2505da0ba0b646ae505d816a0ad414c50478f921aae45087d687af1aac82386ab20c241741eb5061841e222282ec8891af70e846e343d785aa1aac13d821307ae004c254c60f04610f5e25482d50d5609ec81d8dd120ba375c6de821307ae013c11886091ba61c146b785330bfa010422286c3111a1d6441284571af612f40a680f0a07340e41ea43d79aba12a46b782d50d5609ec81d8dd120ba375c29985fd1b7a371c21181cf0c1e0f5c404875711161b0c37d87051ba6417e3138652a0bb1aac13d84a91ade0b546de82130c2608c402783531aba36e46e381cf02ba0e7c1b2842306821fac3a7880507a60aec444c2dd1b491aae3558dc68d7f05741a046ab8d7e373c3558dd711120e7c82dc3531b7122266cb86bf1b9e22246d28dbd08460da410682e305c237546b2861d00c208f43e587571022415639983f2a0a71d643f8488985aa36f435f8dcf0846365c1b486ab1bae184c10684a91ade084c1d0904f1aba013c118824f050e0d4c6e98db90c360574444504f839e02d415d83d320730a64813d051100922261a087ed0ea61f2411b46bf9b8e1aac6eb86131b2e08342548d6f05aa36f410986bf05be369415d8d5d009e08c414383531ba636e430d815d06ce0e941a087ed0ea61f2412790330f2b0bac6b246bfa04e415481c86ab1bae365c16a8dbd06a636e41b383a5172e102c5d246ab9b2e12a46b782d504261e546e386ab1ba60a1c304903b04623744017804f0a66413c6ae46b5a0a21daa355cdbd0e0a17dc2548d6f04c2186c355864108f22224361888d0eb22094445875710121afc6dc86b90d6a414a82cc44900ae1854232505385aa183c33e865f0d2e375235ac4a91ade12f435a8dd1088a010422b46b585aa12a46b7821320a61ad439648898a6214cc6e888078892015c30a84668d570b546de87050bee1afc6dc84a91ade084c43c8753100e222436186bd0a6214cc3558dd10892015c30a905308d1415616f8da4a0a7371c1b184d91aba073c81383d707b60e7415d834f1b4a008c43dc66505591e566cb84a91ade36f43ca824f050e374c2fb87050c36414c29885331ba2112402b861508ce11e4320887b0eb21ffc8138398a0a7365c3ca82871ba6186c6de8705049e083482a9052a0af16042a250538bee221c3614795895235bc16a8dbd207637442fe853320a6374c38290570d851d763ae8794a0af098430d820d110e41563a787c7046d414e2548d6f05aa40ec6e885330082084c3048231009e35746e3904f839e413a828c89f0fa9413e6e385fd088a36f481387030d86222c44687570eb2202441283db08ae0aec25e8da5209b199433e46bf841a12a46b782d51b7a05743568367068a1fac3a78887209a40ec6e885fd0a661c0c35f504d9b7a0d9c10686ad095235bc0ae83450fda1d4c3e4824f050e374c30d823689530b5410980530c1e08c4143835106ae374c6dc8dd70bee12a2825c7c9209322843f6504785ca373a822c211001601641a28363049912a63568211095236f2821c14d1af512a6127827b050e365c6e983670e0a1af4443874f0f8e1fac254904180160d1281fc2dd1b2d1dce4348772a07b1dbc411c88f104540ee10980570c2a08c281cc4371af540de1b38dbc8cdf223c3e040cb8cde032c156486f8eae21bc2ec50358afa16fa819c20f00c208e2818c77f205f229c3d8502d8c423fca815c6210ca140a62ab87b51132216a531c391070e0e4c5314a8587160e5454250279b8e10bc6de502580ba186c11c502396d218f45dd502185220a2c30486509b831c1c3808dc0a03f405433e501d8b761ce42d384ee8cb3196458f863b169d406e44188328cb318f431c8b208caf19642ed8656a03309741288d8ea02f161c2e050158a2212cc27841c58cd21a520e1c1c303ee07140165013885a0e5a254c61b0475128e254855b094519a633486670b5940462c681b4a01f228c427500d838a0332805c5b10a6e074c804c851200f22643d45005895a1312801c5850a2a16f2800c4710966143c2784fff8e460a8c1e24ffd88e213d27fdc4710a2a13c27fcc7290e793fde28d85bc9feb06a41e0c7b1114e1e620dbc7b910d622ba0d9c1b70abe06ca1dfc3c10b560efa0e1c191038607da7f9c6050ca13fc63388fef8cee17ca7f6c5b9037616427f5c6730cf217ca7f4c1c703e116461f28fe68a9314942a485910a713f9e0c381de9fcb02f406085ac9fc7083c1d0829a9ab73f8c01d80351ab53f8e70880311b15) (ReplayFast.packedGroup 6 0x371c83f889f0f7a4186830821f08d2375a84fc355213d40762ad855d2039202e440880aa1631c7439650af81720a72820c61d208142b61058253046d42ae0038d8d05ba0b7c6cb8dcf04a64222854c89f0f7a088a83fc7c70faa41fa7f1c0071b1a0adc1058fe30532375405c82ef1ac9429e2e7823ca14b189425050a3a0a21ef2413c869104d42860038d8d0586371a84fc5ff1bad427683387bca137001c6c6820b05da420414d509981ee425626885ac8593001c6c682c305923572849c2c3056e35746d282c9817e1994164508d80c208f283fc3a105360a642e7800904790b2616482aca0eb111429984548ea702e43a94fe38cba3f8a834c1cf1af51d4e0038d8d057a082c14e87530cba0e848348dd488d3182c0038d8d005e010c01f803b1ba235bc6ae84490a7a11a2830c20b0bfe08826bdc0b30242038243dc7c1111e20241ea475384160ac414c474f84a636f238bcdb104ca36f22e6c34307af0d946de4007800e173413f8dd307ae1a8c6d8470f8e1e157438b41cb839607240164737841e0e84212904e8d830164016400790f6365c6d2820f000e17341278dbd0d821cdc6dc8367046e1f243a987d70fda371c1d2908f0ba60a6a39bc5cd049e21ec6d2820f1b2e0f5c3608dbd0e6e373c1b482370f8e1d3c4028db10852001c6bd90928e6f0d4c10985cd07ae0a4430490610c42197c39685a70e3e1cdc2f9869508960c0c27850619baa0f5c34f8db0a083083c3e387d5047240de004829c8edb22843b646c18b9a089c2e682291b8e365c30e8dd50b9e21ec6d2820f000e1b0414d829d1af602e483f8dce8eaf1d0c1cc46c187ae36c46de842d0d8217346cb887b1b4a083c12787d50fae1d3c3a987f90f920e6411a80090eae36e41a987031bad1b0643d8dbd0b9e365c30e8dd506d2373c6d2820f000e1b043a787d5053a02e483f46c187ae36c46de85cd1b2e371c21690611ade1b04003824f0fca20141909075023a073c0778d5ca04f1d3c40283d48d8341042e890371b72004c1eb8d97000e17341278db11b7a0a44304835106a635bc6e38dd7085a42343ea874f0fca201444383212082171c30e8dd5204e359409086c11ab941d61eb8db1085a001c1ed502790f6369400383d71b6202ec1818d5d1b9e073c813504187ae36c46de90371b7217346e3842d10f6001c127908d0faa1d3c40283511ade41046cb8da52066359405d9074a11b4104058887b1b2e369410780070b9a093c14c829d1af6173c32e8dcf2066421e6ea907f86063592820d0371b7202c4009887b07ae369410780071b621f1c3e4874f0ea6201444387d7053a17242e9860f06a20d4c6de8d6f1b8e375c21690750d8341fc3605037816221ec6d2820f000e40dc3e487530fae0a641d28dc6a06f02c43ab887b206d1d5e43d8d971b4a083c00385cd049e173c2e8829d0fae1f643a987571b7a1f243f78367208208d281bcd971b4a083c2e6824f206e08da840c65d1ba941861a890371b711d363a6800e90f70f5c6d88dbd10f610b46e3487ba10e373c84090871b9e42346de8213212a0d9c6dc83b310f636f410680070b9a093c1eb8db1017e03146ae8d6502420c8483087eaa12b421c6e7908d000e0f5c6d89095017e03146ae815b1aca048450a83ff1425425610690871b9e36f42e6824f05ee35943f587c70e9e4252843cdbd0b9a093c84c874f0f8e421a84cc7e5212a001c2e6824f07ae36c405f80c51aba359484bc12106414256402908d042619941568007073a424e1ea8dc6a12307241e1508f841a0d9c1a1508d844e17323f5d08900c2373c3f58238a1171f1c44f87e506411d463a8800ea10b223c4045083841a08dc11c836f00c2373c17b8d64800f0abc2e683d71b62084c6e382c1056635746d280bf0cca0ab41ce80071bae0d5c1a98d6f1b7a36e40ae9083210a365a841c2110b9a093c1b383410fda1d4c3e49089046e373c3f5c61d05f23752003c2af1b8e0f5c6d882b31b4a0b046ae8dbd017e199410982ad073a173412780070e9e1f1c3f590831b720ecc6e79087a112421c6cb5089841a0da411b82350c3a01846ea82fb1ac9421e2e683d71b62421613f82f51ba61a6c6ea508384221ab48418342800f0f5c6d8842d18c602fc33290851ba217f42228213009e0ab41ce80070b9a093c3fc881f01ee12f4268907b08ae35bc29883510e4636e42d68161076e05fc6e7819d06ca0e5a003c5cd049e00040028007008235bc1ab83511bae36e46de85fd0d5a0d1c3f587ed0e9e1d4c44387c90d7a1c146e9827f1b2e0d9c11a5085809e136407b508386ca0d9c6e7908185e2365a83fc5310a66374483ec44908d31364234507b888a17f42998456a0f315fc2a144cf899e16b22e6c3d71b62084c2e682af0c1e08c40278d5d0582371a82dc89f0fd5409e21283a107a51d860d487598ec21e8a2e6cdbd1b8e416c6eb83d71b6210b48368d5d0eb217242e685fd1ba240ec1678da5016a0a743ea874f100a41d46b78351204d41d66ae8dc7039e0f6a038c0710ad91d66307906d1aba0f5c6d88dc7085a416c6eb902720ea12a416783511b4a35bc10780b5039e00e41ed88051012202c3a787570eb21f544458771053a039c2e984bd0d8214c42998dd120ef11242345075a0da35741eb8db11b8e10b482d8dd700ae014c6e88d6f039e)) (q (ReplayFast.packedGroup 6 0x1c6c6820b0b9e0f5c2fa85c70c0237443a982e105ba0b2c3328d651b2e19f41b7806109b208f46ae8dc70f8e0b0c1cf8427204d1d4e2e783d70592373c0398db9000e36346d283ab0ea635941738d970f960dbc3ec888f0f811f2e1648dcf00e636e41d588108f83172c10587c08ea70b246e780731b7236941d587d51baa001c6c685cf041602e415087d90fae223c4508dbd0f96203c39987528fab173c1eb85c70592373c0398db9000e363410582e305d20bbc6d28d971aca0eac1b78061017208f482382a08b9f0b246e780731b72001c6c6820b0b9e11a46cb836f0faa375417182ef1b4a35941d58061047a1f2445087d710233f8c6e347d580e636e41648dcf0faa1fae1cf8dc68fab001c6c6820b08d2365c2e780731b720b246e7836f0cba36941708d6500c208f43e488a10fda174c1a1446985ba0ba48408da487af0b246e780731b7211a41eb82c91b9e01cc6dc80071b1a082c3ea8dd505c60ba41778da51b2e35941d5806101720a843ec888f0f961d3c11a47d58ba20b246e780731b72001c6c6820b0c3a365c16e82e71b4a35941d580b905421f6444787c18fde0d0a3a9c2c91b9e01cc6dc8365215610ac6d283ab07e511a623482c91b9e01cc6dc80071b1a082c6e3839f0ea60adc1618da51aba0b8416e82e31aca365c6ea806106de08f43e387cb113e223c3de8811055e088c8218dd3049e0cda3a9c0731b72001c6c682c91b9e0e7c10582250f7a227c3e387d5053629cc6d28d9705c20dbc8468d648e2f08f400482a085931d4c0038d8d0e2e0b243a9c0071b1a082c3a98d9705ca0bc417f82fd1b6236946ea8d65056242bc3ec888f0f8241823a9cdc70ea636940038d8d056e1d4c6d280071b1a418485987bd1aca227c18190411ba91d4e0398db9000e363416f82f91b62375430e90830f8e227c3de887b20c101ce0038d8d041636f40398db104ca222463187bd113e1f1c3a98d97206e373c82a8da505ee1fac6b25055a06e373c3a98d971112318c3de889f1b7a001c6c680731b62099482090b3210d40de3a98d971112318c3de889f0faa1f1c6de80071b1a01cc6d8826504160da48448237046a36942e790368ea71d4c6e7888918c61ef444f87d5000e363410582f105fe0bf485a8da4911301cc6d880071b1a21ee15e8dc68ea736f40398db1085221ec10c87531b4a0bcc6b2888905a23572444cdbd000e36340398db104ca2222168c665017e0b44156475380e636c40038d8d0562318c3de889f0faa41541808d650ea6371a82acdb10d3e3752444c2bf0242318c190906b0f7d21ee6de80071b1a01cc6d8839d1112373c2148dc7057a21ec631503986d218748564c639b7a001c6c680731b6209948304889873a0ecc6de80071b1a371c0398db11b4a0ac4216826511111e5606485ac80e7086463180732126371a039c07305be36943ca80071b1a0b941758d9721663592631c79500e6001c6c6839d076636946e382b720c21ef444f87d521351e5603982c99b7a001c6c6825305ca365a07cc60b0e5901ce6e382c900e642846ae80071b1a318c15b8da507760ef484a904300e642846ae87951b7a001c6c6820b017e03cc01780511ba2180416e90ab1b2e1f1c12990a881eb03d400980f880e70b241a480729ba7108482a4a7385ba3f8c6d24075a10a1f02039c073065201cc21082c9073a01d46e3888990f6418203ac39d0f2a36f410c80071b1a094c1368d971ba6189c12682dd065a004400d8da520721f643ea888f113e1f044028421073a001c6c6820b1b8e0f4c0778d5d0076073c112909f1add01ce6e787951b7a08640038d8d18c622245398dc708462e5c5b1838906d20e2c1368a751b2e2ed46e9858f0c4e0934174807500e637542b686e90e662eda81fc58f036940e66de80071b1a082c1298d9705ce359405c829894e70d2416448898592373c3ca8dbd1112365c1b483491b7a10ac5cb4889849e41fc6d282c9073a001c6c6820b0502374c2fd82e91baa197414d87d9111e1f0411042c99b9e1e546de82190592093c6e38423212641843de889f0f8e0ca45d283a120710b264448dcf0f2a36f410c80071b1a082c1648253207e365c6d282e71aca02e46e3842321260e84539829907121f5c17488a11baa203c82a42c99b9e1e5410c82c91b4a371c84983a116c10b2610c907f0592371a444cdcf0432371c84988892176369483f903f9b7a001c6c68253207d42ee10c90931b7a108c3ca80071b1a082c63183a116c2094c1368d971ba6189c1738d6501720a6417487d71baa228440790bb06c6415285dcb6104322e54126838b003a01d40398ba9069e163c359c6b30ad9222619482191b8e424c6de8dcf08461e545d283a11b4a2224127907fa0c21ef444f87c720fd22266de879504322224849c00721263632444c423000e36345b18ba504a60e844448d96a173180c31382810ca542de2158396a0ff42ac6de5039a15636923cac795059636923cacdbd000e363415790391b2e094c83f90b30f29410632e9040a07336f40038d8d1b8e0abc10582e705ca35946e780b9207142d66ea8d65215f19748575061800e36341059060a073108c1d09038a167018410590b30472171c2e78221214642ba859c20b0f8e1f2444f88a10f7a1f5c11085c9215d41fe0038d8d04a60abc1058dcf06d2) (ReplayFast.packedGroup 6 0x15ec86887990f3e229c44187b11066077c1ee8a750af618ec878855d0e7643ce3a18bb6a1e329d42e085bd041213e42908519175a2ec404390ef88da123a1c5d0c7071543b627c85b91fee14545d78bb10d1203f425690c121d6139a416c82d0efe123c09a813708d611b407d80db176240545d750eb90861dfa1c5c727176a18ec2c490e9176e17042078203172e0e2c84fc727142a0c7419b8f970cae3fdc84f8baea1d31d0c5da43798b660de2873c6ed21cb1b3c38850e384260d6a870c6e90e21429e22884889fcf16e486a8fe7176e0f7485350d386b6434c1ae475b801e21a43ad50df8db62d8286ec6030be5436e0c181a4a1b302040d450d79436036c5e14b9b9426036c5cd50d58b720fc47f350d380a608c2868c183072a41e20d5d0c70355433e3a78780835706ac866485590d62152866cb2f0e922ca23c4c81d0f1106ae86381aaa197420c3c14843914e210a863c7231b531b3c39641ab8356071c3938da907220e0c5d0840d1ac936a60d590c3082236a40fe90c6a193188434a4d658e463592863d0c7066e3fa639383191fd1431e3a48a189fd313ac2c28ff701ea38e406d8749178136a67f487a38abe1702275c727015a36a4040808514ed0f5e02280ee83570f5c5da858712b6257c0e387230d9e13aa0d0c1ab0a9a0682275c7110e1e158c37586e70c0616b433185f287af071c3918727218629d42bd839508221d0c5db873b0e7a0f5c2ae856b0ac619fc5cb85bd03ee16b40c284f909d603ec255907917621e8c2da84e7103a212a862c1fd1429430e0fc8ac08a8714a42a150c181b613fc09950bf8c7e15dc042846d0a06123a85ec55f0ad61c42853c6e90e7541e60d281a902d205ac0438bb3175a14a436d90788a871b342a147a78aea1e9a84fc0f501b638e22fac6cf0be92dae20c873a96c314a484f47278e4e429c5b58b5f16c142ee2d980db200f1e7480381d2a16b1ae439650b382fa05dc01650af832e42b60e381f6a15718e424750a98ad2159c1bd437981b6074a1bbc3770ad60de2835c5b102d6060c3f84db98dea36323ebc7d720d60c825b4c5290db6150a5b3d00f11292d7e38e86f508061cea401c8a310052c5e29284510a691fd645387f4958316242e04a618d1a27fa42cc8a710b2155a4ffc6ef0de617ca424c33906e11ee644188488e4f2d7c560872716c207fc58b820713fe081453087b916d20e342bd8187037616e48538b6b0e3a2d9c0d28799114e1ec47f381dd07ba03f46dc873ca14f1ee43a18b68a143020c0d44b6782d62d9c5b1c6db0e592d865b187b90e922da2393cac116be1ee45b48727162e16e40dd81870b8215bc2c4857d14c22d9c1c6816b0b6206943f887990d72229c3d88fe720fe0fac5b047a782d60692393cac10f722da42e0855d0abe15bc2c4857d14c22d9c2d8816b0f4e1c9c3a18b6a8f4f2d7c53081850f722da41c681a50f36228c3d38b63206e2d84850874516d5428620a8fe8a13f05ec2a150878c4e19526e9c71f0e592d9637687108f73374c5b585b7202e1b3c84385870e221bb45af8ac103fe2c5c0dd83f11fce1ee443588af0dd61b7438785bd20fe2d8438d87350d122d9428a8dcea137154c0d150938106068a846c3fb1fd117d629485f48f7720743dd50898a3e16fa843cb631ba61d1c5b550858b561cb23fbc8990fed420e44c879ca1031bac37385f2a0ff1c8c39650618aae1e6445388589117223c4454727881207c42d5873a8e4b1c9c39285f2a0af14b439286b69ba71ba4367871d1ba61ce282ac52920ad412e2948542a08714a429f50418cbe173281bc1bd079a0752813c1d51fc71d3c3cd46318376060c31881de9baf0f040d24dd583062142057c19508ea15b2056c0ad002202ba6e9c7110e1e162c6e8c6211b9f180c32a4dbd8d1a1a442f94db98d262d923e5c16b0a4a1f2a6cbc6e91b1b1c7439d4d6586920f0a3f8c5750a4a1fc2631c8a7114929ce08f81d2911310340cb8fe88703092c1c0440f881e0f5a43dc471094d21462dc83e10382077a220c32d0881213e248881b909e2046451882e901f226442847f18a7206943f6c84f11461e6a3f5c3fd0e751f5642788a30f651f2e29c885111321ea40ea47c78c421ce23e0c0fd02691e8636286cb0be51d5e40d85910ea721ac3dc474f91461e9a38bc1bb1fda18c60ea862f8f62229c3d2418b83163fa22fac5810a8512e625c8ffa88d302343e3889f0ec50fce318862f0ad90f5e39480738dea1cea003c3d71b62001c6c6887b00e50b2643587a080e711a41eb8db10592373c0398db9000e36346de836504ca10a483087bd0f7e227c450880d0ff61d5c1f945cf8c06194a2e6c6030cf911a61648dcf00e61fac6dc43d78592373c0398db9000e363410583d71bae17fc35684690756369417082dd05c635946cb8dd500c20dbc30e823d0f8e1f2444f88a10f7a1fb41a280050e9e088a234c0731b720f5c6eb86ad000e36341648dcf0416173c6d285f51b2e0b9c2348d6501720a843ec888f0fde17322fac5cf1b4a01cc6dc83d71bae1ab40038d8d0592373c105836f06861fc444087cd0fb617d46b282ef1baa197430e87168beb02e403090a70541173e0398db907ae375c35680071b1a0b246e7820b05c20b741718d651b2e37541b780610c3a0d0c825823c87af0b246e780731b72))) (q (q (ReplayFast.packedGroup 6 0x213442b902f0f5e07f459481bb030617660ee81d301f6033c2ec436b889e11441b58bac9103147c34346e5899a16b2343c5870b791a0e34484e28bb30cac0ad436b8c9e128a0dfc6870d121a0c2ec86e510be0dac3ad81bf1ba113ae2758ad490ff011c025854090e701ac2b6445f88be410a0c9c193005921c62da90cc90db1a2c80f486b8a0642fa318c5b90c611f2e2d887ca90d308548224867841e413a432c5252015218e1c88a848d7f096c80c421184221afa29dc263204907862dc81e0846b083411a434584220d121a1c21106850d1e1088346868308441a04239841a08e211ec20d047908de1068236853b083c14e4299841e0a6214fc20f053d0a6e107829a8543083c1504453888a114a22ac44508a9115e22284568443149429d420b84160882112c20b044913962da84e48a73149429c45358a4a14d20f2c5b903c907762dc81dc83c716e40f147358b6e1cd2274c5b509d1138e2da84e289cf16d427342238416088a10fc20b043d1e1e43587868f5b21ac3d6446f911e11ba007c88f001d1e4644787908ecb223c3b247fd911e1ff242ec8a110b91d46450875090432284410478f91421e3a3dfc8a10f7d20fe441883e8f0b220c3c247d391061f4a3aac8990ea9218644c88969057228c415415f9146057a41dc8a3107520de45388369027204c43f4829902620a23bec8690ef91d9e43487668dcb220437247ff91021ffa3c9c8810f251d3644f874c901b227c4064777913e1dda372c8910dc9176643885d890bf21cc2ec485d90da17622cfc8670b3d216e432859e906f21842cf482b90c6167a2abc85d0aad1e2e42f85568eab216c2ab44b1906e12c2237c82b08dd057e3c5815e801f1d54007510b8c3608ee106823aa207061c0efc5b903bd16462dc8590a0f7010483d446188921182233c44908cd1ade29686b682cf14bc0b34231842608c2126c2150499151e29485468a8314a42a045458a52151225dc44d0975118e224846288cb11242324477889611da156c21705590d3e10c834e9b5316146d450af881a42ba82bc6ef20ad0b4610b82d08197085c0654ff78b0a3fda880c0ad0cae36ca878c113202943b6009811aa1a311cc2b650cd83ba1674272451788e2145c25350c582a602b283cc18506e51f1e37987c6a06f1c74039502390061eca7f4c389030a1fc26d4c51b0b7d2d9e417879b0346154c0c1848f1652143486248338d721c3a408c81110751ec639491028f3b206c244475796ce1c2218dd0270341062e0fc818a83571d5c38e8da90f6213ac0d5872722021e7418d88330e9216142be907890671d2453f431b89d61c9c18d87b10e9229fc2e085bd10660824290815302aa195c5dd9023010e36ca419c1fd066e20ca6e8c5b90306077a419c72709d61ec488081fd1fd22862416c5b102d640da3d8c5890eae43a43ab871d09d61c9c3d8839110651ec62758dd1079a1d5c38e8727063617040fc90cd07c210d440a88a70f623fb43a4882c9ba306ac275879d8e922ea23abc4eb2226161c39384eb0eae444c87884eb0eae1c9c0d59113222e0f343a38a8106361e7487684348f3b170440a8819114e22643d8879d21ce2e8c7f68b3103fa286c0408dd1221606823abc58909d61c9c88a875707061d1c868475789d606ac88a9117079a06f439391190636430c59885b907c2439c21a8757174544663a384eaa22f1d1c5d5511589d6444e3a38749179d4446390871f0be5442e0b4910a9063226441845378a4a05ac81b90090a6d443e043838f1ba1442e2a18bcca1e30e0c1c790e714e143b61ef90d1a1ce2e8a40ed0f508691ebe40e87aea0f32eec5e580871ba316c40b581a11fc640da419c383105b2dac5d047ef911e1fba275c72709d620b453a85870b7a13e44198ff70a4214545d78a15176216cc06d84ad01020c7409b8781114b228c41d84c8906713ac2c388330e3a1ba439c86cf1ba21c32419c727175a20b427585870b7a06ac5d28bb7106616c42d98bb3175e14fe29486cd09a614fa419d0170b0e434438d85b70c7a29d404385790b7a13e40de83ed07121b8c0c290790f321e743cf88a71132220c43088a50f0620cc39a90f1091e124434f868903fa153c5d88a150b3e144409b84bf175d20b641684eb21d31ba46d6c58f21c920b6275858f03561c9c5db90170b7a430c1018b29142a0cdc18e90ed175a021431e90e7174a2edc8618b2907de405c1018a150b1e16f427c81bd083e2e5c6d690d5035e1ec42a188a7176615c441650d1a1ce2e5a84fc6cf0e1d13ae3938bb5221629d41ca863b21d22edc38e90d11652443c50a8337213e0c742c284eaa21f07f42e0855d221b107439d510ba1862ca45da87270c7616242e085bd040613e450a831d221a2ec407e90bf175a3fdc5d785b321821e04451883b221542fe04290bea21b1c9c50a831d066e14542888657175e03d406d8e4096d71bd45b5510b81b612b4264510988a2124286fcbb30837160c86f4073883601ca883c5250a6d441606d81d6a207104c39d510187220e3c53f50ff8b6243f60b587f08357431c0d550fb810a04da87ac74f102d06ae0d587230e8e43d44b58969179e1cb436c90f988261cec87bca611ff143d63a481aaa17f42fc09a838b906222643c141ab83561c8c393838b21a2431c5da50d194ea060c0dd85b903b6) (ReplayFast.packedGroup 6 0xfac0e091028f4316740ee453f8d221a343d040d58cbe19f203ec0d500fa285429f850d0a162eb46d48bae8a7f035488a80d5202e2ed48928a7500fa285456a8bb302d644bc5d680830c72213c5d785c30a222ec4236848f105e20d480787590a7d44be06a881aa25b1d3c0e9512b8ace13da894c0db0de12dae38e8b6aa24f06141c687a6a24b035453a857b202e2ed2427c4510b5e213c883512387de3742879c05108c9426e43f8292a08b060c07e81a316cf420c2464a8588da03f4542848c914f229c29c4a859062123a451c491091e14cc84d481b8b0a1702275c04b014d035640d84f900fa285453a85bb01aa2ebc2758bb50af6228c5d9852915aa16cc06d8a85208a1eac3a7883f21e62ec428a8bad010618e45b350f3a00a113c80548a394ea13ac5da857b01aa2ebc03e8a150b5e228c2b18ad501b605ac82287a9101e14e435c84eb176a42c487951198992443641f87aa9147228c2758bb521e620ce38e910c89d7035440d85bb09d620cc5d985f50d9a410c02a88978e1e193c3258464906701f450a80d5175e2b5406d85b3103616ec53a816b112e1c542b188330f5241160e981b9037a44643918ba4906729d42ba880f106614e244bcad514ea05ac2ba807d142a03545d780db103613e427586350c9e2eb404184510de22d9a06ac81b0b7613e403e8a1514ea146c2888bad1762020c2bc846d01aa2ed431c848f105e20d4807875915aa14fc5d985d98db6411229fc16b0b62145e44b81a081ab206c2dd80d50a7e2eca06aca7515aa035440d851b175a14445d8846d0b6a15e403e8a150106149428b86dd0dda2e5c0c285d88a2f2b542d88a7501aa206c28d8bad00fa285404185bb0a2d21c607e8870a243105488fc7290e75145e2bc87110e2a1ae431a85170a71447639d873907ba19fc0f184e722371ee43db51198e5a16b430586630cf9257e26b80f292b718d424748a380fa082240dca750d0e2ed403e8ad504121d0c44f8bb717661c742d8816b00e62e5c0c286ff871a42d43f846f18b661d3c41d81d30b3a1312334c04d01dd0d2e378834b0d6d155e2ab901b091d176683081a28a2f403c5b344ed808a136a25dc4910973206c29a448d8f6a211c438424593fe1ce20ccc04501e6006c053410d8cd213b425d4109830a0e340d440998096118a03ec07d09f2170c04c8baf15aa16cc53a81fd1652060c03e84f909d6256c4af850709fa2eb45d88585014211c428b864f176a15ec08486ff17662a142ec81a5071a2e5c36d904b21660664122810d00ed064e0cc81928213042425c409980fa13e42e18a7503fa2ca40c1807d09f213ac88c8bb109663fdc5d685790d0e2ed431c88a300f204f40a38099202a136c2ad846b0c1a113c2468467106a2a143ac81a2914701f427c8687176a1bfc451511980fa14047fb8bac8dff29d42bd81fd1652060c56a807d09f213ac2d886ff02d617640d15117830606ec0ee50bf83a6409631781dc81ab05ac06a8bb290b7114488384c30f3b20fc429407d80fa409428f8baf0a422eb428c8bb114ea15e485f8bb50c72216c2368ad50b66445c228879d220d216e0b4885b15a9445e5d991158afa1702866c4891022130a85fc07d202d42ae23690aa83230644016504f883a365a822c4d320853a7e2288e9ea04b01f42e1501fa01e1d5423e9106a03318d43894fe78c221192440d1110e59122e2ce84e48747206c245407d87462b5453a807d176a15ec2758fe7071a2e5c0fe851f0a4214642dd8b29175e2eb45d881bb0c7211b44408dd10f6a20c4244844f08a22ecc805c6db20850ea61d488369fcf0e8c56a8a7500fa2ed42bd81fd0a3e148428c85bb16522ebc5d68bb10376060c256846d00fe2ecc54281a50f3240bc42181df09c60f7433f8689176e2da638e873c950b05a45b4407f8b6605ac3d3845100fd217e3ad885e87472b5453a807d176a15ec2758a8503fa2ca40dd818307460e345cb88811ba21ed484181a302d2216e0b58bb30ee315f45b443a395aa2a1403e8bb5114607f459481bb14ea060c2bd81a90f3240bc0ef81dd0f36403c3a790830b72047427585250b6205ac883831b0bb2074c227803d028e02840598bad08a22ebc07284db0ee212ac405885b07460f52542cad500fa2ed40fe8b2911461bfe53a8183037616e403c857b09d614942d8816b0bb21e9c1c68b9712ba2eb44408dd10f661eec80791070a7211f437f878a91030f744408db9176d25762c285bc91030f741f78881174917660dd87990f3640bc3a785d892b3181c23248a78fda068a451c89f1765228611f837e913f15f42de48998c72124244bc7030a71224638e8738911f12b427146af86a209fc1be407d89d601f4357807d0b0216f2440c23f06920dda357c51f0a4218de36685810e1e410c825864b037d150e7f390d50e3a2eda1b5d043209605f423241bf80aa119206ac58102d2150a03ecad514ea2ecc2ba85b102d601f43438881175e07f42908b29175a060c22881a300ff1fb4883407d95aa29d45d9816b0b6215d429286fb12ba256403c8881175e0dac0fe85210a322ca45d68bb10b7206ec0c1807d00fe114423684ad10ca441c06a884d10a6215c8178843106e216480d875909c61abc24487a70c6e06fa441c58b0c9e12942b3871286d72b5453a816b0b6215d4275836b220e)) (q (ReplayFast.packedGroup 6 0x7fc596896512ce1a0419d8bcb174e04241e08a7486e706ec2c28ff70b7a2efc28a85b301b622945e2433b8e3a0ff45da907e80c7004c053405f80fa07fc103889b00be0dcc3a18063088e29fa031c063088e2cba031c57502d616c40c1846f016e1ae483f833b17521fd42a18bbb00c61ed2237ca19088f161c873437380be2d7c2d8852503fe081c5408a1b166205ac2ba80b70b7206ec0c184b10d722f3c39687190e061bf43d387990f3640bc41b88590e9e077423584e103a603ec5e4901521ad0cee2c38b64816f060c0dd857502d616c44538539109a215c81787af14e60772031d0832125017e2d8852503fe081c02f8a7113b629640c385b9016e2a04371914f0f661ed441d80630e8629dc53f850d0ae21a1c3aa846d14f6144453c80db08a2132a068c57110b502de0ff805f14b206ec5388187040e276c47188e10b621a0453f85730dc2018c53b850d0e3a238c47085250e5a1ae436486d9016e213429a845114f23fc437984071b1902de2dc8187205e210c42c910303ba21c423583dd01f629ec436873c80c706ec2c28ff70b7a29e428a80db114a29ea02fc5b103fe081c0b5857506761d0c02f8b2513ee2cbc0c2858700c6229c7f480830e4e03445954063a18e2c9c49489251256249c2ba86b900c60e24388870f0e4e1bac325888080bf15d40b585b10376060c02f8a130d962e845cc8587010611bc80381a280bf060c0dd85b70aea05ac2d885250dc60fc486a87b30f6a1d4c3dd874f201e420c3aa88af03a614e488381a3088e1ae480f805f0e5a1c642cf8735016e12fc1b9433b82d616c40ff833b124e24ac5928b31030a1c7434086ff165d0cee2ba816b0b62081c0c186850df60cec3f88ba30d961c745cc8083216a229a3f8c18302d616c41c691270fe21e6435c902f20fe29d48588baa867705ac2d8833b14361fc442fc71d21691b2e0c181bb0b0a16f4237851503a61b2c5ce4685830615d40b585b10d0a12c45d087f51776020c45381a30d721e6483f902f14ea2ea23fac1bb0b0a3fdc2de8bc10a2a036c85f8bc68d9703f481244b1830606ec2ba816b0b62081c2c386870d9612c486b8bc303a6219422887a5177a40bc28a8a1503b91b2e6cb90b107ba1ae40ef87d50a711a1610388bd117e286450d86818b0e1b2a237cb9b1fee16f45cc84f90a22020c2378b9c89633fdc2de8bbd09f214440418bc908df11b482243738d121a14340846f09610cf602780ee8677284c1c68a1881af0ffc21d40d18c9e427a031c3ed0e3606f437185b7030a05ac2d88525034a1e643cd87f518c621643a7900f06e20dcc39a81d3220e0cec19e80630c3e1a0406b80d10bfa217a8abc3350875455688d84e8a2a7420c0d1515180f208cc14850d9872a4362884c04b20ed2b7622685ac88f711ec3844ad9810a04d256bc3f90875226e03e820703fe27ac5598a4b15ba15d48848adf15b22b5c041863911364544568489b871a1b840848799059240bc44d8a750e122b4c56dc6b920fd2b668848adf03fe2acc10389eb0b0a3fdc2de84f90a2a2b6c07e8ad8a2a32d7c88e4ad995b244763a18ae095b32b642568183120e241438e911d0e5a1b644ff865f080e1cf2884c1ff1566241c482820713d6161c3658ae12212439c56851098d0e13e42ba86e307e2431c56985430e361ed43a98831115e1cd434b868915b614542888ad715b2020c88446cb8e3a1ba439c90e10e2a1b2c3628621174944de396864b0c8a4442891c2e90875437e2b581f68493092401646058c4218142f94d65838e35925dbc23f05192ed63058bb19b1a2986530873c975f40bc2a14bad8c162e9632f85f2972f0ca421d4b2985ba0efa3d0c0fd0f42139a56ac64f0e29285607e8bc88d1f03f40ee440388061c9439d45438382448a03ec07d0b12170403e8203142a2b542a18baf01b607e459485890a162ec45d68b97176a1d0c2bb8639176e2e9486f468b8d1e1a2c2f94bb38c1a11925d2c71d0b6606ec228886502d22e943d9882f091212442a9807903be06d41ee856b0e752e9680790b50a692e5e5d8854315aa06ac31b8bb1175a150c03e820315aa06ac50a8baf01b603d40fc8b290b122ecc228909f218e1b3c873864b174a43845cb846107d6107c7314bb180fa16242de854304062b540d58a15175e142c06d85b303f22ca40dd851501462ec425680fd114a06042a9901109ca05a4422d12d1089229628584ad01fa22860ee88a50f65150e03e8ad503f22ca40dd85b9040628542c48ff70b7a2eb427c8511176211b407e8543176a15dc3a18bb70e3a452436e86f522a22e5a2a1c07d15aa06ac0fc8b29040628542c485bd0a222ec407e8ff7175a11b427c81bb226e13a442587bb0a8607840ee8b9707ba060437688a0a2a3061c24681dd0eaa1edc2cb87b909c9452639c873b0cfe0f748a484e8a29f06ec86a514d8376077a23bc4770ad942fe07e90bea29714d43ce84caa293212c3dd81e0a28f1e948178843224b44940ee50ed802243b280fc5250b72061c86a87b3203e1ed28a2c0bb01dd450e3948740a28311c4277513f895a20da89ec05108c544ee07e81e0911f11b444751398c1a119a08bc1f7022b045408b802c90e311b443851378cfe1a245db91358e3a44ce3748738a263192c2f946158c2a41da897c0a3202144962a984e494eb) (ReplayFast.packedGroup 6 0xefc1098003000a0cbc1b78f211f6e3ee47bc82b707422552197c2170426005c012832f05b619ec078436f842e084c00b80250432000c6cb836f01e6382445e896912c6241406d8ba686df085c10982190006365c1b78e0912d218e47fb896086df005c01280ee800b085c1098017004a08640018005055e03bc704400580063ce435180031e72085c10c83bf042625141b78f0d1e3a00141928954928b085c10c83bf00062514393894f1e8a0c947c8494f9b2e253c10c80030e0e3eca7a2c21704320e841928f6686df3ce410a821904ae0dba79cc21704320efc10982151e423d547db8fb91ef20adc1d08955128a09441928f929e4b18ec5644d918c722b225d5cbab04d2097413a8d8097572eac13782571b212eae5d58d849e3f3c6c1618e449dff3bfc7c18f3105623e8277fceff05660af47844eff9e2e0adc7b84e2f9c5e3cc472e82bf1f4138be7178e41057a3852717c2c305823c5a712cbbf0b9138267048e2f1eee0b0c7124e2f856e0ae47244e099dfe3c7415d8e08973b2e7479782b91cb52efe38e80f8973b0aec15b8e1294e73e0471782c31e0d29861b0894782c60d3a346c533171d17266c6871d14c10dbe1368f50800b3c7c1d08efe80073634379871d0e7a2d7c7ba865f0d1a2e5c2e4800305ea09341b78011003619dc17480f710e1000e38e873d177e365c38e873d1b1a1bcc5cb85cf1eea197c2e480050d1a000c19c83bf14e6251c31d898f132203e44ff49479b1a3dd438e873d0cbe2e5c2e480050672251c4a28fef13fd29ce7b08efb056e3d1a002c71d0e7a000c7ba8d8d073a29cc79b9123000929ce19c86d90c1e0d6a4b8c013004605fa4abc011003a05fa346c71d0e7a000c21d82e30d1a0ce438e873d1eea197c21d82e3077e363437986ef12ae03e433e468d85d200160028f45073e3d0a1b7c6f3049a1a347ee40039b1a1bcc6cb800303b32e5c2e740038e3a1cf432f800306de3dd419c8d8d0de61bbc6cb8b5f12e210ec80382e30cfa0efc0ec83ab073e392c7bd870712f225ec53949718e3a1cf432f800306de3dd419c8d8d0de61bbc5af85c908760d6c17186d9077e19f40ec83ab073e2e7478141d992e225cc539400388763c94001871d0e7a197c7ba8d8d0de6365c1718f3903b20ca47b54f398c06183c79c40038e3a1cf4210843b05c63f1c301860f0c1a000c7c44fc79b1a1c7439e865f06720efc7ba86f30dde365c33e89571c960ca42e7495792aa255c5394f6b8b9e08c479ccf891e720adc7e34f37842e19ac7b582ac9e4b3cdc38e873d1eea10ec32f8d8d06521724393826104ae3c9279bc71d0e7a3dd421d865f05c636345ce8329065a17247958f050576383c3508f3709ae03d2803c22b1fdf1b641ad4b9d84361c7439e865f067236342ae835906b61b6436d81d9173a37640bf4fdd803e00844ff45c98c1e076411844a9809212a2001c0031e7100161d283ab1eb5000e7e38fdd0c020e941ea8005101220143379051044a000c14f40058ba617241d283d5101219bc3f78225000a0d1a7bac32508753dae01389fe9dfb1c1c7264e6f8e0e3dea725ce4b07560e7c7c14e4b9f8e0e947c44e2381b604da703c33308753816157843f10e207ec7f281cd213137c628885bc9bb308142e04dd79be60adc6f84c639e5e396c15f8f9e9443037c06c8a20978b1c7439e83bf177f0b8c21d44b189621eca5dcc2fb03ed2ed636b860d20852eae1318ef4974f391c3838e4a973f4254077896503992e76014802b13fd076600b801913fd07460e8859503b12e6e10a8213051d2e6602980570a81165e3db87b90f6a16e407e846d0eaa165c2724b658f66036c2d9912c966315ec0d24b2d8b5207da595c57f094d2c9e2f2865094f7180c1474107820e042c01647eb8e521faa0f9c1c703e529e62af856909491de622988210ef129de1fd81f294e7197c7f74a718ece21f252cc2a3077d285e39183c28d0b169c39e4195830a1a120c8c19503211a0e28384ad08da1a0a42dc507095a216a440c16b0aea06ec4404a158a32170a509c5730aee2a724fbc74314ad276e0c281831569259e37086df15d92596202810f03e917162c285210b89155e2da846d0aad1d5e2b987570a7124ae2d8818521f924a60dd8dd0924f147c2e149258af6020c08445eb8bd619f2457d15503c9226e2d78451229522060c38dd722051fd623687f490e321c444988811ed60b0c711489385620afc15e8e2891030adc15c8e3a90e321b47888e0705763bf2436c86d1c0a0b04781486d856a0acc706447f9f4a391415d8f7484431494110884d10ae403c42c8759112a069c23f87088a93060c6eb8dd088fb1d0c544447b8e862aba110c5250a92088423e81a70f321d6442c889d08f511f623e848510b2224c38447f5810641123f8c187030a2972249c49b092615b2312c6250c4615b23a9c1831bad0f6e2d784c90f3a14e203ac20b00ea0f6a37fc6df0dc2289237ec18503491b2e22891068d0b060c59b459f8d561f9a270cdd91ac204a473744bfa212127a258c74f03ad11be0c185430f6a1c0c84187a686e7409c0d1433b872a02040d0405f913601f402f8a7d06762e7c5af8bcd0e86111c5e5433b83fe2cb40c18207142e25944b38373177215e4041833b179a453c3a187b51796420c0d483890d9e1c9c89b870e8677)))) (q (q (q (ReplayFast.packedGroup 6 0x25428d9c63b0c722de2868c4510a693f1e3c488568a6b15cc2d78534859b1bdc86840f3859a03ca25fc6d91f8d11c623885150b0a46cc25f51bfa0ca1dba853c507214d46e628580dd237246c2802c4ff200946f62be904aa37716142388515094146e60998789108146de39183c51ffe0aac33e51b58efe04d2427c083109d21ee0b4917a8d8f444436344bf8a2a11c42c284bf10f546ce3068603093d46c628580dd0991462e818813296530c8c5944f2586463c922a7c5b9095a03f427f918b03ba153c41587b2a35f180c32844698a7601742344f25847e3c928d6c6d90d9236f28d5c75b0f9d1b1e39686c71fd546a604381a8a34f085410b86bf1dfe1c9a2f1c5e30bd219428d2c5e10bce19428d1c6250ca1278e535808513c5185602b861488c7118c23090590096181c14951a18c1a11828cfc5dd0bca194a8cec60b0595466e24e865694c3089c1b0487f94c20d6a2f7c5e30bde19f22f5c49710fe11922efc5df0bd5466633282ac8997084c10b82da898f131c2c984ca92b312544ac519797220c74522512d8aba157c1bd447588ea025c2524a1da25a0fbc1f88a1ca32b01940525193955e114455051918c260b4c85f518f86ea0d3a5dbc1830d1d03ce05f80f286130ff47fc4249861609241844b29844e2eda1fbca2b01fa303a1bbc3f7069210ec5948376a31b084c1ac43e787ca0f845ea43e387ce0f8c5a0487b8b0a145443d518b895a03f40ee911b09c946268658136a30f1b8436f8be09e4b089c145456d889614ac2b64d919e4a18fc6c851858b9e180c80f518385d20b943a04167869a059a722ce450a66379a0b3c18902cd442623a91089f93086410a837c9d5f3e747d285331d5d3ac67588fc50a663f221f1c3e107c5460629285af105545fe48d891d005912e625c8488909f141c31c884e8d630d841ac86b1069d07ce20881f2a2fb17042ae88328f471e8c0fa51718e3a1cec5d8855d176944160cb841703e943662ad85be89eb044c34984f483df14642df855b0abe13c42d481ee8d9716bc3654a698c7618e453443e387be0f8c59c49518b664412449c57b21b1213e2b8884e90db15ec8b842cb8cca0b2a308c2b512a1149e449886c821315ec084415f8a4e057a29ec6110a79284e31085ce865f02fc19749658af6284a0fdc1fb12c935962c390e0881b10346b2517b8afa15026ecc5891bb104363918b62818f16b4063810ca2e31b841c687089b33071c8b94bab8afa410a050c4490896179c2f085850a42127c25080a10ca52e7614282308d7f2eac8b886bf1df6099c6cc4a73973a29ca8bcc32501ad0cce1998442975f2ebc42643b7876e16b28bbc50910d545d63838f08a2cf1bd48b351738e4616b289dc3ef227545c65d58db31e2e09547a7516f8b1e439a8b6c28721a5435e14390d6a2d706f43e551698b1e14ac22586ed22cf063c2b644098812000a8b2c44911bd0b2e165867ca2c7163c870516187fe0d3a8afc2870e1d45762038002a2b7267422889a4a2b3089c1ad485b8b6615e40b5885a8a7b14f423351318c8a44c23e5c5750f95199e31086670be52c965d18b2507de2e528abc153015141f6028860d20f9452e2699058a26f0f3c57e512d94560fac5125123850e08c229dc20d0a7544261208076a13b4274111510380d2029287ec01701ed435e30490bf809e08c285ac28b0e4d42660e08dd0a0d318241449045809208c27c8c2831f2140963e287670111407e2f2867ca00f00e48344fef893a02a27eec2f108753f1e36485f29f730e244404fb38c4e09327c9c06900ca0c1a124c2a504913e46313806904993e2641890ee9eab00e40e78f549ef3047c02d80889eef06dc39a4f6b86a61cb27b3c36715850ea684e8f0c874f0e9c1d443e787d20f9c1f18b329eab1dcc0704f5180ba38127a3c3ab06ca0d0a7a2c369046d3ce602e823a9e6f197414e4f21823a03c2786c0611c093896034802c9c0f018411c4e058c3a08e25e2c65d0b3d2e9e030861b04712e7e40987d092c7019408d459f8b3e0c824b0c03b043d255601e8453207a038a2cfc59f05391da6414876892a302d414e494f8b12080c844494d937626e40164945823242ba46fc5810d9a410a460c4990c0e012c233489b8a7240241bc486b8ae2226a1b7c6ad211d0d7e332860f059e19f2197c2cd009e03da002c34f06bd000e00180051c4a17b42f0843b064a19f20ecc1d91e4e3bec12f8d8e83b30764129826b1b3107666df82551eb1000e38e80051c4a11346c685630b5a178439e867b00063cdc1dd8bc4800719ec0028e25003217840018b970461000e33d80051c4a00640138003087a03bc0a6843a80071c740028e25089a36342b185ad03721cb435c84490056000c377855d1b2e2d7c26d81d91c1221c41a7830f087a2d8c0e381551fee14446ec8329065e21ac46f88c1120623fc48c88b906de244a46fc94d1276233c4d9836f138923062bd85b102d614e442b87590f5e449c0e980d9118121ae46f88dd11e223b445a836f81fa21aa197c97b11f2273449087f112a20e2487f41d99b1a1c742ae8421087a2d8c6ec805e800b001470381d922ae365c4b480031b1a1bcc2e787270c763ce20ecc21704320efc2f782130052005c01285e3000636342b1856b0e3a382433e8e05029a2e7a002cd8d0de6365c0ec82170432) (ReplayFast.packedGroup 6 0x15fe36d857e912f1c1c92a457fa4a20abc2bf8897147b28f406c80dd160d225e2c0915f0a8a40ec02b8896a2bf183c029915f046115fe928857f055e014c3078231050e495492b87051daa0aec77452579da60aec77252559d9a0aec76e5251a49e49549284a3d947a037c4f852559be60b04929c2b51d9d37ce6fc82b31be549469278ec91bea0aec76b524f855e03d23c9c79302e549364eb80dd14a1438607e81bb01b20c5409985938efe1e04884874f0b2522360fe888c95ab162c3768ad4911b043c882488187ca0e1444048258b6205ac1f083cd0c611d3637490e1226a1b1438a865f2261175e236850309d1057e22285fd08a6207c412888d0d7a175c356815f0e99492e67f8cfd06ce33520c5c41103150d2e38f834aa20f05ac88352498d9e3592923c207202d49162d891e8a0971b54825904302fa25622cec59d07b544ae36d8baa8d0b1a1489546f582d615d437a524382d21dc2846c1ff211a157c91e52418a22136a91fc5b102d6074a0f8c40503e148f60ff85c092b3256438750058b66036c802523b8406405a916c2032381451e18890fa8b071b542c150eb8d9a48b27c5c41321ed3a660dd80db09fe451a0f9c10f03e5303e2fc8c0e9d2b071c39484150789139625690eb09c9359e74c8e95090a359a6d2cf8b090a36926adc0371ab548e643882db00f91e5606586650f2a0ab291bc6db113e2eac396860d09a61c8433e46b786721ada91ac3e507c22f4a919c219042e0f22918c3a51a350796370818707d615dc07e81c10b2e0792917c31d145935de6fa811f1aed40f681e80e6a033085410b8306914f11b42da85790a4a05ac2d888a703461ae43cc879f10b2406c36e901921dd48b62c09224a45700541a751638e0e1c0c7ec44bb88a212ea457c46d0a0603f44574a778a0a1b42522c1f9238121e601985f7090a14cc22a88790c81290e0ff8a7687fb0ff400148cf946e0f1a466c8cf119a48a2517d163145e290c8ae8a449487233446792290e86290a914c5870d9e1b4c912522783fe405a7ffc1c71ffd458e91384210e8e29143a48a43202e458c10450f7a162182c87b8d8ca44f489c3a48a429fff10447ff5227a09e1d1c5225163a2c6233c466853f8dd214fc44852258e5a1c3c38886232221488e0c2838d034947ae4ff8890a0bb15942ac81b48da71b4c301870e946f0fe41564a0d879a47aa4f1c5fd20b9192632487408c0f181c5068087010228da303c9e31539119e3038466a4430abc33e505d8a6641d482e86c28927124c32b43a98752088a90fc4f70a4548761679068a437006c00980a4a433486401f80431d65486675380411e59485e00982a5046148562fd8222a41b0d9c906521384a6088a908c5ab03ed1bf61c286fca41f14844ae51ed84062b02850c57921411316421902f037647b222bc5b3237a2eac0b4844f098a07420b7c16f0f26115a88fc15d02d912de25b84f6977310540e3911f1ff215ac5dc520da0ce416c79c920b8ba20d123b4c76908a5482614c9047046d481e69287031a9148160e0818707d60792901c05b0062047c04650df8bf214ec5d7c45310421f22063c0c721bd2d862a68553091d160e2c18b6088df15d42d8846f175e47a27a2c2591e8919b633682ac8803100421e52018072073c070519381660392892cf0f1e4e097477b447787e611da884c843205e4492875d0eb218107be8c98aa4822304440f748a1895a13fc07e85b301b606ec4504c0f890a114a56cc16b0a911c960b586308c93192432187249147228c1f783e11859228e5fd83e9181d1e863448c008da3210c81787a088bf0c6456c43e78da2160422f4097812e44221f1c3e707c507be0fe81ee8d9715c436542218af2088244dc57911451bd62d8889a8b2f140c2cb44bb8ae212ea03fc57500fd100e37a8402914f15d445351ff862e04d2895d12b0e7d47f68f780ad000d47ee2a88734a3f3193c25251d187ca0fa45f944e781fa47442734b858826450a506ca0d01062e128fbc243052147d65078083170d400634981128a1f182413f908689174004177850e83c702041c481a883c3210c81780fd03c607842a9848a9133114444c40f3809e03ca8f9c58d14f206d28f0d1e10d9217cc36c91e095bb14ac56e518d8432463204ac0952021044e0898513096613ca541c39315051e4e3c98824a3e314bc296834e90f3208443c47a181fa1e842a984e8a283020c003450f8966143c8a051ef87fe2e5a8f6c4ad224b03f489241b7836e07928f5c3cf00f90e062058380a3d305ac29c51e797fa0fac5ee51e59fca03da8e3c3cf238d15fe82585470afe416283bc60d20ed478e3e391ae8a7b015429e4fe78a823f9c82551e186963fc20b3c17502cd0f9e1f483e6a3bf104c8eec5c10aba36328edc25b1ea1476610c8217077d475e1e891c6a3ab104c7fc51d3809a05fa8e8c84b0f760772811c67f08313fd60c18ff503b90ec681183b0a39f019401650f5a1ea075a8e6c0db08a221920b3c1c902cd472e89c84da8b27164c0eb513d89aa44f28e4c51f2069471e2d980df03ad0ebe19c83aea317462c0f051c58bf6089252cc41314b144ee0e0913aa387292c1138a48911f03640eb441989f6223a11fc23f0dea10641bf44c5895a443426245bf8a2216fa8e0c5890b7d451e07e84ad228e075a88cc0db2232)) (q (ReplayFast.packedGroup 6 0x2b567cb87031f6128fe06f80d9147d2a1672a87071cd52a0654087010e063e5c79382bf1ca12a065408a850e0e3ca415f8e54950b3d0415f8e6a95033ec453fc7071f31057e30585f280f701ec0af4a1ba4ae37f24b6c8370f4a25420d3c571034e1b2a482c1211a9923860de857908a2036c0b58864917b438c869475f841a18743af484f9b12096c77c482f81b621aa3f6c71d23c514fe1298f9686971b241a5451782d62862272c0fd063e22842a984e4835720e426441a183561d0c0d081ab0a7e2ef440d874900fa376492d4489830622820d0c1ab0df614fc88987ed033a49640d08ac10a2d06862e181ab0e8644540d081ab0a7e2b845e68bc902d614642888a1b109e22f21d1c0830aee060c542870712d9068623681a10fda12242818083033a06ac37d853f105e0e8c92e911524b62412417c1ab0a7e4472244c7ed034211b40d585770a7e23845708a1b0e9218e4280807d0912081c4179115124e403c5e68bc302d61b2a470c7430355145e0d5853f0a2d1fb60d587430a7e1fb454041a1889e44ac0d5853f0fda068488e47ed83561bec29f8ac1040a24120d0c1ab0a7e068428bc743150106860d5853f24ba06ac29f84510342020c28b805f0b8622f428f87431435145e0d586fb0a7e444a0d0c501035605ac2d885770a2e43bc383870103421fb48f44517905e20d480787590a2d22f60d5853f24bd06ae29f88bd035623840ff8905a22601f21d1c5b10af20e8c88348e1917a06ac29f9113117a01f4202843c835706ac9139122917b22f448248bf88da1a2407e91550d1d166604180fd150a123431a87150dba165e2cb87550b321a3a45ec8e114fe01f492388bf117a48a253fc74703552386470819d023a405c91b82090842017a471c0fb231523860d5874700fa376447188e1245124165978905246e2f2a50cc5792125241629f8bcf0a621d1c03e8dd914fe017c48281830aea206c27c8bbb15aa2f0428f851114322f1c0418a850d121a8c8da4ad58a7e2f3c298874700fa376402f881b1776241453f8adf08a215d40dd816b10b621945e380db0a3228624b7c859109a43424b6c0fd0a0611b40c18b67214125a60c1807e920f1464916453f8a7e498a482c89f00be170a440c57901062a1229fc72f035614fa258c5b301b606ec25885908a7f1c743a48adf0a7e2cbc861807314fe2e841c288810afa49345e548818e9214fc597871d15be25ac4b4888117962ed420e8bb09103430c53f871d00e62e84325c3850c6f061442f90fe8a7f1d2456f842103b614fc3258bcb0c6e0f741f28db91741192e2de85c10db6106c3b8817d208608242698521176518de3a4853f0b7a13e42e0896b12d21c7421086371b722e844408a7f040628643258a0d21ee2ea231bc7490a7e16f427c85c10e3a18dc3928a7f040628643258b6b1741192e0dd8591030e1ecc3a7895117823fdc6f88bbb178e15c42cb846d01fa1b748a446378e9210845068413175114fe2ae857d0b1236345e58a7f07ba13ee56c842f0e4906ae0d5926d1aca241c482853e8357427c92486371786161c93781ab12da25bc32286cf0e221b9c7f84477a0e611da25cc57108a213ec23684b88c6f12f4937864b2492286c34381ab247614642908a8117922ef442d86371799192e937807d097a161c08e831f0a16192c37487150d0e06ac89a864f0d26148a325c4bd24de161c34381ab0c962a0456a904b17992b56937807d1cc62ef43278ad50e1e2e8c35c83851255398e0b580830d963f1c711464ba4de06ac25e811d01ea036c03e90c30b062f348b786cf213e41fc1f1864b0c9e107c5de846108a2398a937cdd924de405a938c1bb0f9549be93784210d9a017a937cd6524db25bc4b69228a2471d1c03e4947928e0d3c1b08015224545b68b6835aa4d708044f55269871a24aa933c385030a49964168fe30f4d303e01b8c0ea4c7457403e4f59804200ac0cd856c9e933d641348f4895b306ec2ba8ad883c706140f15261804e00ac0e68adca4bf1d0c5e1525d8e862f3292dc42124b348dc02f4a15840e28528dac0fd0da246d20d3c7ed034d49560408ff583823fd2392c5b10e493a662d98e98914f020c453454983761522926c18512561e9c35c879b0e9e20b483f8ba8a41b15dc2cb515f8b5a1c740e25087833e00cc0475075833a022a79cc39d069d3b6e1b3823693c71c1402089e29d9f010483a4ecd8ec6023a765c15d2419221e83388868f2741ec02085330f253b1600d80ee9d830a048434ebf833e3b325cfc2ed112115fe44b857f24a20abc3078b9d1aea0aec6bc4b9d80922e722bfc57f112f225c75f82c31d9d225e15d82b91d8115fe92882af0afe185444b86fb1d8a0aec770860f1d96014c1ab82311dd20d44127827b050e17f476d92551d8e2e7c92b4ecb9d8a0aec03c8e9d24aa06cc8af4a718c8229c40474ec58afe18547688f391daa17f430788970df649441579255249a014c1188351049e09ec1438ecb1d8a3b4c5cfc61b06ce12145cf524da4aa3b3c03c8e9b0366493279ccecf00f2496244bc079112e3b3c79c8ed524b30d5c74d81b324aa49360e7819f24993ce644b8ecd055e494444b92591da61c1451e489785760abc9289259147a225c7724b9f9e722e7c3205259850e46128afc19f13bf277c06e80df13ad277e4ef80d914a1) (ReplayFast.packedGroup 6 0x234c2c4822101fa0084013811b00f626442f6852b0896179c46e86950a0a13948b38413137e25ec0c383e5115e1d4c74948dd9242234c07e8449063e14142728a771d2e26fc3bf851b026a26d48d280791acd1d4e28d89b4875b01ec0c5899080f7088403d8753075a237449f840913aa1a242f685e70d2a376491e81ff0b0a46944da9115139a112400c80211dda3bc42288485137e35fc49380a691bb01ec3a98921004e00ac0ed839d039a0eb403d875304420064226852b0bce37645e3846f11f227340bf915f13aa05ac34485431d4a13a410388d2919b03f46b048cb840e249a3a9c3ad00f608846ec839d0e861d4c23789228ea72f1c3a1839d003200ac0bf846f11fa27440b58753103646944db86391d451d4e0b5857b073a11bc0ff82071196235c05b85170e061d4a0fdc55f03f5232e1f6894291933e047b782bd1e0d22d6224900a875b01ec1d688c9116a1d241ce8449124223e438e926100e625ec1c2818524ca44ac4e648c9875a01ec464874713a923263a483ac917707f44934837895a16cc88c45f18af60e5492a43ad80f626a41ce83ad0e860fb44d643ad875a231c03d89a9021e17c40fe87a28be310744154557a2f60d5c5d543ad80f626a41ce82210032008408e8505106e22d4475857b0e3a498403989750dc206141d68ff7234a266405380830c7231942ab43ad935223ac38e839d24c201cc4ba838d005617c41a78911089a14ac2d681b9023a16d400c8027133a03c425680db1c8e31e41d68df703d2393a1d6c5b3075a0e7c4b648b5873a229e38e90c324c120de03d89a910571d0c4d6454f8106153c2c589988a9f11242258079010647e44cc44e981fa1c6c28284e88a2f07045db43a78892237c4d9407b91ca088403d83a70a2e48ec46345178a2e26244984517a2d225d41ce81db01fa4814343926109f21c6438e84e913590e9e6ec807b8b0e2394110807b074e459428b923d1275145e110807b11ca0e9c28b882b095a0e742da85250b5e405c0ff820711fe22ec0de816b06f21e9441b871924c1145e11088e500f60e9c8b2854f0a2e20ae91388dc8a9f489c49d4517844201ec47283a722ca491c00c802b02fe0e74226852b004e179c01085171fee405c05381ff039a23fc45d9261126605ac38e808322be250c3448d728a2f161c91e8934874f161c49888eb177a45944888975134a0e9c4ce8517118e07f48444517830a14142c386870a36229c4cc43a7873a45944d2852511d624440b585b1037a161c5de802b0be20d3c00c817f0b6a009c25e84ad09ce231c07884ff01b60de46f487a5074e4462273c1fd202d01ee4728221089201ec46f868709f2145c47589a509ce231c907891110b62662273c44911be26942d78183095a070425784e70e321c6c33f91331359145e80b844911be07040ed839d040e498438c871d0a2e153c47888cd0b6612ba2a7c4ad038216d42d79181095e1ecc2a188d68a2f12b40e085b511ea22d447e91810f6644ea257c1830a9d01ee0ed858711ca0e7411085b50892237c80b868700f612bc28f8ff7116a232451781830af211b429292610e3a235c2a187b50eaa1b7487244af933a081c465407b8d0e13e422488df0382076c37d839d044216d400c802b004e008428b88ef129a060c29285750d1e498448b87b30f6a1c642d880b702d6403c841882b220e1fd40d184af006e01ea28bcff711da1a1c27c81c103061a3c3da908301fa076c1ce92610e321c742748923126e145c4db44e98f7622c43db87b90d120fbc8fd84e891db3fdc07e868709f2076c1ce88ed08da498438e88fd0d12455489d48e59232161c4a9897721ce23924bbc95313420e748b492610e3a1d1c4bf4953844224644d08977135e0d8c0e08421073a2714343923b24c213e42c8871d0f6e107c3c2839d24c21c74010802702360f8411087471382248c46b8ff7079a03f418f90e1136e117c74181a10646254a4e2c1c1073a1d1c25685b50b221ecc93087190e3a460449b49af86c6161c7ac86e90e8e23f24d0c91913121d1c0f688fc931307e480b4919931245944d089af0e8e07b44918581123126be3a389d103db1ba40f68bc2934306040c28bc30dd21d1c48c49898e8e0e744bb92610e3a24dc412892292ef1d1c4a1871d073a498249bc44911be274248ccbbb12fd23c622480190056009c01088df22fd16061c2926483db365c0f690168adb1c8c47845458b021b542a24221923208844d087490e8e271c4e48587202e1c743748d970ada24dc0f69260926f103c8908f58923308844d089190e8e272248cc91921d2271a48cc2210e922682478c1c715b9088611087231782271c6ec88f1131225dc1c689af138a2ea435c8add1232071c8358936975341fc11049af821a08824c4c377044308844e4846f88120fb638e926084432f044e38dd911e215ec2378977030a0e34370802b0be20d3c4c480190b6e0fb448c8ba90a9224dc0ff9115103627140bf89af04421ae41ae446f9bb223c44c48bc1138e24645e389c516be2724237893703fe10025e3c44922552f0e2c3856c9783111c8639165003217c4015834f0d9e0d746ec817e97771bb42c38bba977b1bb45ddc1970ad92ea6224816902d645ec4e24b6583762d948a64ba3879e223a5b3c0fd0efe4302597ce7f0e0e39e2440c1831101))) (q (q (ReplayFast.packedGroup 6 0x1f0c405897719d210b415e83d492ef094c4b7846719e6010c64583a919f20bb42e348e592de1ef483385c704a623924b9cc5719e615842ac8cf50942120c0978a0692ab047409d808d090633d2472c237046a18740308cf90606322a03accb311ca086c03a852f06c2011c294895480eb086c12988e519de0b0c4b98ceb06aa32740e7842f00e925ce11985a50b4614a429785630aca0ce41be83c712e63274023897582fe06bc65949738a5e05a435849318a5214bc023895491cb25bc2338cf300861f143b387730b8e094c1198c5700ba23fc0468cb318ae120c67a88ff019e010c10d852919de0b0c472815505d628bc64584512325239616d90b488cf1f143b3897318e6239429484671262315c24b84d3013124c601d85c704a614a4297805d11fe24c40448c9d033a05fa47fc11f11fd23962e382530096015462b8c9d00ba067c49888e511ff04a464582eb19d1119e4b98c730076094c67a84670096015462b8c9d00ba04ac498446799ea31cc3e2876708ce1a8467b44678a5223042338c5708f2017447f49738a5241f24b7c96f04a614a44ba45c784a614a42e387c90f7e25cc4bac60119e641f46398961058633ba4b9c5c70f921efc4b7d213007f00bc01a803f18ae32744b6c9651965171e678836904a614a44b6905b0f7a25bc885823b19ee171c9098043006a33cc4608c5692df094c294800100ba484c90a8c570c0233dc4608cf292db33bc67883690ac61594119837f04a616942d1852d0a5e0f141a78ceb046e0e7c2e8834292d70114295852f0176473a4b2c5290a5e25560d7817e92a7329c0cf8c60929b32940cf8c5e926f31540cf8c9a926b327c0cf8c58926715642d6493184aa00d40cf9025242524b676587628efb137c78687cf0efa0402486c90d184d248e90387071a5124662b88b16921b1d2462143b98cba3d44823829c876f0ee41db48ff825602320b1c16302fd23c67228e3c87db0c5c1f64455890a1152477c39907aa0d8c79c48ed8e5243e2473c03721bd223e283888e90cb084c43248e580623de246ec57b244511be1fe846e897316bc25c40a18af20282461c0791ab5229e2ba9244913317f476742d385a6435a124d0190491223e2b9889890cb2e6c8d3482b862e46e2068c5af01a10e0637b83808feb0ffc7c847d784960dfa3a2c3d1111d1bf60cf808e82df17f42998955001a05ba342c05120fa13645958bb2853719743eb829a8a7f3c9c1318ef6888314fc220912504b2098478b453f8a7e3d24132826d1e9d14fe77b8ef504e63bea220c25104ae14fa207c41d0d260464342422187f21102076c5730a4a16d4236896e8143140c3fa407b8b8616f42c4820880e7028407685ed0bce103c34a886500e61d0c491407380f601cc0768221158200640158bc702fe1bf44d688eb134a1a240b58ea48dfb2f1c83f83770d721d0c4bf88fd13a218de1c6906a8adb1d1c491440f8142477c03d43938aba2242050c865072601ec03980ed044220ac48888a703721bec2da840f12ea1b840c3856d118e47b40508bc711d626644d2896508da149483091268adb1a3c450899d1fee48344cc43ed81b204ca1c9c07b07fa1c8c03983931bb2081c491872d178e23f446b86b9016e27421c9c74301d901ee03981db01da01ec1c989830e8a0fb44ca439380f603b4237839280e703b403d86fd118615b403983938e862652039c90d11ce10244c18393178e1c74039898d0c6e25ca2b6c56d0df923361c690fe9187430c37e4541a0860d5c2a048af86a20d4c2a346fd8dfa24c4432c74901d91bf603d892d01da0ff43a1894281db1bf403d80ed10ca24b2444c2070b8903b607690c7111203b42c386fd00f608844c1890d037637644739165131a15d42d8816b248e49842de88c30e3213e425787f5130e3fdc4c2488981da111c44448a7889a14ac8b948898dfa03b4432888900f61d1c4ca48898b0e1ba44538f5890f70f448704865a18e03b23a9c3f10dc63ddc8a746fd81da1bf403d81ed0e8e15b44ca46fd81da161c91e807b0ada260a1f4c3dd22990eb631e90ee861305ac37e40ed80f61134295899101da366449f40ed924203b43a988f903060eb418484490032113401581bb0a3e42248e48da90ade136c4e6817f136a033c0b58865247e3a843d4848322a503b63a988f9075a0c2449083e903761124226851f040e136c4d480cf01da25ac1e8887b0f4a40bc7f68b6b12f521ee224923f10f50fa64ea875311f20eb41848449089a06ec28f820709b626a406780ed07d225ac6e883d10f661c943a7887b939a21ec0e843ad875a1d4e8f68308875b0884184892111f226fc05089b510b62f1c4e6430980f626441108019004e234c1d688f912420c244d485050ea622bc4df80f109ca036c49f888912f60e146fb48af8ea6088403d8991075a234c47c8019004e00846d489b5014e020c2b6893f023623323a9c3ad0612082403d856d13210c2601080270612046c03d908d13210c26110807b1322234c46e83ad11f22484457893f030606ec0ee87b70f721d4c45089d5137e3fdc18489b50cfe175a3a9c72f124206ec1d688f90306234c11085ed0bce1a5428288a10d1222fc74b8753137d237607d80fd127e22be0e38a42875b2b04110807b13220eb433f868923aa27521d6c3ad127e24840dd82051352) (ReplayFast.packedGroup 6 0x447c2e88001047509260b7824f016233ac64e8ced073633a401f8cc104fa09fc62b8cf70066447c3ae8801051502c60b7803f1982089c64e8cef0b4616941e38ceb19da02242b2855903420f3c124836719a609f413f8c57036a33dc29e819f01622a32124c03f1982089c1278ced084233bc1cd8ce90422416c3fc839920261c1c0cf8cf720d2315a0b7c03f198241b4044c467007e3304044804905260e6c6748cef18e60b04109852b0a5214bc2b1856519da17ec11786fd1182082c679803d0ec6096466986271f221fd432a837b049210e423c849d06a60d4409e8cf519f632740ce812d0982073c0b74763811214a437e88c119e633b4233829318e633bc01f8cc10b4a168c2b185650f4232740e78acb0a6633ec1a98ceb078e2b141cf876319e11e8601f8cc1011201244b647638fea334c1be8f668dfb00fc6608089009214a42978975073633a46768cf704e6119c6398cef0ac6156464e81cf0e2a1c1c56645fb873633a401f8cc120d21c9c1398cf688cf02241cd8ce919de31cc160803f1982158c2ac822704fa0a246768cf708ce32740e785fb06a633ec389870515bd17ee6698ced0ac61594675837d06ce2b42233ccf719a633b401f8cc10ac615942ac835706a233ec3898ceb06fa1c141b38ba081130e6c6748cef18e60b0401f8cc10112080611381a0811331cc62b8031073633a40948293084233bc160803f198214a429785630ab2119c1168ced04e217ec1ab835119f633ac0448cf70e261c146598a0f040205fa044c39b19d209c401f8cc1045e084c37e86fb041633e40448cd30c4e0e6c67482710dfa1bec356865508f21e843b187f9011a0e6402c83631f651e8682d8869011a1d9c3f483208bf7315c1cd8ce919da09c46778c73058200fc66085650ab232740da81cf033e470a044c39b19d2022483391da811301741cd8ce904e200fc66087630ff202241cc819f06ce17ec64e46fd873633a4509905f19f2334c84591da8bef476c12d908a88cf0e6c674872704e233b209ec13d23290a4e6778c730bee32740e7839b19d20b0401f8cc1042633b4216807d044e2b1c139825919ee334c3138467052517de01f8cc10b8f168c1ab872c8a7b14a42b08559094a129c26a8614873700fc66082d50a7a315c01f8cc10b4a168c2b2855907360d5c3098c9d0b8e08c48c8801119de31cc1a981cf19d60f1c67681b5033e292c5248a4d04be09dc1e5839f19a633dc5278cf107fe3eca2e3c53d18ae00fc660839b06ae3274019824f04f60a1c6698ced19ee017430d85c719e6121437e876320ce08ec1b3835319d5171e02e803f19820d5c64e80330a52201c23c83530dfa24b4675439b8a7a00fc66085290ac2156467d85c70736093c13d828719a633b467b85f70e0a1e8430a880709a6129a3d0ccf70c36315c02e803f198233cc242864110ee419c11d83670bf70d44675439b807e33040298cfb18ae15842b18559207608c46798ced0c1233dc38984a50e0a09dc1cd45c799da14f462b8c9d006600fc66085290aca15640cf81b50b8e093c13d828719a633dc02e861b0bee1c1443c8cf3100e11e453845c78a7a315c0cf803f1982168c2d085290ac2158c81d8cf30a6629ac12f8cd305ce0ba48c18cf909ee2abc3448aa68a7b00fc660853d0c1e2e7229ec03f05aa33021fbc5590b79082e3108466816314a42e34075890a239a01fcced00ea334c67783f719d210b415e8265016200fc3df87e704160c82233c52d0a56180c5d2420b99d2082c645830105271a7c67c420b823a0484091812718e6315c67a804500d20a0c7f7403f87ee33a41328cef057a00fc10f40b1807e32cc03a8cd30526315c03483f719d2099467782bd19ee17ec10587c50ee6085429585290a5e14f40258467092e41dc83e802d19ea12f463980b1025a039229ec29318ae0fdc6748cef057a33dc10d8cf30a7a17fe16d81a08a7b01d4669806907ee33a41328cef057a17ec10587c30ffe01140a38965193a14f423c80a7033a0a2a29ec3f719d2099467782bd0bf6082c3e2882700ea334c10a852d0a561a6c44c8cf919f618b45d6429399ee0fdc674826519de0af410d852900f20a4c393853d0b8e0b6a211d07d19e50fde03a8cd30b4a168c2d085610ac61594174918305ce0b9467c84f7191633c40fb83c508460cb43d083f70bfe2d021fbc73307ed1e862d285a300ea334c17283c519e20ba467c8cef0a5a14bc2ac839f19d60d3c34b8cf721ce42e22ffc07519a60ba467c82e50e6633c2211ccef00ea334c1728cf1084616942d183c50aca0b9c0fb8c8b0ac2168417484f719f2158c8c185ff0f421ccc5a547a191460fbc65984df01fa33d40aa8a328bff1e845fd45c788f212142438cf3227a33d229ec03504ca087c3e2876700ea334c34d853d19f20c04645453d80b6048c0464467809614a489c439b890a2e1a145c70708660e6a03ac5c704a614a44b787c50ece01d430085ff0bf633cc67d8cf720fa23046398c570076017447f808d011211e40cf853d193901d62e3897705d6094c4b787c50ece119c679804300ea31cc472836719d608644bb896b18ae01744aa80bb0b8e14b41b1852f069e33bc119821b0aca1564674828b085a25cc26b80f1009a32740da83f9033e299a4bbc96f11ca0d9c675852d06c614bc1a78cef073a)) (q (ReplayFast.packedGroup 6 0x3b6a09ec0b5056a3cdc3ee800f075604f4117822d0332189c0b94199842602d414a820f019e16942d0852d0a5614a429785f30cea41dc6528d2b1a5a00e40ae84450eb6016411d802c827b04f415a872704e609c4698906918bd04f613f8172801f347415a80b5052a083c06785a50b4214ac297813d044a1ef40b68ca5007205740cc8347042217542e9836306ce0d9414f87d9001e016466d82150c5a0c0412680cd05fe00b41148ccc844b414414c413d827a34ca0ccd0530fb60a6209ec2b5016a3cdc3ec90510fca10cc0b9813d194905b601d8265043d04f63f7866f056a02d4107803902ba08441a3836306ce0d942e585d5044a003c02c816d049e04f20b6d09702da322465f82fd199905ce34d8d3082db04f413f8cda827b3ecc66d40b1885a15942ac81b50162219c62840b1856a04a41388a650536067c657408d856a0682005c001056a00fc2fe8445016a084c29485650ab2082c005824f04fe089c04680b102d214cc0da8a7d033e24dc6348c530c3a3cdc02f87d9070a419411b40b184fe093c00082b5016a02c432e8f370fbe04f46288c5506a21d7c3568c5a827b0ad405a8129027902c6113827f000216942d185630aca32bc6998ce50d5e0d441e38d1b074a02c209ec3b9178a10b466d408d98ba349c1dc8cd88017084c1058001056a00fc2fe803d088a02d4304820f0a5214bc09e808d18ba328c68e8d270252014c1a8865d1e6e343c3ec83a50d5a1fbc3b2886f068e185c005865508f241d40bf408d807e000415a8213041604f405a816d02de04a40468351194a32bc2168bc4811b00fc109820b000204f415a816d02de04a401e80b50b4a168c1e38173085a34cc6888f3707721ab43ec8cdb0fde1d9431388691b9e11e404641738c12084c296852b0ac615945e28d331a360e942cf865b0be6189c1be8ce506ce2db20b7c001056a02d46348c5118be197479b8351085a167c3ec8c5b02421fbc1d286ad189e3d1c8478c6105fa31520b6c21304160ad42fe80b50c1209c412c8c6918a2315479b83510c4e1f6462d865311161ab437d86bc827b1ae429985590aca05a40da82b5016a14a41ae813d039e1cdc5658a5302da317469381291e6e1ad4900416d8a5209c44a98259071231541ba8ae8827b15642b281b50a52347462f894d04e229aa01fc5fd000202d4109804920d20a2415782d5041600fc299816d02de13040548d331a5e3cdc8cd87d90df6222c36140a98a6600f400080b5039e04f4414889908f202a4900876f0ed61e4482881731e6e06746a190c5197902a608e8f93015104f605a87750f2e1f7c6bd81731e6e32f464b819d027905be01e80b520f6207c41490510eea3cdc07381cf1a6505b635c803d1a02073c0b6903d20f505b62b18559098205b4683403f8426082c83482d5055e0a242fe8445000202d4107803f098205bc6858d01193e341c32e8351093a33f46e783a50d5a185c43a829e82df41a415782890d72000405a820f02de197479b87d9033232946978351093a34446e786ad0c2e21ba0ccc001016a41a41578f370fb6202c3ec87fd05120124109852d0a5e06641a88ca3195610b424e919b1b9e1bec3138c9b04b223ba0ccc001016a033c2d285a10a5614bc2b18565033201a47c8802d06f608ee17e80cc83333cdc3ec90650fbe197410781990ba21ab46878cd71a2e10b412c849d0b3e08e408e805901510666437875f0c2e338424e8dce82df084c10582890ac615646a1816d8e22466a01fc213041641a416a82af051201242fe803d089e000405a80cf0b4205b40b78351007e136c24e8dcf0c4e06643b7876b0fde414479b8d271a3633941d2836e8333039408e80ad015206bc0328cb50242321a0b7c03d016a32bc64f865d053a1f643ee88230ee6114c0728479023a04840548065190900fe109820b20d20abc14485fd007a000405a85a50b460d441e3803f074a346c32e829d0fb21f74411877308a6039423c811d015a06bc65b403f855e17f435c803d016a16842b0803f08f2127422984ef103e20a460390510eea0a7c072865d0a0a350a01fc5630ab200fa0b6c21304160abc2fe84450c12083c6528d3306a21974688829d0d5a1f64411886f08a6185c23c8654807f1c4432b4001807e33042e38000824f168c39640b186ce2e52044c4bd0c290006044803f198241b416c800119de0e6c67485630aca33b421680b106a633ac093906904fa33dc669837d06ce1b3c3838bde824f327401f8cc101620d4c675815d0b4616941e3800101120b64677839b19d233b4216807d0a5241f4679804120da093c2b2855918ae06d40cf8a8b079e1b3c0b68a990f1a1c1c7658cf704fe334a058ccef073633a4676842d011214a483e8cf3007e330483682d9000232742b2855919f602c429985fd152e049c0da4001807e33042d18f6b0001049e1278089007e3304109896b20d209f46458cf719a61c145d388870d8502c667680890a52108c67d839b19d200fc66082130112067c62b896b191632cc0a385290a6628bc0938cf5033a0b6426b9069033233dc23c89e280033274675816f0002093c6768421011200fc6608213033e315c4b5827d0512322c6698cf706ce2e9c3e687ff0e0e0e62000c16f049e02c464e8ceb02ba33b4210824919a60d9c1cb87f90ff6419c82d878f068a) (ReplayFast.packedGroup 6 0x333c054c25d174d017e0078d1c807f02cc09080611c0e35ec0729097046a03fc080861f1fda12b427e911b09c500ee0078d1d001e00ec68f8ca30016000418785290582073c21282cf05f601f46488439024249ac02f403b80160be4000400f8016000410b866b001e00fc01d82c10d4634c201fc52d0a56188430485f28077002c00082f5001e002c000866b042e14b4295803b0be608ac1178609007e1c9a01dc03b0342002c15180008077002c00082f90016000417d86210c2e176c00782170b4a14b4295852f0ac615941bf81f7069e00ec1138dbd0152335c66d8cdd06ca0e7c5ca40a98a5a14bc1a780a906d22c92054cd131a56329c1b381cf15a100ee296852f0ac615941bf834f06ba1ae401f800b00021c9c11680a90e4e085c295852f00760a9436040a98a5a14bc2b1856506fe0d3c66b8cdb19ba0d941cf8b6c807f09641398ce2807715942d281f70a5208e43e487cd20ce1db43ff87e5007610a41b4832115862dc41cb80b7163100ee6958ca7200e3252007c00b000219ac10b830f0a5e003c1578361007e04f430b862d051a1104054803b0d6102a61ac800b00020e741a483b3015205b46658c99197e33340e78369158502a63de87c320ce202c0588f451a5602a465340b199b6326c054c42d039e0f4a01dc5630aca00ea007c00b000219ac10b830f06c20bd401f800f011b0afc1608cca807f14b4295860480770bd417c837e801f0a3422087268017003c10c800b0076082c3518cac8077066401d803f001e0864005852d0a5614a41a9808d044e08bc32f820b0be618b405481cf016235246718259159614cc0448d3e816315642b1871304e62b343828922815315642b187130a5234d40548d311a5a1c14139868c815314a4044c4d30c2900ee00782190016082c3518d24807300ec01c8c98809714a42b08559009501661398cc6807f003c10c800b007e32ac10586a51959012e83b91a10096129a01fc00f0432002c15a82950ac61564105803f1a5e35040e7817306a6348c3898d4504e61c1456f8227159900fe00782190016082c01f81cf00b100fe10c820b007e01663528d30807f02d401c812d056a03843b987e9019e068410c820b0cbe0a54187852d0a560b6c11785f30c5a1a946928ce3085a0964190400f8016003c15a8295061e033c01f8d1703420b6c109820b0d4a346201fc00f1942002c68887371a26073c01c82b5016a033c02c92010ede208c14a8089007e12f42698d15015234646078c5b02a632da054d18d041500fe14a830f007e3464105821305b617ba01fd0650cde00fc8e28cc4807f197c296852b0426183c2f9862d19ae09745d3803e8113197c187852d0a5627ac45b82db044e08bc10585f313d23464316825d19ad0166090803f8606323a005c00f00161a7c68d400b833200fc15a80b5052a0c3c2948353011a089c11680b10016328c6938cd91a5200e40e78f370fb21f74832877323b648040738c5d025a12f405486151a41002e01f819901620234113852d0a5e10b40058caf19ca1cdc0e782591a76219c1248ac6801700fc0cc80b106a60ad405a82950a523cdc3ee87730d36016464d8ce719c600e40e7800b0112039a02cc2b5007e0664058842d016a3cdc34d87d920ca0234116822706a60a54296852f0c3a09648ed8237178a38141b1811d025a01641a7839d10ce32c4656816f1fde32aa058c353056a02d414a852919b634cc69a8d1d04b202c41dc8d3118be002c4608d2c84930e748b04199856a0a540b9c30f019e17fa01fc00f007e34440b98199056a02d46998d1d19963cdc851816c83330d4c69a4173807e085414a852d0a5614a405881731a62189c13f8609001617cc69686150cea40ea0b9c6b906c102c634d8d32807f003c01f842d1946343c2168d27039e00e4212842d056a02d414a830f0a523cdc3ec87dd0cde1dcc9008d7b01ce04b40948319097a258405883530c2a31746948d2104fa012405440b1999a0bf4644403f801e02c4313803f195e1a6c656403f8e6e219c1ce8173007e1a6c68c41738a5a14bc0cc40b1801e02c40b9839d10cd066668d918f1a7505ce0e7873700720ad405a803f1a36344c79b87dd0ee635ec17e8c8e807f073c39b8039056a02d414a852d0a5214bc1a783751a3e34ec79b87d90fba19bc3b9816d2402039c34d8ccd025212f469c835318c2185469e803f1a6d02c600782b5016a14b42978ca1195e3cdc82887e502e60d3c05883750742329a0b9c2950b4a168c1e283f9001e32841a482950b4a168c1e282b5061e033c03e9239044e093465182fd00d232146288271212d02c605a82b5195e3cdc3ec866f001e328414a8529194605b434d8c99195a0d4c13f8cb10162002c4608ca8801f0a542d285a30672003c1d283c702e60664108c69f195d066600783a50b4a168c14a8339078e05cc651918d06ba0ad405a813d0c2e18843168cad193609cc1b3920882e70ad414a830f019e073c56982db044e2b1415a80b50532219c3ee83191ea9003e007821b06720d6209ec52d0a562eb2007cccb001e0eac09e81731a560bfc69941739a3a04f466d8367042614b4295860f1a66197c2f9861702e61f2482486ab0c22174c1a2815d194904f668e82b5016a3cdc3ec9065027a066466d40898112337a0ccc25906ce187411b417384b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x405c7fb81dd22ba0e8c6088c45189613a428b41dd980617ec61a41b7836e07742ff825d0b3d17fe0ee81b71fee081c0ff8aff153a30d45178b4d01fa445c3db87850b3e1a1c27c85f08b3f3fdc61b874307fa30e20eec1b70bfe07740ff825d0b3d07762ff84b3036e081c12e8df1145e156c2ae90150fd603ec23d818301061c8c33d8933034206e40ee87b70f0a14348ff45ff8bfe431c0db45ff83fe06dc2ff859f96b20ff42cf45ff836e17fc1fe847a8bff081c51781b703060ff41d18b11188a312c28081bb117d0e8e1d18568836f3fdc10381ff145e06dc57f8c03153a2d342fd8c3504ba30dc3a1915d187117ee07e85170a0a1edc3c285f187da14ae33d81a0836f07fc1038ff70a561444259825d1be2156c2b7901501f6457423d81b70b97167c5ac447b88f62ab20dbca2f0106060c2e585f1036e1d0c60841b783821c6c1f781b68be328bc04186df0dc62fc428691fc8b97304c6258ff50be20e342638bf28a5707fc03985cb0d0e13e42958599927248a2295c207145e14ac2cc8a8f155e2a9c2eac4e9227516662c380730b3217464e192288b33060c2bc85b908da1662295c073040e28bc340852b11e5172e1038a2f03fe172c5568b59188a14f62868579010603f429e88808b97081c51781ff22ba11ec2b483a30b3f1d0c5ad45698e86311a2a0c0fd08da140c8a4453d8d2e1352295c0730dd2161c38a86351102270c34044d58a1a11b42eb8847109620c43c4848f0d4604d2263d1ef17210e060c7838083a30744254d0cf026d129e3a18b10892f294c55d8aff11022c2a23fd15d162511de2d384da88d328bc5c8919721f5102e0de8ba287031c8c205834907020efc15591e086ff1b3c85e837e88cf15a4856443985463a52218cbb91d2910a606c81d0884b45746094423955e0ff4547437f8dda439c367870f08760dfc2c586d31d810fce39483f28747140c1d143e987d231044dd89b90e8648a461f43e987d2457461143f3838e105489080c71ff10fa61f48749187d0fa63a38c41137626e434043d384ae364a1d8d0590a810eb623b83f30df10e865cc909a873f15e404383ac8737135444f439984ae3d5a1bac37507320af415f8e6087333c7c7d243759e6a3c6c1608e1886c723241ba82b706c50dd61ba8f2e872f156c2ae86328727379c6a9819f1c710dee7ce8e3d05763db21bac8c905663c521b1cf8105623e7a1a6c34d21210d6e53a914f15250d1e0c188a7109a10ec81783e8868b16bc48c43398c020ea2190c017005205fc8c64319804a43f2182caa3187e2c1c5a988a70faa24a2181c3cf22d50c0623f83011cc20ad47c3430185820acc71a42fd8a5216b2167c50708a2131a153c3ef0e4905960b281cc854b008c00a80ee853b07041d88a7485371824329429987261702149c083163d0a360e383c485170b5443f42898e8628420c6c743164502560c68094836f13bc278867f01f606dc39a426982d642ec3d3426581b2451a12ec5871be1092687a8434848f20743a24235a46a2cdc1ef8b3e82c7058c1ad422f95860e44575422d8422298c1c78383150d031e2b180c6843f44c438741bf975606fc8de42118422299c5318a6c842308445b7838d170108461c28a6316e507de15c82bb199506662ed901e82e7098c018846882df1824143865282db162c250415f9b86367c1d58db6827b085410b8304807300e46ca40ff848e0dfa073c0831c4503960fc8b58807300e47b040e19c963eda046d20f0411017e16d803f90e2068201dc60f14f500e61378ef8801f104408b400b8ac615941bd4005801e0014218803e800b003c108800b0002003c002808d00be00e4070821f0f7a419c3e1880b0f7e1f9c0d0852d0a5e0a8c84b86a30d3e325c6a38d3305e60bdc01d81cf19ca34ec30b83d3046e0e7c1b1834f1a35026624b809881c3017c007869f19a1023602f808c80d301848d5405f8016000416780e1001e00fe34f8d32800b002c000803f00b200141288259198d00fe157800504b6094412c824f198e12a462e4005800a00fc1608cda807f00fc005800100b30b3c0d0403f800a32fc1328cd88077085c296852b0075001602f80050c4e00fc02c8cce807f09941348d24800b017c04685a5007e093c007800b0002168c2b1856505e60bc43a081f701fe0934034813d000a057c0e780e719950016296852f05460394002415f95a22b841f88ab2827b33341338c6081ff1594005800105e6169417881f7001e158c2d1874100be00fc1b080e506b20d2407f82c1039e2b4c5708ab307de33341328d1e81ff332c1328d1c81cf099c62f40e5842e14b429582a702bd017e005800100be02c610b852d0a56199430785f280bf189c02f827104ea349202fc62700be319c1398c5c80bf093c00580010bb60124118852b0a5e085c03482a5005900fe0058001007e093c02f8c5104e2328a02fc2170a5614bc0248069005a183c90b403f842e14b42958c9904d232b4313803b8cca4372007c03b001e328a01dc03b00160bec000403b80be073c01f80b10076002c000821704160d8409e862d197e09a467140b1858200ec01c800f192235ec3b7866f12c2331a01fc00f0cfe00ec01c82c10016000410b80b104a2087c3df87e70f8a1dcc3de90670eee00fc64840e185820682058c2c1191235ec3b790650416) (ReplayFast.packedGroup 6 0xf343dd85b90fe20f7c0de8401086a08b41b6820913ca170414c855d0d261504554436d953e15c4298852506560db4551846308a23e721b6c71d018e147c800855d1552363439c846d0a020bfc3c5836d1e99100647b88f90d461a7c20044158db246b41e843a7a4920fcc47b88f9074d102692483f311ee23e47c543f38812108c9248195046a105439283f28847492420c897b12f23e2a20cc38515b624aa20ad249079a192c5e94409a49210c420e871d1b1a477439e855d0dde1bcc0fe86930b7a01cc27c864b12f22f4c5118bed037a0f347f8883717cd0fce59b8581167d0f9674e8ee10a663ba21e8c8910ce627fa1e4d121082a15ac856439f882a071c1e441ab89fe06aa1b8cb33163605ac7f441e58d2601cc6de40e586460682063c51f0b7901fe0c2838500fe499459d407d8212079403e80c701ca2b02063cc2f06e230bc0638bf10b1227344e585c1040628bc1cf8f8b18210e7e2de84f91fda1ecc3a781bb079a25441f48df1188a21ec29540c7818e30ba0f2c74903c909160de83cd03ad079608483d100fa04242c48ac103f2080c5178b47037616f438e89a513462dac5ee8187073e2ff453a87b30e9e2efc0f283e912a222845068c290d2619cc12241e58a3637c460d81e518510f463a18c30873f104c0dd8ff90cfe1a4c61488a101fa1a3c1f487b71fee1ee42eb8c1a813f0f440d0408d811a206a03ec07d07e601f404f839f139a272c3a38c4b074f1c7420e8bbf17610e7e03e839f013e2d640dd85910f6e1ee408483e518221d1c62591df08261ec41048ff90aba483c1d3867f0b7a30dc622851f08320fa21f2c1bb0b2240bc40a83e5139a272c1c283cd086a1d1c18f86a30d3e312c517920f0fda100685891ad1fad0fce3a48aac873f01f404f80c717e10dc63a38c4a818f1d1c5b58c4a813f1d2403e409782322cb47fd407d82122a5c617840117ba1d0c618807d07d2025c1f98b47018e28bc104809f1036306a063c185241e306c31c80c70f6a211c8a683dd074e3fe48118c28818f218456d886c812f01f41f48109185e1d0c618840117ba2a5c2bd80c7145e142c04f8c1b012e2dfc04081e3063a1e7c3c28e22813f18e44928759113a027a063cbfd185e483c60d8639018e08860fe917c818f30bc5a38a750f6a218404fc85f10d901f60848c2f0e8630c42008bdd152e3fdc60d87ed013e19ec03e80c7145e2494041850d01b20c5c8c440c78a3e0e7a04fcc2f1fee306c31c871d17ba15ec5fe809f145e2494041850d0f321e7c817901b14ea08842478b47185211ac28884b3202a170c6a081e70b59027e5fe871d185e2f741c686e1030a26944d1851f124e16f40fe855d168e22448f38a750d2246b43da87f71fe21adc1b840978b0a042425e89a513461704104871d106610745d8856b0ace1cf432680c703ce025c0e1809f08ba1292200c109185e1d0c5b58c30874f104c28c869309ea159c8a141f383fa07ca1cfc7b10aba16f20dbc1b709e108862bd8083215507ee1cf80870ec220d2084cdd9021211fc084891b123a48a425341b781f640bc88b4109821242340fd81b707d2042452d839d08460884517850b03562a9c8018a9d07f22e5c535831d0c0e18f4711877f0f061e248178831110a2d843548733229906ae06d85b3095a13140d54221a48e1d0c55641fb821207ec1fe822116b61d0c8638b58844306dc1f48a2f02120fe45cb87230e5a182c8db81b901b60ff42d98183114a08848018607015a431c0db83e9145e142c06d865708120e9c3a18b8f063a18f46d98d5f064a03d21d3ca2f189611a45c84221a18e12220fdc2070441042608481ff1036170c0db81fb0ade148a0fdc1fb247904c63db878502610426084898b131a4574609874324523042084c10911e623d48ae922908f5042620081b707d21094517915d0212135480183a7127224ec91443a78d0e13e424b871b07de150c3da87b70f7620c43c288b1095e26c41d39228895f15e40418e230d461a7c8fd848e892f27444e792288213122480181090b9512262b48c4482130424204cc390e8630da084c3e9145e142c2d980830212312c38d85430f661edc3a787850816388c0d0869f22f21d4c5f84109945e020c1f4850b01b61d0c2448bf308120f040844489830628bc26391ef08d3224c8658468884b081c92385c5142a30d462286390ad22d7c3f68beb071a3b7a200c1b707d210045478b3d03062284517924718221d0c21244018802296c8ae847b155e491c2ea8a2e880313740398401036e0fa42d9832d145e4574244871b092e12bc2cc432d840e0cb4221456f83fe101408c87a289ab01cc2e844978e3612bc24b448989122d6a24bc74316b110265ad8a7517e510060dd81bd16790f0e2d385a907850e8e2d3872c850b06f48e341dd8d9e19dc91241b79bb206dc7fb8927202e17042e18a2f0ab213e4288840103ba167c04183a30cf6135c26681a101b237e46a680ad087a110c1db82851bad07767fb81b7202e249c51785c30a22100427c81dd074510068ae847a87472c4457f87430c722c4c204849683bb06dc2e1851109f217042b78927145e405c7fb81dd22ba0e8c2008743186e3114041868909aa03ec20287a2880330e46258c47010618e487788350eb224942008bf28747405c2e541dd836e249c51785c30a22)) (q (ReplayFast.packedGroup 6 0x3a1d7c57d0b7a1b6c2698baa86631d1c62141f381b615f42de84f903e509263a38c48846b1d1c52340e7813e30ec558831f0a16039a0fdc57d0db62ed41b541f38db6115a0bec6db17561dc40be808d1765074619881a083171c745b14135883a45c204fc09f0b06027c09a86d5237a05f45d585870842445444f8209018e256204fc447026a01fc0f9818b0b0e43a486381fb079a027c4c5898d0d9e07420fdd23b145e1a1c27c85870e8e36b44e88bf3139e1bac37384b11fd60fa40d08df121c2311a0f9c687202e161c09a807f0842082404680c70a320fa40c581bb0d0e13e43a3924923a22fcc5578c39188e061c7f683850af207ec3d9854917221d3c0b491d70d9e075e53081a0831749243a38b5a826b01fc273813503161a1a0eac21921c5062e2fa88df00aa1b344ac84d311bd04d6863904f2186111c51786870e8e2fcc5578c13063e0f7c1c28185037a0f3421a881710321d3c841895121420fa428d8c3881f7104408c846709e1003e0e384112466003a04bc4f100e501fe3a381d700fe025c2c485bd01f6430c12381f3182a2d74523818b026a310a0c5c3cd00fe075c06d8e9912a231243d58515107e0b3c61d413581f6075c03f8097218616242de81f3148e062c18f8b5d182a0f841e684f91fee144461d8c4901fa078487084090efe2f3c5c9813500f23c920c5c1d700fe2d7460a83cd0b622fd411a84b1179e19ec621409781f607543a380fb0316065c20b81f303ae01fc2108c151562291c0de83cd012e092461d40978b0a025c7fb85bd1892243427c88368493075c07d807f182a20b43d587850f52420c418831f079a06f43e58083221e143444d8137172618d406c8b29179d07ce8f680fb031622340eac74700fe075c60a8ab1104a2d720c5c74700fe075c60a8249156103ee3a3807f03ae03ec8f68a470b1216f427c818b16ba108483f86b903aa243406d84e510d6312428a8c3a83ab01fc0eb80fb23da291c0c58b5d13a627542d883810cf62fd411a8bce81f701fc0eb8ab100fe075c0ea8b5d03e6291c0b58fff08322f3c1f98bf50f5625148578785189203ec28283ec86b71424731428b8b6a44fa124d26717e9091e0dd81bd167d07560b581d483cb14240428e22838b18ac0e241d18cf2489203fc1d700fe0c7c3a381e503a10916254840a83cb1b3c8638dad213e1bac0f283cd0e5a180c4ca8993222107966d686e72186431c22383e30842107c36781e503420a2c7cd41e59b5a1b9c37586cf217a430c863844707c6427c34384f90b6203640f281bd081609243d287a90f5640bc4078785026e01e481f8169048a2ce442890e10a9a2fbc288851517d247345f242458b621c5c1c1894112862c8c3278ff116a21b2c5aa41e5882a2d043d981bb0e9e1d120e8c747063e1b3c0e883cd013e1cb438f824483a3111c3678587063e0744396867b0cf21c7c122824703ca25fc4be9224848f06f44168951154907963d4908303ca23f447d9224848b19cc86382451525074686384470d9e1a1c27c831f0b62068406c824715122f540b585750a6e074422780790102020c5ba888317c9091e0d080d9218e1b3c2c3831f0b620d6c47e88fb152606f420583df0f56091c41f83830e221c3c53786eb0dce193c7f88aa1059e2a921adc16b03ca3f8c1f942458cf219ec86386cf0d0e13e42c389951326302c7f590811cc61c343218c0480ff075c3a3807e83ab13ec21381bb0b6207543d490830aea18c421590da80ff16c403f916f1b5a1bac37390c72476430c46b88d514560ebc7f587b303421d3c1228ff1147d01fe863844700fe28ac512926713cd01fe34384f90b0e16c429880c709ce148428c83e3084601fc4128aa5151207bc555835b095a1ecc41d84c280ff297c5aa807f1671108e54984fb168110565a08fed17a90e2e2858571010a18f42288e2307161242204c5050ae2021422f863d08033e243c143f3813e10a40d043af944a3fb44fe43098c063b02116c6e30b6e453c0c3902883cb15d418441d796d608b49248589158207e410183f303ca075c5e98b37144606f41d78be71d3225445f687ab107e036c9249003059e2f8a1d7c5bd09f237c433d8bed21c206820ebd249045a2b040fc820307e6075c0f2c71d24c20f3404f90b1131e2cfc514867b0db21b241e88c0903561a2c60641d7845a2b040fc924907e61c7493085b103ae07942008fed09621ecc60489bd0e9e102c1d744018e3a49842d8893d167e2d4c0de80db12a21eac41f83af23620b3c2568b4f20062d5a0f2c71d24c219ec0d081e5046b06ec7f6862f0e89079649e836c83af08b456081f924920fcc11a871d24c2080c2c485b111a227ec51481bb1fda061c3d987b50f6e1d3c40187b903ae079451e83af8342105485841e58b7223442de84f90a4a19dc7fb8df1147229042b8846d0eaa1b74448867f03ca46b427190570b360eba1f9d24920fe1b641f9897912f623b21f9c22d158207e492483f3084e10bc04f84091fda061c3da87f70f62296436e884887e741fc36c822d0b122b0410181f924920fcc2008409096226f44df8f8a881324fc49e8f8a880337c4039841323b223b21f9c8d111a63e2a1d3c57123990db638e86770e5a19c48d691ea845b2dac92483f3150e102454883a714ba108404687ed153e1c747f6902f102a) (ReplayFast.packedGroup 6 0x1d0c4fe41a98af6218484187f70e12224c0d4848f0c6a454434046798cf21b3c0ea909f24520f7c2f38073044e400c32a4535844e0f7e6e9887e845f1ae436d822e83df061c5498a5714ea1ecc3da900f106219ec5528b65114205a45558771200604240f78aa1111e14d41ef83308d87112c224849e8d8329bc50880b71645068e04081a28d7b0e541c48a228d6f060c3da908303451ad6515874314510f060c188930782077a357c74315d91aa6514871b14461d4c35486890af229048018a388d5328742a48fb90d4f05a43b881088d231a3c578468d93ee295228bc9f70d161a3c3a18081049e1a3455f863b0a2e2c3c80191008d1f1d0c579468d863a27ca345c9f30e8627c2340cacd0e862b3a33fca6d0e8629ba33ac74313cd19ce55189e5155206ac52e448d81fa1232337c289141d19ae2ba85388c231d0c52f45eb87f23dd22ebc4f5128d167e2b3889089fb1b3c0ea43c9821e0f22233c11d08cd12ee2d784ba826713f40994571817a167a253c571214d02662f58098891f0e342eb413b871e184205dc13b017511a62479058871709f4253413d89b211a204fc13d013d05e618e838a823301fc0bc4115823201cc08a4595a33221c22c6c63516c10fb606f866b05090fae28283ec813b163404e4387957e01fc5a54245862e020c2868244846b086410b823513010a761f5829c845f229c0844133862e037407e84ad026620ac3bf8595221105e61178383070e2b3204ec18f02f202740da40ed830a1b84076466ba21a0b3a333c3892351038e626800518b100ce01980e288cf0674040846682fb05f454c45b990d62a7a2cbc28b107240122c9cb6b143d0fb607e81bb01b2164c1f6448d88da15dc2dc81870dc2165c24646538e862afa11fc385159a08fc575464d983e1d0c60e41e18da21ccc0f0464b837603f4347903107d919263a18a928c6318f46b844ed8e8e2c52275c4eb09d901ae03590148a2f145c818863083273f247128192834715d40b581a28c6314143e0424581b20912317c99b00fe2452315cb4300fe2ada30fc0fd166918460ce886307122f7a303cb1515e20fbc55e46058bba2c9a2fdc5fb14b917fe0c181bb0b6205ac81387a68bf72ac41f78a908baf1b8483c45d58a1a45022e8c863042107ce03e81f28b97172c0408085153d172e51c808713c917168fa8a6c8b370cc45c44029804a00a2261c4c30b3516d673d82b91ce916662cc8d56849300dc124459f854a07322cdcfd11b8e12147e545999b3e0ae46c445919c4239746ab80751cb1160e15a8e5a812f112c226809680c7006c03145818d3e397a2b7c3b7061515a63958360898b332c68082bf18f904be2628d62825b15a40968f9f025e371a096c12b025a36aa2b4ce3b025e355a2a6cdc904be3efa2a1c0811b5502ee16c80bb12bd15061d184da892f125c68045379bd639642998e60805300a40e645098d3a1a9c7d141f7800207dc63e44fb8d3a3b8a27ac6c51ba5139e7988e5d05723e0a272cf2b1efa0ae472b40f589ae03d2257c8971bf1094625782511e950f4633c83d084cf099c7d08f9504ee36aa270c4e11af10fa60088ec4824304841f444e19bf2047c738406780ce21ca26ac2af01dd12be12884af1e21131e4a68d1c898b39d412a8e768987130c7e684871b89130e24084831b91098e1318f311b1209dc791426384c609ac1368dc884c73efc1378dba8073098c01c44b58ace12da131c4b504ae098c6c444b59e62372412a8f6089631c7c3018666876315f41d844af84aa36aa1f4c3e91c7512a6304906e825f04bc0948e5a894f0124881419383260df2018c0b3006101c608d806d00e1125e0028c7c89233d947ae85331d51123e30a8495113d048e50589e1010e28d2090c1231aae04846b14123824604a46ef427584fe0c1a036c06d0235099e1338dc904e23efa133c27504e636ea128c84f04ce09446ca40e3833e447a018c031023e038a244c6010086095402e8483175e381223fc05b024a0402071cf0d237e038a16bcb630c2903d60a882d701e911ee3bd8765011511ae30782d5173911a630690f288cf27a452480831591118e8078344866f0abc19b429381020a4a22fc9f301ba2c2222ec3250885115e9178b7a88ab37846fd85331c0110fe5d584d3206910d603f8c25183a216c615442b8d2a188414844299c9a3c8c15c8f7a88470abc211442780fe036406f8a2c884b3ccc72f82b91f09108e4388bb52099107e831867c87cf0f9c87541e5863a079207fc3dd01fd106620281ff087d105606d8b7a88171bdc3eb44099f2a0afc79140ff8dee03fa1f9cdab1f3e120c7ce43e99b56047c74043e39dfa39721cfc013073d0f7e35c8a60879b0e1c54143af88261cf4349807323b23e2a1cfc4b5239503ee28884b301f50cc6041808514dd09262fc8454848313fc26242358e520e7a0f9c10915f107263748648826b097c765410789c235dc091890481cf03f48c5409f8392072c0838241061501fe3a4807f013e01f420d8135021a227c27c809f075e1b6c3b88bab02d2113c0c5833122521e040739003049207cc1e683e281cf1d1c073417d8e8e2ac209ac41b222a15f404f88b507be05f40fe823511a204d21f1c747182905f6210817c87bf15f445a9115113e027c210851f046a234409a8208832310742e4400f8322))) (q (q (ReplayFast.packedGroup 6 0x1a021b9c0990c1e08c4029903b092241b429b8099034203642d886b5037a12c40b5857506e63adc0988eb2896318d42fd428989620aec14483cf01b21ad2144c2890d161a0408f81ad1b4d12c625784b10d1a1a2c3408467035a357a258c3cf02d612a2257cded1bc6352c03a8dee895319245484455886e026484f837f0bad0f963918099119e285a180c3e508aa0aec7688e9b0a663b52134c30104d23abc29b82b51d5a14cc7bf44938cae467c13ccff70cf909a6134827911e10086391802080331534248400f8032003a247c0190d8d064e00c81928917006425843e780320f9a0c8c0190321027e00c809e86db00641b643d180320f420eec01903b90e0600c838088df0064840421f8032087a08bc019022d11a600c85c888c700643a6445d803212fa226c01911d9112e00c9228839300640e44449803243aa201c0192359072e00c81ca87f7006420143c1803244421d8c01921650e6600c89fe838700640e1432380323fc216dc0191fd50a8e00c85f2805b0064016428d8d2e372212bca69153e18f45364227840e110a0fcc2611c0507b613682571c3d07ae0f5826d073107ae77c82611e4506b61278d910c7a2c020d3cf0b058638ca098c48502e503c625490b90b9e195c18686230916046c0f58492814b3dc471882c11f0500fe10b8213099600fa04bc0fd02622eda039c2c31e1100ae43f88bd245608c2013c0190da6161c9124019978e0062010c3fb0519006601580730032009c010874301e202941d885110cf603bc04b85c281e301cc00c80270132285423780ef07622702010c02100e6006422589bf12420ec428890150cf601fc2e19145040e26a2052c021137e1d244ce402b8bc2179c01080732006194407881ad00fe26a44cc87430c72141c4d6802b00fa42c448386b9105e0292015c02108920064015817f034e01f40b584511d7906b601089210e922442078c4bd0bda178404c867c812f053c09c80968043008403985190d0d00860d680f10042069e475807f11b500860d680a50042069c48880f1202e08240f6856c834f05a4224807f02d615144d240a5917201fc463402181e201cc22480190056179c2f08021034e02940fc8903010245948dd817f1226195431841f98042006407881a7014a06b403f894b010207e20d3c0f100e6006401081a7014e162c32785150d85069e0d681a700fe153c0fcc1ad01e201cc2248019005645948dd817f133235b4286915b0a2235ba0d3c1ad01e201cc22480190056009c010891103f208248b2858723762ef40bf917f12262424041850d070a06146b781a70a22245a0fcc0f100e6112400c802b004e00848b285870b7e46ec0bf917f122e3a7c48941ad8132006401380ef0bda17841d8867c81e3405c0fc80f1076201cc2f685e70bc21a1c28a867d0646089c15192610e560f048b4844b0359089e07882db044e179c2f083c08647178403980f10d0e0ec42f6867d0a2a179c19183c18caa427a1d8c0730892113492040f18b1e01cc00c80271be203c21a7c34f06b90cee26b85bc866716a428d84da801f0aa4007432580fe2c1218ecbff00fe2bc2182c94900fe2402144ce7d165e181a13cc2b31bca14cc716426985820aec75585331ed9091e304902a8363225c6eb84ae8353166c50841a38af2199a04cc099040e0cca0cac9710d61063635b89288133026486384470cf1026604c81ff08b902666ec80990bd64574192917908760f740c686db0ee22d8c5d583df02d21c64227867b044e0b641d89003034606a412381b1032a09a45a98b3716422d5c2d980db071231e42cb426992522d946048c4309d230f20d1cdd90d16291c4fd89e51446283c1c486a8831b0c9421d83dd22f245746ec80990bd6042433d81a304f2091c0c686b9060a036c37a86730a16400c2dc418d848e19ec1ef822705b21854144818d032a2d4c59b8b21071209a2144ca8715462974536818701b62d9418e816911e109e65788abd15d61a3458390990aea09e43da86b921060f7c0f182270d01068e192843b07ba45e48ae8dd9013217ac34589fb13ca288c0d18fb90d7214d4507427995e22af434681a92132400c3d98463160106c65438a5d15622aa4344875283532bc458a8abd0d1a2c34274909883471a2c4fd834713c906360b5892903061ed45b2908303462e2a04cc1a922ba17ac6ec832522f2106432986110132063411383df0db608bc3628108813337640d4915d064a1064308848f22f217ac1ca808104f204242be889f0db6410c1ef860d0cf611a404c81b084f337640d4915d064a1064308848f01020e542bd865322f217ac2d8816b06761e6c3cf900f0fa608bc29c83df0e02086c18e827883df16c431a86ff0d7a05ac31d875683b70e546df41b19b8236fa0d4cdd922ba17ac192917908760f740d8822707be1ae436d810903520d1c0f7863483531a3c345896713ee1abc84c8183071a06a43da41b1864a10ec1ee91791bb245740ed86810cfe15ec0d8838d0e862dd20edd15d064a10ec1ee828922f237640ed85eb0a2e06ec1e081ef88fa1d0c0f742898d1618d4144857b072a06c2353cad50e0229fa2a4cf950e0e3e820d8cad90d4e15220d6c22714c2456443f81b1035a47c435946cd8b86206c291459d82d6167437a46c590ae1d648938743167118d66ec8674891f) (ReplayFast.packedGroup 6 0x38c221cc6650599107e26b924e88331b2c3ce82ce801f085c007440b8a0612320d1c185034502ee02780ba859b0b3404c409f8656027a16ac1d505a90e1e57e8703113e22ec0f99271070d084644f81f28277084408c85d102762a621f3c3e71b5d0ff660e807f160101de03b802c87230e441c78a5487d30af479e43e7857a362a1a1c2bd1e750a7e16d8058801b414482d8341068600342e9829e87cb197405c82a087b3072c1e343d5989a16b21c9cd090b5901ae1ab82890725019623c811d033a12cc28885d500ca13ac053406580ca01aa055c47901550abe1cc8b84832f0f6403f83d4822f065c20b9085022d03be15780ee84f30abc13c4301855e0c02015c2af0055068624781a0813302640d043d7855e0f5a1e8c2af20890ece15790be873f0abc2b84389855e41021b9c2af0cd10d1e1e881a0867b10e40d04333855e479218cc2af063106661578198864f0abc19e42a5855e0a92189c2af0f290b6e157919885b30abc2e640d5855e035216ac2af22d90b361578a3685930abc33642c5855e2192158cb2903410ab615785de853b0abc2f74293855e4612144c2af20d109a6157903a81970abc065426585b6068212fc2d90341097616a81a084630abc1184257864e068207bc2af01ed094e15782ac849701e44ad422d832e0b320dfc6db037d07be30686d71755076e04c9236835b0d4c1a8826881df0fa407781cb017e0f12091c3dd2259035e00080d705660ac466540d79a020adc66140cf819e035c04c81a122ba089c1b840cf819e00fc00c8099034221c433286d308de36b400c80990342033c369803f089221c4332843b146e008c009817f0d9e0d8206bc01901ae110404c81a10032033c7ee887081af02640d08019019e21c47ee81230132068406b82c300320b0477a80cf0c06330c43886650cfa10ec78783f904be1e546c2872b093a12642a041238132068406b82c300320b0477a80cf0c0621c433286570cfa02640d080d705860b0400c80cf10e2199401f843b08863c3c1f38a3704be006c009839f22ae361206bc099034200640678123035a035c7ca8f1104d609b41298dab1c5e3e447a541ad81ae0cb456b80990342006406788710b2a031426282951bb2106490d879502421c6450089f5053a280a091c09903420c4c04c81a1003210648ae832d1bb20afc66481ad01b2037c50889f513b228247fb8371015a281c06b825d1b1215e4500812308da08b20d6c09903420c5c4f4418d8c4e0a6a05bc0b70303092c16082b31aa102de05b82c105760a2205bc393056607ba00cc1ad0302026400c8613217e411436783571bb202dc21b8df71a9a378440d8657033e095c6fe40b79bb2076c0d6818d0132006436d81090c2608c400a8013217e4114367835306ae1ae40d08003087a0efc0ff81cd016e078e34683cf095102de05b8d551aa2352c6ac83a502d61a3c30340b7865a02640d080b71fee09940b581e284cb31ac20f40b784ca0f3c35a80b705250996233868a83df389c0cf8de483b706b40c681810132006430990bf208a1b3c1a983571bf238a47248e4d1bd6355c6ec8437033e000c1df8e57075612a20d6c18d0302026400c8613208a1b3c1ab81a1035a37640ed8437103635e474e8edd0cae067c12b925683b7376404c80190db6042430990450d9e0d4c35c81a100060efc196837103b6036435a916b0c6a27920edc3bf0d221a2c346808102bd06b60c6818101320064367835306ae068415d81ad079e03640e78e9b086e081c00183bf0d6906b60ed8dd90132068415d818d03020064367835703de10dc40d81ad0cae29546c88ed283df076c6ec80190d9e000c196868d03c71a04040868a83b702640d082bb031a060400c8613208a1b3c1a983571aea36746b4843703fe073c0018da1077e181c38384931b4d06b675f8e9a831b026481d80190c2642fc118801323321b6c367835307f20f0c0c086650cfa136c27c83e503720ccc1fe832d211a0ddc6ec8295061e042410d81a1031a0b143f087e3205e1eb41648787035a076c566868d15d61a2c2ba81e283b748fc33f89e504ca2a7a0d6c1ad247e19fc308867508fa099486a8aa0835b1a34340868b13b6224a0c6c32d1bb2026400c86db0212184c1188013217e411436783530d7240ec0d08377211a199433e83e506020ccc1a38371031a07bc34681ad03b506360c68aeb14aa06b41c48dbe831b036452389fb13ca288c1f8818c86e31a0406c866e868f006436d81090d9e1ae41a386810cfe1b043a191f4868f172c0f7868b01021a320f7c099034203640f742899ed2067c75542679c820aec7b8424b8496354a0c0c44303fe02640d080190c2642fc118801315ae4664221843b0db6042482286cf06ae1ae48ae83ff040a0cb40c082890602099c33f834722d62c6a180c6571fee4612144c6810d161a341898542830302640d0832d088608140c086810d161a3418980810726092e15d8d9a830302640d083cf0b6212a41a383708033026481d81a10c1e41b411888bd0026014c2a380190876042413483b3233103c62e585c4803302640d0903b20da183c1188053002641fc8cc854702120c040ff843700060cb4102872d0e3e00ac10983c10b4622f422a8011208a066425e85410a36092c20580f10a22060408d82891d620dcc3038d910032)) (q (ReplayFast.packedGroup 6 0x327c67e8c59126a0e945458a6500fe0e0c0058032815301642d281270aca0104808800506a6168c00083c704ba33fc64f8cfd18ea24d41d281cf14990106002812706a616942d1846b19fe327c6828d0119fa010405c820100b2097c00083c718ea0e940e780a88173049c235861306fe084c2b0856307a20a2413e80d50c6602c400083fb12d60c1a054c09915de2b141c78383223e002e006878c800b049c1a9827507aa0004005800480d310b41398b768017084c4b5820f04be41b4159828904fa32946968d311a22324c66d8041088a057405c8069015100162d185a5024e0d4c1ea83c7000209d40248005061e0dfc2d0852f0ac6159463b8c7b092e0fec1d2842d00d608045bb813f0326002c11d837c87ab09d4093861306fe15842b180b100b248741e8827d01aa18ca13ac37f06be049c2ac856109421294002830f0c26084c1ea8c7d08660ecc10580bb04e910ce62f8d1d04e2131c2b29011013208042198a6687ab168c2d2812706a60f1c0008565202200142d082b30402123463b8c7b18d60f541d28271033e2992246c0010566097a197c37f065d119e165825d0576000209fc00518f609cc12c8c7f1f2231c2048c5a50b4214bc048813f019a00b21bfc51b06fd117e307846b05aa1292210c00107f70fec63e82b318e90fee15d82b51a010dfe2d085610ab2136c250849f0512097a1bdc109152e01fc52941f983f20aec2a24335856e31ba067c0cf1e0a0b0c28b42278a8e1312052c0a505760ad47d0420789d20b0c73940cf89ca0aec28b406b81320cd403580cf040e0a7411383290031089e04c822708410d6e1bd82b505823dfa067c0cf213e01ac25f83350a060264103835a819f140c25f806b0132017c307819906fe0cd40678099007e0fec1038421889628f20d6c1ad00bd0fee04c805f04fe0a2437d90211112026401f874308ce10841fd8a3f08bd119e2338fc10d3e3e52233c2c105763da2210c09903fe08148018467071a277a1bfc503097e017c30780d501310d6e1f18a3c83d70dec1598e2c826b38c42468e5c80d701ac1ad8213089501ae1ad821303d602640cc83c101aa12fc19a850306fe0b5c04c843709220064127872d06ae0d4c210828904fe46bc23c806b026a1a7c2938e32826b0dec6f38e371aa6387401b813500ba3b32293c69f0566397a035c28906ae01ac05b8580884302641fac45507e90dfe04c81eb06b6006406a84bf0a060dfc22a83290841115622a82b31cba1a6c72f44559c661a6c71844218132140c1bf81eb01aa0fd672086971c850dfe04c819906b605bc21d435b86b60ca404c81eb06b60cd421b80d516d212fc28181a70d3a29cc0aa81990d2e01cc2e786fb1b9e145c39981f908421d2c459880d06fe02641fa83651c121b3c863845487eb02642108a2517d20fd4801813317dd145e2728e2b056e383a1adc503097e017a0f5c60b0c06183c2ee85db097e0cd428180990a4e017c03984370da612a400186a10d2e29cc0d381550d2a0ba419481eb141e2e2c566820503de400c33f810906b62e1a25fc4bf06be145a25fc665097e026228bc09920fe0b6c0ed8335040a145a2a3cc75057a31ba204c54708120b0c1608f0e8a8f38e472682bd1c15150e2a182c10d4a1a6c7e945438a721a647d182c31e3114e67cf82c31e290cd6221832901320cd4332922106be140c21e860301320b7c17c8e2f019e1a5c2494535857a384227bcf810b063e7a212c2bb1edd069e0d38424866b110c04c84f70c1e035400c8503050e0cd42bf8dff0d2e286a27bc0990a0606c20d3c1a705760adc70b44eb856e380a1b1c3630d423bfa247c3b52129098e0398263091e09b415b8544891f123c15d81f904ee353a247c54504ee360a224c48f1dc907e62248e4c83db121c2418e6683d707ac0f682c3057615141308ef283db11240f681f889cf0b242d640778aca15842978076899716d427444b18c1e014c118448fa4ae3b4c6fe82b720da3b0a113c503091e1bec04c84b1065a13ac11344b1800610dc27b407389ce01cc15d84ca844f14d42478227013215142a184b10d2e07fc29c82ed087915167808e2705863dea258c099044e14d42478dd90a861a5c29c80d503de0ca425881088a87139c15d8e508a733f0415d8e528a6b02646ec848f059646740f7907f05b6145e4b8836089631d0c37d87010c7612c2247c099091e140e04c832d249d0e5630580d4844f02641ca8503044e493a281c3950132123e01f805f03320ab433282a30c06123a1cac32d072913de1768298872b1bec04c839509d70ca414944e99bba376c15b8dde88cf28845738ab513da04cc57243958132493c1d1919d07290e8e04c83a30e0e139a1d1c0990746119a265c2b71c290e8e04c82c3057645d21cac099074610dc001924f1bb21bec25489df072a0ca41b843a3813210f42e086cd05da156c17584f7096e0e8c25fc60b244112c63608680895312a473587031ca112a63808a84893318fc6d944939cbe385c15e8e428923389c71c82b31c99123e3058a8088df24cc2de43e387c6099e23782c10576099c3838f6887c715241f182b51cde3e0a237c46f1c720acc713446f88de1c1c246c2b31c8111f69278c7d098e277a237c7071c61119e3838e15056e38c2224ce27056e382a220d1631f7e1c047e1407380e6) (ReplayFast.packedGroup 6 0x2374378879a83531bec07f920f1036067410487430e9228cc8018c2d15fa048c48685b302d604cc0de8c01081a41fc8c38be10d720e343ab413382d614942d983790dea1e9435c828b0e321cb207fc7430df6048c486874915fa19342838133035230c48d0845101fe1cb43918c0103e2075c05c91ed03fa146454d8b4b1fc21c0c4b441d78e861d2437d8afd0246243432681a9186203fc3968723180206f40328179074e2e0c0b481d683e3170c56085191536238451940ff8e921d0c0d48c3102661bec091890d0c9a141c35c84bb01fe170c560851903e22a6a07fc7490e8606a461886fb0c9a048c48686b9068a403c44a884d205e11448d081330a0e2bf40fd80b923da07f428c8a9b169616f47ef886d1252157c32b8ff301fe2f820fdc7430df6048c48687490c9a06a461886b90a0e20bc57e41a9824607ea099c6fb0e9219343a18afd024624342d98c2d0266065e0fd807c826711b425685770a0e114486641238a5601963a186fb00ca24340cb86b90e922bf406f81231466142c0d490c3169604cc61690030c9a082e43581eb883601f20d4c7430df601944868749032e048c519850b15fa037c35c8a9b0af61b6c2ce8c3082471d0c3a48afd01be1ae437d81a880cb065c35c87490e862bf403280b9129e147c06388bb1536227c5a58c31030607ac4538637079e21345f08c01205e0d24091914c80cb1d0c3a48afd0df63fdc32685771356019454d8589218637c45a58c2d07d6102c1e78be107023002032c50d062e03640328083026e10046164201914e402491f41a9a41e1934283886b0db607ca0cbc72d0e421c8c0d482d1032e4884301860f1dfe493c0fcc0f5029a170a0cbc1a9032e1c0c3a187490df61cb43918c0109ae0cec7fb889f0b12193457e8c31153606f41e785b103d605ac18d81f1810628ca0d4c7430e9206a437d872d0e46300457e83cf03e202e428f81eb042107c606c8e610e0639320f5cafd0df6249c0fe82030a3e2d2c54d83870bfd06a637d872d0e4630043909221121a180c57e83cf01be39720cbc7430e921cb43918c01135644dc3908fd90c06122c9108fdb09ae1a747ea40cf819e13920c9c5391c7d052e5188505185504fe282850d183104ee7fc873b0cbe0e6202cc0b9027627bc9248a312186016209dc033031628ca02cca2f00b242c435c92690b2503ce1ad81ea810f109c07940818352021c51d80811541049e39182c8810f06a4198808700b104666168a3309fe309a079c9ef01ba2bda066c21705560aba05dc1f9085102e60198a328163098413b8d808153107439f873b05de4842049d24f0131024630f8bda8113089c26282c10586330a034ceb31d6a13046f5405980b200cc8ae89e680b3277403f89d6806700cc02c8747118a112a02cc0330e8e1d0c51840338e8600cc02089f0806700cc020c4fd089500ce0ed8a2f0e5e1d0c6ec809913ca00cc842907f0d6a0f3c15389fb03fe48f42af81f080671cbc3a18dd913ca076c35c822f109a40bc01986b506ee4234511914f13f500ce517830301310036049802c8017002c1fb825d0c1e00142d0856109ae054405d80d5243d002e1fb80410066171c235905d04ba084c297815504120cdc13d800d045204540054041806614a400288070b4201ac26d815503fe1444020846b0426006413d8229001a002a020c25d0c1e0ca48768230806715642e0400b8b4a1684005400d84f60a1c2b0856301620b8c319400b819a01da002c3f70a520224005800506a2016412f8001001a34746878c7b074a02d40cb822510090036005800506ae0164000820f042614b4132861700660d440208d0d1a0a340467e86ad088a17f41d28197101220143f7886f001a3d1c32e924b1a060bfc68540418b461694002835100160d5c02c83c70002097c109852d04ca00cc100809900a60dfc034804104e609c412c8c5519b631c466b8cdf19c6127421680a88083158c2b2837d00020264048820b0c86010409d849d035e4702048c0990ac2158c2ac84a5093e1c4c048813b035e0464502845717022b1c06d8cbb0e0a320a034c5a30b4a00141a8800b00b20f1c000825f042614b413282010132014c2b085590c4e18b4252849f01220e2c0d78cbb19721a6c9188068815333841d284c117f1010605c80411a0231f466d8c5f015234ca05ccc7b19fe336462e8d27015302d412d83b880830264054804118ed02a62d185a5052a0f1c1d280a900fe10b49258ae281532ddc5e8924b06ce09c462a404199fa316c66b8d1b025210b42fb403384ba002e002835106ae15842ac845f00160fec000837f06bd002e00285610ab212c4005828708d61292005c00506fe15842ac800b094a127c498814b01e64942005c00509620dfc10985610ab20a24105827f09420d7c05d8306800b0dfc2d285a30ac2158c2b28559024e184c1a9800500821294808800b006602a419782d3076600041e38cff19fa09fc327806b126a0e941be8a91079a2a2a054c00b06fe02a41fd835f000102a6019800b024e01042ac856109421294309837f050e02a419b815508ce31b2054c5590ac201042528287003100ce0058565008240442ac8561094200141bf8d0108fa055465c400b800a002c12e8d008017080404c81270aca0104808800506a616942d180a9065e464400083c719fe)))) (q (q (q (ReplayFast.packedGroup 6 0x35c5398511012e1cb41b0816902c6011c077848b0746098c19485fb170e2c8450780a1171903be077805e812f14ac04080c700be10dc00181db1bb20c840eb834b0646035c5398511008207fc7fb81d30e561b940dc809683af031c0ed80811bb20c840ff804100be3fdc0108437000614ac33881d307be1cac22e80d714e61b9428881b903ad008604080c700be10dc295867120fe476422e80d714e6147c2958081018e017c21b80030ce241fc8ec845d01ae29cc39183c5037200848638dd91fee14440ebc05f012f025c077c07906520c0204bc05f205a0ca4056809681af1a8434e80730c42069a040c0c703ae41fc391852b03b2020406b848f0875020606381d720fe14ac0ec8219218e1c8c26b8437029a03bc022832901020c0400386a11b4e372415b8d8e83b30d641df84370099075e29580c709a2376446581db03fe0cec152839f1266474c2b440c7818e00a2078cfd11f1e0adc79f40a989d2132c15d8206805319dc338852b00ca00a413c87ec805314ac01481d706c500a6014852b015203c403986a10a3e29ca078c14d124d02a605486770ce214ac13c85e281530db403240298cee14ac05481d903a6077c032871d01e20db401486e483bf02a403d41d98152135c03d40a983b2170c2de85590aba157c032871d0e7602a40f4909500bd07667fb86770a56135c03281910fda052c03987490c72265a0ebc4d700bd074e00081f705760cd20d8c1b10a5506b638e81ad0531059e03f839081cf1414073414b934e01fc48f4137826e052a081c21702060bdc03b400d82ce00320dfc4df08fd06ee24184c10ed2480a0dbc0610ef906b649383950e59064e282864a82c31ca41d740f18826476422640938126318a026c357009a017c3328089007e182c3958313089a0aa407890c700c903c6166843a8127064c15e82c11c2501361ab860b009a1cac078819901260cca078c72b06ae03c41b980bf017a035c84a40f18e56134426b80f102c211ba078d1ed16c6474a049c52d01ae085c33282a28103376404c924f22ba3fdc040833b0b0e1d0c0498dd91fee03c2058c0b103b206b41e98d86835b09bc29f41a99b3208220d0c06b09ae170a04bc099017601cc13183a306e219fc32c8b8d01e2025c5074197863a0f3c1e58afa820b19c427a86cf043d040e1db84e68013040c0048104831f0f0c065413588aa0ad434d82c11f0902960528134831b06340c782c105763b220c7d2531dad06366f98df48307026445781ad0211052e16883bd212904de2d585a507760c4a058c1d904da02c2099c27f0319048e03e8b1082331054502410d984a01fc583400f838e10441a6800f078903fe305846881fb182c2348399173d034603286cf01a2084c01340d180ca031e2c390e70d9e41fc1ef4079834e1a5c039406580ca03fc03f8c33021a01e401980db01b214ac612407980ca01e40be80ff00fe483c32680c71856044428c8b49113e16f40f9855b02d603f461285070d96034442684ab036d03f628c85bd0ab643c2063c06500f205f407f807f241e19342bc8c330b6e11b408c80c7117615f45a481f3030606ec29280fd0d72229c426902f10b21cc46e8411989ba019403c817d01fe483c21a8196821b019403c817d01fe01fc619811900fa445444f9243021a02e428f920f03fa1464612864d169230ac2d9868303762112086c0ff00ca01fc619807902fa046403e889f021a30ac2888122821b01e407f806500fe30cc0be811900fa490c44f84f90afa04342ec8c24824701e407f806500fe30cc0be811900fa07bc80181be821b16cc03f84ad099221043d78379037a04345ff411980fe05ac2ba812307fa400c7fb920f1856052c6128033095a0f6c09986b9037a0462091c16b0b6201fc20c8c2501fa1ae4453885310ae406c3c287590f5e048c019850d0106286409b86a316c1048e03f88bb169206ec0e940fd8b6201fc39687230a562ffc1e782a7169222ec122805880f3106c03280ff00fe30cc8f6803321862d2407e8c25035630ac801864d00f2036c03e917707da1ae408cd07f17fd01e607f806500fe30cc8f6803301fa309406d85890b7a13e403c8bff0e461cb435c820a80f303fc032807f186647b401980fd184a036c8618b4907de01e434b81190f6620ec16781ea8233036c03f90c3169206ec0ef855303d60b3c40884a680f3019407f807f18661c6c8618b4907de47b401980fd184a06ec2c485bd09f21d4c5ef818f0232077c2aa8735115222ac456874f10621e141bc81e502d22e040da82b100f2163208cc06501fe01fc619871b21862d243a98bdf031e0fbc8f6803301fa30940dd85890b7a13e43d987b50f6e1eec3a788310f0a22c41bc81e50e6a05a45c0854b0aa206d412582b081fb03fc03f85890b7a13e40328c3323da00cc8618b491be230ac07e81e10efe17c207fc06509da2bec032c7430e922bf43a186fb0e92019431c8c1f1fee24348018c2d095a483c51987010e0e1a8434b81ab0b66036c5a584c9218620e441e8a9b1086420c40784e3114e154c03e92431661019637d87490e862bf4091890d01fe400c9078c2d1466019454d90c303562d2a032c7430e922bf437d8123121a03fc9078a3301b6206c80181190b0a01944d5819d041206a403e852903de06841168be10db61dc48218169089e) (ReplayFast.packedGroup 6 0x3d4073413b9af23b942428ee0826b36ac09a8fa0826f3a342428e88820f055c0838032826b12147ce41239b963f3c2428fd6820736547ae84851ec102e625184c3010101ae035817504d202e40a88149029a128c04081030246120c775412380d605d405c8151029a3bba081c06b02ea02e40a4814d1af902e6035826908d6357c0818e69094602e2081c06b02ea05546fe40b983da0202035c25702ea097202cc485010100ce01980b916d600cc05c8161006604ec05c810300b2048c0c1813714ea42c43d9836d0e9e100c0358134806701fc01989f32492065a0cdc5850101065e3a48022832b0bec177805e8223044403f8ab8821b294403f810c82332c3c03f81188327161424f4019803206a2068c01901a104fe00c813e810f006404340598032016205cc0190171024600c809082fb00640be41918032228a0c4c019133d061e00c890e83070064462417f803224ba0bac019066d05ae00c820882d300644744167803230820b1c01917b1052e00c899a8277006450f41378032289a09ac0191459048e00c89f882330064616411180322d12086c0191529042600c8980820700644f740ff80322bf2077c019166901ee00c807a81db085410980e78d7e0a3c03340e38302121407940b1817a1352056c3e3004502662948005100d02367fb808080470064046802301c628c404c831d15f606f4032814b16d6025c5ef83dd083a2d2403d8187229a1ecc3a78951015a14ac28881930161008e00c80650132052c0cb80232161038e00c808d00ca038c1ee822116922bec38e91ed15321c945b1812281c700640a580d780ca025e07f90b0811b006403f80d714aa019404c831d029642c45b586b90c162bac0c88185070a2af40468dd501021fb43d987b50af2403c84181a52142068c0b489f100ce0cac07180ad0a56065c04b40e3810212f41a281230afa0e847f340d78032026418e807f00ca035c058840f157a0f840e086930b12052c6f88907015a27c485888910a160c7c30583470ace0e6451e88e3096d035e00c807f01320c748618abd03820f848f689f1063e039c00c80652162052c1b68403147a0d1a058c019161a01fc61540ad80320432050c24116cd019600c80648133006403280190296011a04bc07f24923fdc0148abd0102025c28f851113e214f4586409780fe49240ce85bd0abe025c0b3823e812f3fdc9248fbd0d421fb47df40298442006404b92492186062c0f990b10c160264040805903220064474890f0052238431740978e92025a04cc431013201fc485809481330064040809900b20f2492481fd022240dc858831d158244544938bfb17a21ae454581f301da2fe204cc019046a02040238019249240dc858831d17a21ae48618a8b124a1d6431c889d10d9025e00c924902960256858860b0321020600c809707fa0254040807f24922c0a04bc7490101009e0ea8026812b1d1c040c01901a2006457a8997008e2dac8588bf717ae182c0c8862b14ea1ecc3a7836d0806305c035c285068d011e20990b10c16011a033c01900ce1cbc0684067803201ac040806700fe2e0c9248b812366195c04a818b00322de45bd850716fe114485891a10d723f7c25c851916f9025600c806700fe02045bc806b16f62e0c08c8a05012a2dfc85886b922ed025600c806700fe062c5c14081803201ac033807f170600642c2807f16f649245c0871d21622d8c80185bd241e1ae403e8b7d09f204645028573095a06ac1ed8b1d02d6430c533406b8032019c03f8b83060a0db2033c019158e019c56692490e8e2b3a033c0190e922b1a018c1c7062500b624d8031012a00b2018c18902ea06d2014c0190426085c014402388060d1a00cc32d00d6376400c81db000600c421d83ff0872008c1548194806301ac00c800300ce10dc0ed8031021219dc10b8021008245747fb8dd9097a026419482e305ba02b432b8397016216f433f868109a605ac33780d9095e25c416d907f0d720d5410081b9142d019e16f843c806301ac00c800300d6006404c80bf06e60cec1ac8559026d0076001924e803300640358097172e0fe4114822b0652110c1028407080a47bc12780991fee020405085bb099a019c06b82f1052200c400d801d039a040a018c2f105ee0be420284bd0426026421c802303b600840bf819b0c4a125c07180310d3e0b0464040319a16327c66a8c8d18ea073c01840d781322e5c1fc8329080a101c22182050452025c7fb8081014216ec266806723de108426985570306035c0778023023604d417f865f085503be1948099084208a4115821302fe066c077835c826b0c1c13f80a507ea04d434b8fa305763dca077c1dd0d92468c1d6829081af006c00e8957039a0d74063c72b0b59019e03180a7003a073416d84211f26019c83186290d2902867fb822904560ca422182050426026444f86872396169c065872d00420d5c12180a10512029435186a11c7e109427b40a18522091c050850909ed028605b81e2812f2e5c1fc83290886081420291ef01320e7c19382a5249e030404b91d3083e16f4499872b0e3e0d3a04bc39b0aad02066f88511096615f48e540478e5204ea010c3c106461b2439640038006031c0d081b10007031c46580210102031c02f8437000614ac06780bb1bb2076c7fb804103fe0c840eb834b0646)) (q (ReplayFast.packedGroup 6 0x2a9a00ac02d04f6183c118801105ca015400a80b902663b047d990a902d9005601682dd05ca0efc13d860f04620054009801105ce05d4005815500b60664910824d007a418a02dc17502aa019c28e8081061218f4224402b805a09ec3078231002a004c0088175001600ac0aa851f005a0b9c0cc9221049a418c1a4803da20a0732015c02d04f60d4c16e82e700c2183c118802f00220ba42588175023a002402a80b902663b047d9905508f202740158fdb1d223f547e1805b037e067c23d402b80ee1dec01e8fcb00563ef201ec03d1f9e00ac7e0407790461d9444c8e891f76016c0cf808a80c302cc05a8e7a807b06fc7448e85005714cc0cf837a801301540168d5700ee16646cf82130c1e02d404f811d0056365413d84b11ad60ba46e5865d05ca0b9c6e18d63007a0d4c6e680610ef61f641f2839d1af2055405c8dc702663b0426f81c91ffa064400440619ad601546e2802d104641ec260808c807b370c6cf8db702ba057c15087db20a60d041b28dba8057027c03b8d9f041e166430780551b8a11146ab802d005636dc0308dcd0bfa1ab401e8d6b09620b541278dbb017237240a2861b1ac640cc3e4904910ba0a5c1b7403d9b9a1ab402a8dc50bfa183c222803d02ba02bc29984bd01be05c406a87971b9619743af4061805636dc04f8d5700ee367c05a820f0b3201546e28445007a00b41ab8d6b1b7605741b380c100c2358c0a08d7881831d6c3e787f3241608f2015c0770b320d4c03b859906a235ac119809f0c1e367c02a8dc51aae317c01680af097a130406a8dc702aa0514156922120c60cac1868231076a004c015910502c902be02a8dc51b9a047405a860f005a41ec40f87771af205540a08dc71ac60184080850109be02046e58ff701a9027e6ab80771b3e02d42cc80551b8a00b4019817501ba093c143827b1b9236546dd861b015e358c17782eb1b96370c32e8369046e1f2435588210542027c0af40af805a01dc2cc8175050e372413d8d950c3601546e285f91b76093c6ab803301ba367c05a820f088a00f481980610f9241244108751015e372c17680c11b6e057c1b7815d1b9a0d5c6b540c180aa027c6e240af90421aac10780551b8a111432e83e510ba0cfc6db809f86a20d4c6b5907b1b9901de02a8dc51aae00f401682e11ac6027c17182dd1b96365403b8175049e0a1c19c8d8880ef00b41708d63013e199416e8d9500c2317c1718dcb0c3a0b7c6e182d90c06355c0598055023a044c03b84771b8e056418984df019a04043bd9065047a04641f881fd022101de03b802c813f00b4171828d1b9502366e3807782aa35e202ac0c30c1a02bc91080c1013e01dc046805508b617d40408605004618e4039408d811a02bc9078bb281871834057829d03320f0416b40af89a6227c04f408d811a062c04f408d8066030404f807701861384046829d0c1a106c36d816b0ee215f4020805502ee045c057408d89a611640468080815f14a40cc82ad24420dac37c8663015e40341d840c38182027c03b841b0db61dc402a817703aa04540b58df9087e15fa060c09f00ee183401682e10596134c22c80810182023401940c1813e183401682cb08b2134c01682dd065609a4060409f80ee1834016809f0102201c23084d300060b8416e808d00660cac060c067018200e2046c50d011a371a060c6870cad0236046850d1d1502f67a182b91c41027e03b860d12ba134c24a8615005a0b2c06a8078811b049408f8e5a80db0f04199402d805a01b403bc05109b2183483e831901ee02f4060819907820bf2036c1070172030c036802d011a17a40cc86210c4e03ac07484d100060944168812700ce01dc09c82f72112027c499407780ee15ba046c08d020f01b4016814f018f405c0d68064818701b40168213009e183c061814f09ae148480b8199244203dc04083c10c0a031c7f240c3805a41b405c808d0c8e191404cc7ed00c9023605c85bd0b0a161c8d7406d805a01b4927806f07e60232037c317006501b620f802d80de017c04c80c32296030c040806f005a029409a810b090a046a016c099005a148404c806f005a01b40a1818c80db026408385bb005a01bc04c805f0c1e0484302806c824301bc02f850f0c1e0484838830682430264037805f0a1e183c016803f0c8a118c183865f0d2a144c06a409980de0264016806f024204a69078080824313dc1f9810b0906046e6ab82b51b3d042e72c82b51efd03160cc86548187483c016409980be00b4907889f100d01be016866500de030c05c815b0c1a0bcc062810b24420b6c093811b0132131208dc03f099e039c02b81ca818f317c69684851a61030e0378665005a148428f808124420d7c3068e2f0d4604d2037c6030cca00b4037806d02b501be03780c505b6180c17d80cd00e31a1c032406f805a180c332806d8a3e4882016c033024200b433280c505f6094c8ea812700771cb43678064805b00cc0908157025200b409684cd0a36144402f818d0b76009c30780c70186079c08d807100da0044037823105221c2c8d14027a162009c032402d80660484016805f0cca0bcc128806700764882016c03302ae00b4094cd01025231f2016c60f00660d7c9108661033204b4090803f0e5a418c02686cf018602b414d86510452206c01681e702d5055e18b8daa8293) (ReplayFast.packedGroup 6 0xb9420e889102d615ac0518009225e0d5405d8e09085e021c048836709d6386a00ac687002901d616f82170082035a034c00900d2010c15d8da480d301a47e8405b80b6010414e80650d26025c858889105d612d407e40699cd20aec7c7405d81ea41b4078405b8a221a1c02e806480ab0154040805b0a1a00ca02ec6930b7a407414c405b80b6015404084f900ba182c3438061a162019202ed2210cc6035427c85070a02017427984ef0282436202ec32502cd016e02e871d00b50176396867100b203f402dc4f900e1016610982170005015627c895c805f1414285802f00fe059a021ce651aba39a42518058807b14540404039840600ca01bc2c105863c4a01ad217053d00be2858505160900b631c8022801b026c006402b9f5e12147d540119f4e12147d64009801200b402a801105a602e40a8841e802300b400882e9005a0044171802b0c0601da015c00900aa052405c40118012015401580b9029200b416e80108057004402a802d005605d41278281005e37146c48dcb1b2a010c30082e10752358a017c02d005605d4140824f0022002402a82e101ea00cc05f83730cca180c91084bd006a049473a802f1d1d00d690c8fcb1e5e3d7c7e983391d1500be74484891ced00ae00481f9005900460048055005a00440158dcb1f9e00bc0a68ee6805f180401a8175249e093c25e84d71fa6120c0308452805700ac004801d001200b40a684fa8057002407a802c80233ccc004802d0d3a03d4797400980aa0024008802b005e00f473a811f016600e401b80b914e6180c02d8ef900ee069c0db824f00d1016e0088055007a3cb40048039006e29cc2418081017200b403a90b8806f00f40088039005600240178e75023e00cc01b802c807300ac004802f002200f473a811f006600b402d866506560b7403380390a3e0b6202dc02b001200bc008803d1cea047c01980551e5a3cbc2418128807b00f4033805b065600b202dc03d00ba00bc015800900aa0044461802d0066016c08f82dd05be0b8c3008e771d0a3a1c747909d207100f602e8665005e00ac00480550022230c016824f04aa08740ba82dd05c600e40978f5d1ec60b6405984bd0a3e00f47af405d80560ae4004805d04d63dea02ec02b001200bc00884cb023e00cc15c80551efe1804461802d037629cc01bc155112d00be015800900aa0044461802d05c20b9c0ca82eb034e033c0178145006605d41278037057202f47bf8f510c02427201bc24f01ba034c4618f2d1e063be432e805d1ea21f243e687cf0d5620843ff876701760a841b483ab1e3a00dc04190b6806f114c84385fd1d4e0d5479a402f802200b4170802b0012015405c8a73025600bc019402b805a00ac6ef82e7001200447068e2104aa01740158ddf00aa396430088c3032a397c30e909d047100ae02a8e59002238343008009118600b4015811d02ea093c01b8081090a397430183091c420ea472f82e300ef000c06a4037805a00ac08e8175049e002402a8e590022383430088c308f200dc1408e2100c2114c25e83890752397a030c8270f8a088a01bc02d005604740ba824f0012015472c80111c1a18044618223005a00240088e5d0f7a419c29d8e2105ba0ba403c402b805a00cc015803300aa00b405c802f865601a2015c1551bf1004602a802d002200bc03b80b8802300b4187821b00560b1c3f1885500120044710805d041a015472c8037088a183c0ba824f050e397472685910a76121430d85f9097a1f243e787d1244220843b388130cb6092404790870c8221742d786bb0cd500be015800900aa39640468e5d090a1484040402b80220024016802f00560a1c0ba808d005a01540048011005e00ac030828702ea005403ac58b0b79018614381750c1e195c06286cf0a8205140aa8e708057015401680b900c2040c0158145026d00ae02a802d0066021404180d301b2037403a8fcd00563a347c182ef05d6048c32e8f510f921aac15080e106a20d4c75b87931fb101d602a802d090a3a241778697024501860308175049e00cc06e80d300ea3d7473b8f611eae17e417782e105d6303c7b18f431eb6207c41386190cba414443e82a10c820eac3828f5306a63d9203ac175049e00cc069805d00ea00ac7468fbf1f060bbc1758fd70cba3d443e487cf0d561d9c150908701c20d4475b407580ba05d4127803301ba034c29d80750f921f3c02d8e891f761aac3b38f7f05de0bac8438fcf1f8a3acc32e835105420eac7da4061823a05147448e8d026239da017c00900220154016811f0066018404580b902aa00bc763811f02e6286a017c02d0066015401780b88117002408f803301160236016860f050e148428f80c4811700b403bc28700d31a1c18040618c1e015401682cb05be0cac1188013024e147c26d8f6b031d016e019811f05c23a22017c155027500ae019811f05c23a3200ac2870cae05bc29085852149004601682dd04f6002402a860f096208c417482e7005e00541a980111bd63acc75d8e6d1d7201842fe802b1d6a01a401ec4830ef206fa015c02d02ea055474e4011805a09ec00a8353096205d400480550056393429b819f002205540d988af06f500460048015005639340cf802d05ce377c1748e5f04f60d4c25880550a6e183c11880110172396c0998ec11f66137c2fa8ffd013a))) (q (q (ReplayFast.packedGroup 6 0x1fc0a5800f80120342005c04100160054007855f00320192007c0150b81002e00080d1001649240c5807c80170154861802d0a62002c007810d00060342005c02f01b6034419e800b037a217c100402f81a201fc86181690129009601280171e4200fa016c447082e36e4032402ba02e0192005c00b01a100a60cd85bc8017002c0044019883a00640fa4027823a05aa011c2570065008628f8032803b1464019401b829e00ca00cc10f006500560fe803280270744019401188f2195a007c16300fe2b92006c16900fe2362005c10900fe242a004d0b1000f100c0008346800b020429080328007061403f90b124921ae401188cd03e500060038009001a00143328253001e004c00d80030016000401f85bd0022029c28d827906be182c71783750e02112c0114011801a00140018001001601040118015002201a433282530192032c1898393058231fa00ac00700120034002866504a6003c2e08041004606bc001800100161104395849706250046002800d0006002c3838015058233fc00886a6802b0004002800d000612a463d80118e560c4a007c5850b12018a002c00f0002002c001872d07c60012007c0010016017c3078009009208c4001803f0e421c7c395821f015900360058001007e002439180110092003400d82a907b20d4c83f400d8012002c000803f0022183c0248231001a001c3918019001e05ac00a8003218e008c00e851b00de020431c8ed8803b1994008860f00120124118827d0006002c000803f01aa41fc2e0839708b90066001800b0002431c0564015802a0024008860f009208c43918007003236a4051800f02d50066003806f0006002c0198081003214347d6401981021a1c01640158022183c0058001000e0d7c910842120c6071c03d40118006002c00080070066017c71786650022024c00a92210c1a182c0158bab09020204238802e802b0004005803f008e00443438093000638bc3918009000e00cc00a80330046143431d808100ce36a4051816a802b024c717805f011200c407d84cf0a1a1a640408193038a150c24940118e460004005805f0cca004407c92208023000c000800b1c5e1c8c28d80810c721cb4002c6cf0045000e0058001007e002430182890112017c33280052442133400182a9076e3664004800700161444023896321920c2c7c882830c4e111c2e740058002002c301803f0006113403840038002002c004828900be0224189872b004d00060048007000202fc1eb40018012011400380330016005402c800309ae1364268906d000213547f2810500d100061448561000a00044b584f10102004418a82b3027e34ba008c5a50b4634146838481072500260088009000e0064168801c80330044003924f09ae134419d85c300f629142ac801880230104005800900be0224008806906250046005803f0e46011c01d400980120d7c7fb80810012001c019800b0042183c01a90c706020042010c213089608ac01085e50012002c030872b00ca1f1c1cc829105ea1ce2004c009008200a2004c00b0086012c02b80530c1e002491080d50e421cb43678037016e08a42c2829304ce47cc252859f02f9012e00580430c1e108410980070462112c014922101aa1c84831872d009a00dc40d8065012e22440f4856b225e05aa01bc07300b500a60058043001206043388ff7010200a401b80f3090a026405240299fee001c032802900f5010e0278213000e112c034924f09ae1344058846e802b001c927401180ce008c18880850931001e003920f00820262003c0c7002a053c0a38007027a1364028860d0d0a012c239831900d9001e0638015028e00240a7800b0946020400882b30086017410b800680bb369424084871b45010e004800b00220acc2518081058a001c7c78f8d0906369a003c00b017e199409380070e5a41b48fb845c8023128c040804300ba00446d8405d8902121c6d74043894601ac040400789460204004800700ba010c2418db3057a363a021c3e91f51001e25180810012001c021848706860042021c3e70011001e2408485000d00de30684d3244100ae01580370a6a38f2015ce591e5a0afc7ce4015a41e002c00a8e2f018e00ac34380230e0e1022015c0811c5e017c0a9851f0b76039c21182f523421a8c34b802b1b69005690780150016010c28f835f00e60292021c08100161a1c44f8023100e18e40214015801600fc06381530d0e008c1f1801506bd01ce004808120b20d7c07140438012010c160806b9f5a01ac6d94043808607b46af406b89063ea2034c71d00c9017679f82bd1f59016e307835f24421814052400b8016015602c844b002b0db4032400b80ba002c14e81990c1e0f04039846b00ea015402d8057045205d403380150102373c31e806900d6055492b401580ba016c114817500ae11ac29080150945016e02e860f2442002c831829d03320f04039846b00b60b5c2c2805d0c1e08c4143829d03320f0423584a314f211d4290881b0e5a01dc1ab91f302d501de0f381e90385016e118804100460a1c03a805b00aa020423280690a46055431c8a1a80e7013c199405d80ea015414e819900ba05d4020807700ca0bac04b405d8656483c03380811b9e18f402e807280ef01d402d8055065600cc9278a730152148c020881b00ca025c5b590b105da) (ReplayFast.packedGroup 3 0x1fc0c4800e800f000c003857d001600440bd80270b8100463b8800780aa0104001800700ce00440bc807c802301fc0028014800f010400180e5004a0052002c0590295000e00180050051000e00080070072000c127802300820044007801f002e02ac076400d88960192001c0070026006c01c868700ca0024001800c8027019c009803f001d005600480648007001c01c800b00fe1c745b18003002a2dac0774015a49201f485886b9114e2134817892907ba0c8404b400780fe170c00e9017000e06240328299080642c2003c07f002a00ac56090b102d2001a00ac5c3000a005480b885b222a01f200ac5c30042)) (q (ReplayFast.packedGroup 1 0x61a001c0ff0003000402a8005000600940074005800e01fc06880050011001e005807f000e05fc0074007800e066c008803d0b79004618780030142) (ReplayFast.packedGroup 0 0x5000e000c0008008800f0004397800c800b01040cb40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29637 : (runProg 6 (evenMask 217) (s29637,get4 s29637 0) p29637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h112 h118 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z4787,Z820,Z820⟩,⟨Z1604,Z5716,Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R Z6930 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z1022,Z4965,Z1022,Z1022⟩,⟨Z1849,Z6090,Z1849,Z1849⟩,⟨(R u56 Z2789 56),(R Z7109 u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4126 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1193 87),(R Z5162 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2055 56),(R Z6458 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 Z3063 64),(R Z7413 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨Z1412,Z5379,Z1412,Z1412⟩,⟨(R u107 Z2271 107),Z6779,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3393,(R Z7599 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u26 26),Z4841,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,Z5761,Z1625,Z1625⟩,⟨(R u113 Z2602 113),(R Z6950 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R Z1068 u23 23),Z5028,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1885,Z6190,Z1885,Z1885⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7182 u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z356,(R Z4180 u78 78),Z356,Z356⟩,⟨(R Z1222 u23 23),Z5205,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u112 Z2093 112),(R Z6542 u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7439,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4564,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1468,Z5451,Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z6810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R Z7655 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),Z4886,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5827,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2652,Z6977,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z4004,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1109,(R Z5073 u78 78),Z1109,Z1109⟩,⟨Z1956,Z6298,Z1956,Z1956⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7298 u16 16) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z387,Z4250,Z387,Z387⟩,⟨(R Z1275 u26 26),Z5267,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2203 u110 110),Z6654,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3263 u111 111),Z7481,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u45 Z634 45),Z4648,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),Z5485,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z6846 u92 92),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3491,(R (R Z7738 u92 92) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z4937,Z998,Z998⟩,⟨Z1778,Z5998,Z1778,Z1778⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7007 u94 94),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z268,Z4062,Z268,Z268⟩,⟨(R u87 Z1177 87),(R Z5101 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2009,Z6378,Z2009,Z2009⟩,⟨(R u43 Z3009 43),(R (R Z7363 u16 16) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4334,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5316,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6732 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3339,(R Z7534 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),Z4744,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,Z5671,Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R Z6901 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,Z7821,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3601,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z824 u78 78),Z4791,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1608,Z5729,Z1608,Z1608⟩,⟨(R u113 Z2552 113),Z6935,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z162,Z3843,Z162,Z162⟩,⟨Z1031,Z5001,Z1031,Z1031⟩,⟨Z1858,Z6110,Z1858,Z1858⟩,⟨(R u56 Z2795 56),(R Z7138 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z330,(R Z4144 u78 78),Z330,Z330⟩,⟨(R u87 Z1198 87),(R Z5171 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,Z6474,Z2062,Z2062⟩,⟨Z3076,Z7418,Z3076,Z3076⟩⟩,⟨⟨(R u107 Z542 107),Z4528,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5389,Z1421,Z1421⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6784 u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3399,Z7607,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z923 90),Z4856,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1630,Z5768,Z1630,Z1630⟩,⟨(R u113 Z2612 113),(R Z6962 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R u87 Z1082 87),Z5039,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1889,Z6206,Z1889,Z1889⟩,⟨(R u56 (R Z2863 u54 54) 56),(R Z7206 u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z365,Z4195,Z365,Z365⟩,⟨(R u87 Z1232 87),Z5212,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6562 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7451 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4580,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1473,Z5461,Z1473,Z1473⟩,⟨(R u109 Z2326 109),(R Z6819 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,Z7668,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z979 87),(R Z4905 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5851,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2668,(R Z6983 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,(R Z5079 u78 78),Z1124,Z1124⟩,⟨(R Z1967 u54 54),(R Z6313 u94 94),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7320 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z391,Z4274,Z391,Z391⟩,⟨(R u90 Z1281 90),Z5274,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2211 43),Z6682,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z7502 u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4672,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,Z5493,Z1518,Z1518⟩,⟨(R u49 Z2491 49),(R Z6851 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,(R Z7774 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z4943,Z1002,Z1002⟩,⟨Z1782,Z6018,Z1782,Z1782⟩,⟨(R u113 Z2719 113),Z7022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4082,Z277,Z277⟩,⟨(R u87 Z1181 87),(R Z5132 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,Z6402,Z2021,Z2021⟩,⟨(R u107 Z3031 107),(R (R Z7368 u16 16) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,Z4358,Z459,Z459⟩,⟨Z1365,Z5324,Z1365,Z1365⟩,⟨(R u107 Z2239 107),Z6751,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3359,(R Z7568 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z753,(R Z4752 u78 78),Z753,Z753⟩,⟨Z1582,Z5686,Z1582,Z1582⟩,⟨(R u113 Z2514 113),Z6906,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4798,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1612 87),Z5740,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2556 113),Z6939,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z3855,Z174,Z174⟩,⟨(R Z1040 u92 92),Z5009,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1863,(R Z6130 u92 92),Z1863,Z1863⟩,⟨(R u87 Z2831 87),(R Z7143 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z335,(R Z4152 u78 78),Z335,Z335⟩,⟨Z1213,(R Z5180 u78 78),Z1213,Z1213⟩,⟨(R u112 Z2077 112),(R Z6498 u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7425 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4544,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1431,Z5407,Z1431,Z1431⟩,⟨(R u45 Z2297 45),Z6794,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3415,(R Z7634 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z4865,Z932,Z932⟩,⟨(R u64 Z1640 64),Z5778,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2617 113),Z6966,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1096,Z5055,Z1096,Z1096⟩,⟨Z1913,Z6226,Z1913,Z1913⟩,⟨(R u113 Z2928 113),(R Z7257 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4216,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1239,Z5221,Z1239,Z1239⟩,⟨Z2155,(R Z6582 u94 94),Z2155,Z2155⟩,⟨(R u64 Z3218 64),(R Z7456 u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z604,Z4598,Z604,Z604⟩,⟨Z1490,Z5466,Z1490,Z1490⟩,⟨(R u45 Z2336 45),Z6823,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,Z7680,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R Z4913 u78 78),Z990,Z990⟩,⟨Z1742,Z5962,Z1742,Z1742⟩,⟨(R Z2675 u120 120),(R Z6996 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z249,Z4038,Z249,Z249⟩,⟨(R u118 Z1131 118),(R Z5090 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1979 118),Z6338,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2986,(R Z7325 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z395,Z4304,Z395,Z395⟩,⟨(R u90 Z1341 90),Z5284,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2222 43),Z6718,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3319,(R Z7512 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z692 u16 16),Z4692,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1533,Z5653,Z1533,Z1533⟩,⟨(R u49 Z2496 49),Z6863,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,(R Z7782 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,Z4954,Z1006,Z1006⟩,⟨(R u107 Z1815 107),Z6046,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R Z7059 u16 16) u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4096,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R Z5145 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2044 u111 111),Z6418,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3041 107),(R Z7389 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z484 u26 26),Z4470,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1383,Z5357,Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z6759,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3376,Z7573,Z3376,Z3376⟩⟩,⟨⟨(R Z773 u111 111),(R Z4765 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1591,Z5695,Z1591,Z1591⟩,⟨(R u113 Z2518 113),(R Z6917 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4810,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1616 87),Z5754,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2576 49),Z6944,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z179,Z3861,Z179,Z179⟩,⟨(R Z1063 u23 23),Z5018,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1879,Z6174,Z1879,Z1879⟩,⟨(R u56 Z2846 56),Z7164,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4164 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,Z5196,Z1218,Z1218⟩,⟨(R u112 Z2084 112),Z6514,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3105,Z7431,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z558 107),Z4556,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1435 u26 26),Z5445,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2308 45),Z6801,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3432,(R Z7650 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),Z4873,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5806,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u56 Z2645 56),(R Z6972 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3980 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R Z5066 u78 78),Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R (R Z6258 u16 16) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2946,(R Z7262 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z381,Z4230,Z381,Z381⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨Z2178,Z6610,Z2178,Z2178⟩,⟨(R (R Z3258 u111 111) u128 128),Z7463,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z618,Z4626,Z618,Z618⟩,⟨Z1507,Z5475,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6833,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3465,Z7707,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z994,Z4922,Z994,Z994⟩,⟨Z1768,Z5982,Z1768,Z1768⟩,⟨(R Z2680 u120 120),(R Z7002 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z261,(R Z4050 u78 78),Z261,Z261⟩,⟨(R u118 Z1140 118),(R Z5094 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1988 118),(R Z6362 u92 92),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7338 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z401,Z4329,Z401,Z401⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5300,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2226 107),Z6723,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3324,(R Z7526 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z697 u16 16),Z4735,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1544 u26 26) u62 62),Z5664,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u49 Z2505 49),(R Z6885 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(R Z7789 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1015,Z4958,Z1015,Z1015⟩,⟨Z1837,(R Z6061 u92 92),Z1837,Z1837⟩,⟨(R u126 (R u118 Z2778 118) 126),(R Z7097 u92 92),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R Z299 u78 78),Z4112,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1189 87),(R Z5151 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,Z6438,Z2049,Z2049⟩,⟨Z3047,(R Z7402 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u90 Z499 90),Z4502,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1408 u92 92),Z5373,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3384,Z7583,Z3384,Z3384⟩⟩,⟨⟨(R u112 Z810 112),Z4774,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u87 Z1600 87),Z5709,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2525 49),(R (R Z6923 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 Z821 112),Z4788,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1605,Z5719,Z1605,Z1605⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6932,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z159,Z3830,Z159,Z159⟩,⟨Z1025,Z4991,Z1025,Z1025⟩,⟨Z1850,Z6094,Z1850,Z1850⟩,⟨(R u56 Z2790 56),Z7110,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4128 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1194 87),(R Z5164 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,Z6462,Z2056,Z2056⟩,⟨(R u64 Z3065 64),(R Z7414 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4516,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1418,Z5381,Z1418,Z1418⟩,⟨(R u107 Z2272 107),Z6780,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3394,(R Z7600 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z907 u26 26),Z4846,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,Z5762,Z1626,Z1626⟩,⟨(R u113 Z2603 113),Z6959,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨(R u87 Z1070 87),Z5033,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1886,(R Z6194 u92 92),Z1886,Z1886⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7183 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z359,(R Z4188 u78 78),Z359,Z359⟩,⟨(R u87 Z1228 87),Z5207,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2098 u120 120),(R Z6546 u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7444 u92 92) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4566,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1470,Z5453,Z1470,Z1470⟩,⟨(R u109 Z2323 109),Z6811,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3439,(R Z7657 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),Z4891,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5836,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2662,Z6979,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1112,(R Z5076 u78 78),Z1112,Z1112⟩,⟨(R Z1964 u54 54),Z6302,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7302 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z388,Z4252,Z388,Z388⟩,⟨(R Z1276 u26 26),Z5268,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2204 u110 110),Z6662,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7492 u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4650,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),Z5487,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z6848 u94 94),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3493,(R (R Z7739 u92 92) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4940,Z999,Z999⟩,⟨Z1779,Z6006,Z1779,Z1779⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7009,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z269,Z4064,Z269,Z269⟩,⟨(R u87 Z1178 87),(R Z5127 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,Z6382,Z2017,Z2017⟩,⟨(R u43 Z3018 43),(R (R Z7364 u16 16) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4338,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5317,Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z6739 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7536 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z749 u16 16),Z4745,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,Z5677,Z1576,Z1576⟩,⟨(R u113 Z2510 113),Z6903,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4792,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1609 87),Z5731,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6936 u92 92),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z163,Z3845,Z163,Z163⟩,⟨(R Z1036 u92 92),Z5002,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1859,Z6118,Z1859,Z1859⟩,⟨Z2827,(R Z7139 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z332 87),(R Z4146 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1199 87),(R Z5172 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2065 56),Z6482,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3080,Z7420,Z3080,Z3080⟩⟩,⟨⟨(R u107 Z545 107),Z4530,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1422,Z5394,Z1422,Z1422⟩,⟨(R u107 Z2276 107),Z6786,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3403,Z7612,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z924 90),Z4858,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u64 Z1632 64),Z5771,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2613 113),Z6963,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u87 Z1083 87),Z5041,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1890,Z6210,Z1890,Z1890⟩,⟨Z2893,Z7215,Z2893,Z2893⟩⟩,⟨⟨Z366,Z4196,Z366,Z366⟩,⟨(R u87 Z1233 87),Z5213,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6570 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u118 Z3189 118) 126),(R Z7453 u94 94),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4586,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,Z5463,Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R Z6820 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,Z7670,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z980 87),(R Z4906 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5861,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2669,Z6987,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1125 118),(R Z5082 u78 78),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1969 u54 54),(R Z6314 u94 94),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u126 Z2983 126),(R Z7321 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z392,Z4276,Z392,Z392⟩,⟨(R u90 Z1284 90),Z5276,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2213 43),Z6714,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 (R (R Z3287 u48 48) u62 62) 64),(R Z7503 u94 94),(R u64 (R (R Z3287 u48 48) u62 62) 64),(R u64 (R (R Z3287 u48 48) u62 62) 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4682,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1521,Z5496,Z1521,Z1521⟩,⟨(R u49 Z2492 49),(R Z6853 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3501,(R Z7776 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4946,Z1003,Z1003⟩,⟨Z1784,Z6034,Z1784,Z1784⟩,⟨(R u113 Z2720 113),Z7029,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,⟨(R u87 Z1182 87),(R Z5135 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨(R u107 Z3033 107),(R Z7378 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z472,Z4360,Z472,Z472⟩,⟨Z1367,Z5326,Z1367,Z1367⟩,⟨(R u107 Z2240 107),(R Z6755 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3372,(R Z7569 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z755,(R Z4753 u78 78),Z755,Z755⟩,⟨Z1584,Z5687,Z1584,Z1584⟩,⟨(R u113 Z2515 113),(R Z6908 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1613 87),Z5742,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2557 113),Z6940,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z175,Z3858,Z175,Z175⟩,⟨(R Z1041 u92 92),Z5011,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1869,(R Z6134 u94 94),Z1869,Z1869⟩,⟨(R u87 Z2833 87),Z7146,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4156 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1214 56),(R Z5182 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2079,Z6502,Z2079,Z2079⟩,⟨(R Z3102 u92 92),Z7427,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z554 107),Z4550,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,Z5416,Z1432,Z1432⟩,⟨(R u45 Z2299 45),(R Z6796 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,Z7638,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z4867,Z936,Z936⟩,⟨(R u64 Z1643 64),Z5787,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2626,Z6968,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3887,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1097,(R Z5058 u78 78),Z1097,Z1097⟩,⟨(R u109 Z1918 109),(R Z6242 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2934 113),(R Z7258 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4220,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,Z5247,Z1241,Z1241⟩,⟨Z2175,(R Z6590 u94 94),Z2175,Z2175⟩,⟨(R u64 Z3220 64),(R Z7458 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4600,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1503,Z5467,Z1503,Z1503⟩,⟨(R u45 Z2338 45),Z6824,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R Z7689 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z991,(R Z4915 u78 78),Z991,Z991⟩,⟨Z1754,(R Z5966 u16 16),Z1754,Z1754⟩,⟨(R Z2676 u120 120),(R Z6998 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z250,Z4040,Z250,Z250⟩,⟨Z1133,(R Z5091 u78 78),Z1133,Z1133⟩,⟨(R u118 Z1981 118),Z6350,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u90 Z2987 90),(R Z7327 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z397,Z4312,Z397,Z397⟩,⟨(R u90 Z1342 90),Z5289,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2223 43),Z6719,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3320,(R Z7513 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z693 u16 16),Z4726,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1540 u26 26),Z5660,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2499 49),Z6869,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3512,(R Z7784 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1007,Z4955,Z1007,Z1007⟩,⟨(R u107 Z1818 107),Z6050,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7069,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z296,Z4098,Z296,Z296⟩,⟨(R u87 Z1186 87),(R Z5147 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2046 u111 111),Z6422,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3042 107),Z7398,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z485 u26 26),Z4472,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1385,Z5360,Z1385,Z1385⟩,⟨(R u43 Z2245 43),Z6761,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3378,Z7575,Z3378,Z3378⟩⟩,⟨⟨(R Z774 u111 111),(R Z4767 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1594 u23 23),Z5697,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2521 113),(R Z6919 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z4812,Z883,Z883⟩,⟨Z1617,Z5755,Z1617,Z1617⟩,⟨(R u49 Z2579 49),Z6946,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,Z3863,Z181,Z181⟩,⟨(R Z1064 u23 23),Z5020,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1880,Z6178,Z1880,Z1880⟩,⟨(R u56 Z2847 56),(R Z7175 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z348,(R Z4166 u78 78),Z348,Z348⟩,⟨(R u56 Z1219 56),Z5197,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u112 Z2086 112),Z6522,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u45 Z3121 45),Z7432,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z559,Z4558,Z559,Z559⟩,⟨(R Z1439 u26 26),Z5446,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2309 45),Z6806,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3433,(R Z7652 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4875,Z960,Z960⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5815,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u56 Z2646 56),(R Z6973 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3984,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1103,(R Z5067 u78 78),Z1103,Z1103⟩,⟨Z1939,(R Z6274 u16 16),Z1939,Z1939⟩,⟨Z2949,(R Z7263 u94 94),Z2949,Z2949⟩⟩,⟨⟨Z383,Z4232,Z383,Z383⟩,⟨Z1266,Z5259,Z1266,Z1266⟩,⟨Z2179,Z6618,Z2179,Z2179⟩,⟨(R (R Z3260 u111 111) u128 128),Z7468,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4628,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1509,Z5478,Z1509,Z1509⟩,⟨(R u112 Z2479 112),(R (R Z6839 u92 92) u94 94),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3467,(R (R Z7734 u92 92) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z4931,Z995,Z995⟩,⟨Z1772,Z5986,Z1772,Z1772⟩,⟨Z2681,(R Z7003 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z262,(R Z4052 u78 78),Z262,Z262⟩,⟨(R Z1142 u94 94),(R Z5095 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1991 u110 110),(R Z6366 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7344 u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z402,Z4330,Z402,Z402⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5302,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2228 107),Z6724,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z7531 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z724,Z4736,Z724,Z724⟩,⟨(R (R Z1545 u26 26) u62 62),Z5665,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2506 113),Z6886,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3522,(R Z7794 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,Z3797,Z146,Z146⟩,⟨Z1016,Z4959,Z1016,Z1016⟩,⟨Z1840,(R Z6062 u92 92),Z1840,Z1840⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z7098 u94 94),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,⟨(R u87 Z1190 87),(R Z5154 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,Z6442,Z2050,Z2050⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨(R u90 Z501 90),Z4504,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1409 u92 92),Z5374,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),(R Z6773 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3385,(R (R Z7588 u92 92) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z811,Z4781,Z811,Z811⟩,⟨Z1601,Z5710,Z1601,Z1601⟩,⟨(R u49 Z2526 49),(R Z6925 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z822 112),Z4789,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u87 Z1606 87),Z5724,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2550 113),Z6933,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z160,Z3832,Z160,Z160⟩,⟨Z1027,Z4992,Z1027,Z1027⟩,⟨Z1853,Z6102,Z1853,Z1853⟩,⟨(R u56 Z2792 56),(R (R Z7128 u92 92) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4130 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1196 87),(R Z5165 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2059 56),Z6466,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3067,Z7415,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z522 43),Z4520,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1419,Z5384,Z1419,Z1419⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6781,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3395,(R Z7602 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z908 u26 26),Z4848,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1627,Z5765,Z1627,Z1627⟩,⟨(R u113 Z2604 113),Z6960,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z3880,Z188,Z188⟩,⟨(R u87 Z1071 87),Z5035,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1887,(R Z6198 u94 94),Z1887,Z1887⟩,⟨(R u56 Z2859 56),(R Z7185 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,Z4193,Z360,Z360⟩,⟨(R u87 Z1229 87),Z5210,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7445 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4568,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1471,Z5454,Z1471,Z1471⟩,⟨(R u109 Z2324 109),Z6812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R Z7658 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z4893,Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5840,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2663,Z6980,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1118 u54 54),(R Z5077 u78 78),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1965,Z6306,Z1965,Z1965⟩,⟨(R u126 Z2973 126),(R Z7307 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z389,Z4270,Z389,Z389⟩,⟨(R Z1278 u26 26),Z5270,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2205,Z6666,Z2205,Z2205⟩,⟨(R u64 Z3271 64),Z7493,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4652,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),Z5488,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z6849 u94 94),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3495,(R Z7769 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z4941,Z1000,Z1000⟩,⟨Z1780,Z6009,Z1780,Z1780⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7016,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z270,Z4076,Z270,Z270⟩,⟨(R u87 Z1179 87),(R Z5130 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,Z6390,Z2018,Z2018⟩,⟨Z3021,(R (R Z7365 u16 16) u94 94),Z3021,Z3021⟩⟩,⟨⟨(R u65 Z449 65),Z4346,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,Z5320,Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z6742,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3353,(R Z7537 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z750,Z4748,Z750,Z750⟩,⟨Z1578,Z5679,Z1578,Z1578⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4793,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,Z5735,Z1610,Z1610⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6937 u94 94),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z164,Z3847,Z164,Z164⟩,⟨(R Z1037 u92 92),Z5003,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1861,Z6122,Z1861,Z1861⟩,⟨(R u87 Z2828 87),(R Z7140 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z333,(R Z4148 u78 78),Z333,Z333⟩,⟨(R u87 Z1200 87),(R Z5175 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2068 56),Z6486,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3099 u128 128),Z7423,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4532,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,Z5400,Z1423,Z1423⟩,⟨(R u107 Z2277 107),Z6787,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3412,Z7613,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z926 90),Z4860,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1636,Z5773,Z1636,Z1636⟩,⟨(R u113 Z2614 113),Z6964,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z192,Z3884,Z192,Z192⟩,⟨Z1093,Z5044,Z1093,Z1093⟩,⟨(R u45 Z1892 45),Z6214,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2902 49),(R Z7218 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z369,Z4212,Z369,Z369⟩,⟨(R u87 Z1235 87),Z5216,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R Z7454 u94 94),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z592,Z4588,Z592,Z592⟩,⟨Z1479,Z5464,Z1479,Z1479⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6821,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3456,Z7673,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z4910 u78 78),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5954,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2670,(R (R Z6992 u92 92) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z244,Z4026,Z244,Z244⟩,⟨Z1127,(R Z5085 u78 78),Z1127,Z1127⟩,⟨(R u118 Z1972 118),Z6318,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 Z2984 126),(R (R Z7322 u16 16) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z393,Z4292,Z393,Z393⟩,⟨(R u90 Z1286 90),Z5279,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2214 43),(R Z6715 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3317,Z7506,Z3317,Z3317⟩⟩,⟨⟨(R Z665 u78 78),Z4684,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1522,Z5498,Z1522,Z1522⟩,⟨(R u49 Z2494 49),(R Z6854 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3503,(R Z7777 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z4949,Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z6038 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),(R Z7044 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,⟨(R u87 Z1183 87),(R Z5137 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2038,(R Z6410 u92 92),Z2038,Z2038⟩,⟨(R u107 Z3035 107),(R Z7380 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z480 u26 26),Z4366,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1369,Z5352,Z1369,Z1369⟩,⟨(R (R u107 Z2241 107) u111 111),Z6757,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3373,Z7571,Z3373,Z3373⟩⟩,⟨⟨Z756,(R Z4756 u78 78),Z756,Z756⟩,⟨Z1585,Z5690,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z6910,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,Z5751,Z1614,Z1614⟩,⟨(R u113 Z2558 113),Z6941,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z3859,Z176,Z176⟩,⟨Z1042,Z5013,Z1042,Z1042⟩,⟨Z1875,Z6138,Z1875,Z1875⟩,⟨(R Z2834 u120 120),Z7155,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4158 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,(R Z5191 u78 78),Z1215,Z1215⟩,⟨(R u112 Z2080 112),Z6506,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7428,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1433,Z5443,Z1433,Z1433⟩,⟨(R u45 Z2301 45),(R Z6797 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3418,(R (R Z7643 u92 92) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u23 23),Z4869,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1646 u16 16),Z5796,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2628,Z6969,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3976,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R Z5061 u78 78),Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R Z6246 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2937 113),(R Z7259 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4224,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,Z5248,Z1244,Z1244⟩,⟨Z2176,(R Z6594 u94 94),Z2176,Z2176⟩,⟨Z3237,(R Z7459 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z615 u92 92),Z4612,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1504,Z5470,Z1504,Z1504⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6826,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3463,(R Z7698 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z4918 u78 78),Z992,Z992⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R Z2677 u120 120),(R Z6999 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z256,Z4046,Z256,Z256⟩,⟨(R u118 Z1134 118),(R Z5092 u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1982,Z6354,Z1982,Z1982⟩,⟨(R u90 Z2988 90),(R Z7330 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z399,Z4326,Z399,Z399⟩,⟨(R u90 Z1343 90),Z5291,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2224 43),Z6720,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3321,Z7517,Z3321,Z3321⟩⟩,⟨⟨(R Z694 u16 16),Z4728,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5662,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2502 49),Z6871,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3517,(R Z7785 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,Z4956,Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z6054,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 Z2770 118),(R Z7073 u94 94),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z297 u78 78),Z4100,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1187 87),(R Z5148 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2047 u111 111),Z6426,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3044 107),Z7399,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 Z488 90),Z4476,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,Z5362,Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z6766 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3380,Z7576,Z3380,Z3380⟩⟩,⟨⟨(R Z775 u111 111),Z4768,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1597 u23 23),Z5706,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨Z2522,(R Z6920 u16 16),Z2522,Z2522⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z4838,Z896,Z896⟩,⟨(R u87 Z1618 87),Z5758,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2588 49),Z6947,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z3864,Z182,Z182⟩,⟨(R Z1065 u23 23),Z5023,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1882,Z6182,Z1882,Z1882⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z7179 u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z353,(R Z4168 u78 78),Z353,Z353⟩,⟨(R u56 Z1220 56),Z5198,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2088,(R (R Z6534 u92 92) u94 94),Z2088,Z2088⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7435 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1466,Z5447,Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z6808 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,(R Z7653 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z962 u23 23),Z4880,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5820,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u56 Z2647 56),Z6975,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3990,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1106,(R Z5070 u78 78),Z1106,Z1106⟩,⟨Z1943,(R Z6282 u16 16),Z1943,Z1943⟩,⟨(R (R Z2968 u26 26) u62 62),Z7273,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z384,Z4242,Z384,Z384⟩,⟨Z1267,Z5262,Z1267,Z1267⟩,⟨Z2201,Z6622,Z2201,Z2201⟩,⟨(R (R Z3261 u111 111) u128 128),Z7469,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4638,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1510,Z5480,Z1510,Z1510⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z6842 u92 92),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3488,(R (R Z7735 u92 92) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,Z4934,Z996,Z996⟩,⟨Z1773,(R Z5990 u92 92),Z1773,Z1773⟩,⟨(R u49 Z2694 49),(R Z7004 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z263,Z4056,Z263,Z263⟩,⟨(R u87 Z1175 87),(R Z5096 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,Z6370,Z1996,Z1996⟩,⟨Z2999,(R (R (R Z7353 u16 16) u92 92) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),Z4331,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5311,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2229 107),Z6725,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3326,(R Z7532 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),Z4741,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,Z5666,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z6888,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z150,Z3799,Z150,Z150⟩,⟨Z1018,Z4960,Z1018,Z1018⟩,⟨Z1841,(R Z6066 u94 94),Z1841,Z1841⟩,⟨(R (R u118 Z2783 118) u120 120),Z7099,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z309,Z4120,Z309,Z309⟩,⟨(R u87 Z1191 87),(R Z5156 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2052 56),Z6450,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 Z3053 64),Z7411,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u90 Z505 90),Z4510,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1410 u92 92),Z5375,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6774 u16 16),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3388,(R Z7597 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u112 Z812 112),Z4783,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1602,Z5711,Z1602,Z1602⟩,⟨(R u49 Z2530 49),(R Z6927 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z823 112),Z4790,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u87 Z1607 87),Z5725,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2551 113),Z6934,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z3842,Z161,Z161⟩,⟨Z1028,Z4999,Z1028,Z1028⟩,⟨Z1856,(R Z6106 u16 16),Z1856,Z1856⟩,⟨(R u56 Z2793 56),(R Z7137 u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4132 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),(R Z5169 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2061 56),Z6470,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 Z3070 64),Z7417,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4524,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1420,Z5387,Z1420,Z1420⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6783 u92 92),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3397,(R Z7603 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z920 90),Z4849,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u64 Z1629 64),Z5767,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2605 113),(R Z6961 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u87 Z1072 87),Z5036,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1888,Z6202,Z1888,Z1888⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7193 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z363,Z4194,Z363,Z363⟩,⟨(R u87 Z1230 87),Z5211,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6558 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7448 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z589,Z4578,Z589,Z589⟩,⟨Z1472,Z5458,Z1472,Z1472⟩,⟨(R u109 Z2325 109),Z6813,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,Z7667,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z4902,Z971,Z971⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5842,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2664,(R Z6982 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1121 u54 54),(R Z5078 u78 78),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1966 u54 54),(R Z6310 u92 92),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u126 Z2978 126),(R (R Z7311 u16 16) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z390,Z4272,Z390,Z390⟩,⟨(R Z1279 u26 26),Z5271,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2206 u110 110),Z6678,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7496,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4664,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),Z5491,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2490 49),(R Z6850 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R Z7771 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z4942,Z1001,Z1001⟩,⟨Z1781,Z6010,Z1781,Z1781⟩,⟨(R u113 Z2718 113),Z7017,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z272,Z4080,Z272,Z272⟩,⟨(R u87 Z1180 87),(R Z5131 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,Z6394,Z2020,Z2020⟩,⟨(R u107 Z3028 107),(R (R Z7367 u16 16) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,Z4348,Z455,Z455⟩,⟨Z1362,Z5321,Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z6745,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨Z752,Z4750,Z752,Z752⟩,⟨Z1579,Z5684,Z1579,Z1579⟩,⟨(R u113 Z2513 113),Z6905,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3608,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4796,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1611,Z5737,Z1611,Z1611⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6938,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z1038,Z5006,Z1038,Z1038⟩,⟨Z1862,Z6126,Z1862,Z1862⟩,⟨Z2830,(R Z7142 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z334 87),(R Z4150 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1201,(R Z5177 u78 78),Z1201,Z1201⟩,⟨Z2076,(R Z6494 u92 92),Z2076,Z2076⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7424 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4542,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,Z5405,Z1430,Z1430⟩,⟨(R u107 Z2278 107),Z6788,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3413,Z7618,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨(R u90 Z927 90),Z4862,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u64 Z1638 64),Z5776,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2616 113),Z6965,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z193,Z3885,Z193,Z193⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨(R u45 Z1905 45),Z6222,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2904 49),(R Z7229 u94 94),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z372,Z4214,Z372,Z372⟩,⟨Z1238,Z5219,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6578 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3211,(R Z7455 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z602,Z4596,Z602,Z602⟩,⟨Z1489,Z5465,Z1489,Z1489⟩,⟨(R u45 Z2334 45),Z6822,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,Z7679,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R Z4911 u78 78),Z989,Z989⟩,⟨Z1731,Z5958,Z1731,Z1731⟩,⟨Z2674,(R Z6993 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z247,Z4028,Z247,Z247⟩,⟨(R u118 Z1128 118),(R Z5087 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1975 118),Z6330,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R Z7323 u16 16) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z394,Z4302,Z394,Z394⟩,⟨Z1306,Z5282,Z1306,Z1306⟩,⟨(R u43 Z2216 43),Z6716,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3318,Z7507,Z3318,Z3318⟩⟩,⟨⟨Z688,Z4690,Z688,Z688⟩,⟨Z1527,Z5507,Z1527,Z1527⟩,⟨(R u49 Z2495 49),Z6857,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3505,(R Z7779 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4951,Z1005,Z1005⟩,⟨Z1807,Z6042,Z1807,Z1807⟩,⟨(R u113 Z2726 113),(R Z7056 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4092,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1184 87),(R Z5138 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2043 u111 111),(R Z6414 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u107 Z3037 107),(R Z7383 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z483 u26 26),Z4368,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1371,Z5353,Z1371,Z1371⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨Z3375,Z7572,Z3375,Z3375⟩⟩,⟨⟨(R Z772 u111 111),(R Z4758 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1588,Z5692,Z1588,Z1588⟩,⟨(R u113 Z2517 113),Z6912,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4807,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1615 87),Z5753,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2575,Z6943,Z2575,Z2575⟩⟩,⟨⟨Z177,Z3860,Z177,Z177⟩,⟨Z1051,Z5015,Z1051,Z1051⟩,⟨Z1876,Z6158,Z1876,Z1876⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7160,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4160 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1217 56),Z5193,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2082,Z6510,Z2082,Z2082⟩,⟨(R (R Z3104 u92 92) u128 128),Z7429,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4554,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1434 u26 26),Z5444,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2306 45),Z6800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3420,(R Z7647 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u23 23),Z4870,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1659,Z5804,Z1659,Z1659⟩,⟨(R u56 Z2640 56),Z6971,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3978 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1100,(R Z5064 u78 78),Z1100,Z1100⟩,⟨(R u109 Z1930 109),(R Z6250 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2942,(R Z7260 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z379 u16 16),Z4228,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1253 u120 120),Z5255,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2177,Z6602,Z2177,Z2177⟩,⟨Z3252,Z7462,Z3252,Z3252⟩⟩,⟨⟨(R Z617 u92 92),Z4620,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1506,Z5472,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6830 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3464,(R Z7700 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R Z4920 u78 78),Z993,Z993⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨(R Z2679 u120 120),(R Z7001 u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z258,Z4048,Z258,Z258⟩,⟨(R u118 Z1137 118),(R Z5093 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1985 118),Z6358,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u126 Z2989 126),(R (R Z7334 u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z400,Z4328,Z400,Z400⟩,⟨(R u90 Z1353 90),Z5295,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(R Z6722 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3322,(R (R Z7522 u92 92) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z695 u16 16),(R Z4733 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1542 u26 26) u62 62),Z5663,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u49 Z2503 49),Z6872,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3519,(R Z7788 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1009,Z4957,Z1009,Z1009⟩,⟨Z1833,Z6058,Z1833,Z1833⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z7086 u94 94),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4110,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1188 87),(R Z5149 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2048 u111 111),Z6430,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3045 107),(R Z7401 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z495 90),Z4488,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1407 u92 92),Z5363,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6767 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3382,(R Z7579 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R Z776 u111 111),Z4769,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1599,Z5708,Z1599,Z1599⟩,⟨(R u49 Z2524 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u26 26),Z4839,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1621,Z5760,Z1621,Z1621⟩,⟨(R u49 Z2591 49),(R Z6949 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1067,Z5026,Z1067,Z1067⟩,⟨Z1884,Z6186,Z1884,Z1884⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7181 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z354,(R Z4178 u78 78),Z354,Z354⟩,⟨(R u56 Z1221 56),Z5199,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u112 Z2090 112),(R Z6538 u92 92),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7436,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z579,Z4562,Z579,Z579⟩,⟨Z1467,Z5448,Z1467,Z1467⟩,⟨(R u45 Z2312 45),(R Z6809 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3436,(R Z7654 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z967 87),Z4882,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5825,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2648,Z6976,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R Z5072 u78 78),Z1107,Z1107⟩,⟨Z1950,Z6294,Z1950,Z1950⟩,⟨(R Z2970 u26 26),(R Z7294 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z386,Z4244,Z386,Z386⟩,⟨Z1273,Z5265,Z1273,Z1273⟩,⟨(R Z2202 u110 110),Z6634,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7474,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4640,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1513 u94 94),Z5482,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z6843 u92 92),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3489,(R (R Z7736 u92 92) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z997,Z4936,Z997,Z997⟩,⟨Z1774,(R Z5994 u94 94),Z1774,Z1774⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7006 u94 94),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z267,Z4060,Z267,Z267⟩,⟨(R u87 Z1176 87),(R Z5099 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,Z6374,Z2006,Z2006⟩,⟨(R u43 Z3005 43),(R (R Z7357 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z429,Z4332,Z429,Z429⟩,⟨(R (R u90 Z1358 90) u94 94),Z5315,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2230 107),Z6726,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R Z7533 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),Z4743,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,Z5669,Z1573,Z1573⟩,⟨(R u113 Z2508 113),(R Z6892 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,Z7818,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z156,Z3800,Z156,Z156⟩,⟨Z1019,Z4963,Z1019,Z1019⟩,⟨Z1847,Z6082,Z1847,Z1847⟩,⟨Z2787,Z7102,Z2787,Z2787⟩⟩,⟨⟨(R Z321 u23 23),(R Z4124 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1192 87),(R Z5159 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2053,(R Z6454 u92 92),Z2053,Z2053⟩,⟨Z3056,Z7412,Z3056,Z3056⟩⟩,⟨⟨(R Z507 u78 78),Z4512,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),Z5376,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2270 107),(R Z6776 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3392,(R Z7598 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u112 Z813 112),Z4784,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u87 Z1603 87),Z5714,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2531 49),(R Z6929 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29637 ok29637)
